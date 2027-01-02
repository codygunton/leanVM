module

public import ProverX64V3Clmul.Ntt.BuiltRows.Walks
public import ProverX64V3Clmul.Ntt.Deep.IpRows
public import ProverAsm.Commit.X64.RunLayers.LiveSpec
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the site, and where a claim is

A claim takes the parts from its start to its stop. For each part it borrows its worker's `SCRATCH`, it finishes a
sub-block's live rows there, and it copies them to the part of the output. It writes the output's parts of its own
tasks, its stack, its worker's cell, and the blocks in its worker's hands. It has one segment before the first task and
four for each task:

| boundary | state |
| --- | --- |
| 0 | the entry |
| `1 + 4 t` | `__tls_get_addr`'s return (15), or the head (30); after the last task, the return |
| `2 + 4 t` | the borrow, or `register`'s return |
| `3 + 4 t` | the lines ready, or `posix_memalign`'s return |
| `4 + 4 t` | the lines ready, or `free`'s return |

- `Part`, `BrArgs`: the job's numbers and addresses. `BrArgs.rs`, `BrArgs.R`: the bytes that every claim reads and none
  writes. `BrArgs.W`: the bytes of the output that a claim writes. `BrArgs.row`: the words of a row.
- `BrAt`: what the dispatch gives. `BrBd`: the boundaries.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (Bare lanesOf)
open ProverX64V3Clmul.Ntt.Deep (fr cellOf Frame gbase Rested)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLive)

set_option Elab.async false

@[expose] public section

/-! ## The job -/

/-- **A part of the output**, for one sub-block: where its rows go and its words, the run of positions, the live rows
and their address, and the sub-block's number. -/
structure Part where
  dst : BitVec 64
  dstLen : Nat
  run : BitVec 64
  runLen : Nat
  pos : Nat
  lp : BitVec 64
  live : List Nat
  blk : Nat

/-- **The job's numbers and addresses**: the copy of the closure; the domain's dimension, the first deep layer, the
lanes; the addresses of the environment, its two words, the view of the parts, the word with the captures' address and
the captures; of the log, of the lanes, of `build`'s captures, of the source's captures, of its words' header, of a
sub-block's words, of the dimension, of `deep_start` and of the lanes again; the parts; the table; the source, and the
words that it holds for each task. -/
structure BrArgs where
  v : Arm
  dim : Nat
  deep : Nat
  lanes : Nat
  env : BitVec 64
  e : BitVec 64
  view : BitVec 64
  clp : BitVec 64
  cl : BitVec 64
  aLog : BitVec 64
  aLanes : BitVec 64
  b : BitVec 64
  s : BitVec 64
  vec : BitVec 64
  aSub : BitVec 64
  aDim : BitVec 64
  aDeep : BitVec 64
  aNum : BitVec 64
  parts : BitVec 64
  cnt : Nat
  part : Nat → Part
  ntt : BitVec 64
  ev : BitVec 64
  tb : BitVec 64
  src : BitVec 64
  srcLen : Nat
  ys : Nat → List K

namespace BrArgs

variable (x : BrArgs)

/-- The log of a sub-block's rows, its words, the lines that they need. -/
def lb : Nat := x.dim - x.deep
def words : Nat := x.lanes * 2 ^ x.lb
def need : Nat := (x.words + 7) / 8

/-- Where the source of task `i` starts, in words, and its address. -/
def at_ (i : Nat) : Nat := x.v.n ((x.part i).blk * x.words % x.srcLen) (i * x.words)
def srcAt (i : Nat) : BitVec 64 := x.src + BitVec.ofNat 64 (8 * x.at_ i)

def partAt (i : Nat) : BitVec 64 := x.parts + BitVec.ofNat 64 (48 * i)

/-- The regions of one task that the claims share: the first position of its run, its live rows, its source. -/
def taskRs (i : Nat) : List (BitVec 64 × Nat) :=
  [((x.part i).run, 8), ((x.part i).lp, 8 * (x.part i).live.length), (x.srcAt i, 8 * x.words)]

/-- The regions of the job's words and of its tables. -/
def rs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(x.env, 8), (x.e, 16), (x.view, 24), (x.clp, 8), (x.cl, 24), (x.aLog, 1), (x.aLanes, 8), (x.b, 40), (x.s, 16),
    (x.vec, 24), (x.aSub, 8), (x.aDim, 8), (x.aDeep, 8), (x.aNum, 8), (addrOf scratchTlsIndexLabel, 16)] ++
    (nttRegions x.ntt x.ev x.tb x.dim ++ tableRegions runLayersTables ++
      ((List.range x.cnt).map fun i => (x.partAt i, 48)) ++ (List.range x.cnt).flatMap x.taskRs)

/-- **The bytes that every claim reads and none writes**, with the GOT slots that the closure calls through. -/
def R [Kraken.Labels] (q : BitVec 64) : Prop :=
  InRegions x.rs q ∨ ∃ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, InRange (gotAddr l) 8 q

/-- The bytes of the output that task `i` writes, and the claim's. -/
def outLen (i : Nat) : Nat := 8 * ((x.part i).live.length * x.lanes)
def W (c : Claim) (q : BitVec 64) : Prop := ∃ i, c.start ≤ i ∧ i < c.stop ∧ InRange (x.part i).dst (x.outLen i) q

/-- **Word `l` of row `r` of task `i`'s sub-block** after the deep layers. -/
def row (i r l : Nat) : K :=
  layers (AdditiveNtt.standard x.dim).twiddle x.dim x.deep (x.dim - x.deep)
    (fun q l => lanesOf x.lanes (x.ys i) (q - (x.part i).blk * 2 ^ x.lb) l) ((x.part i).blk * 2 ^ x.lb + r) l

/-- **Task `i`'s rows are in the output**: its live rows, in order. -/
def Good (i : Nat) (d : DataMem) : Prop :=
  ∀ j (h : j < (x.part i).live.length), ∀ l < x.lanes,
    BytesAt d (off (x.part i).dst (8 * (j * x.lanes + l))) (x.row i (x.part i).live[j] l).toBytes

/-- What a claim leaves: its tasks' rows, and no new block. -/
def Q (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  bs = [] ∧ ∀ i, c.start ≤ i → i < c.stop → x.Good i d

/-- **Part `i` in memory**: its six words, the first position, the live rows, the source. -/
structure PartIn [Kraken.Labels] (d : DataMem) (i : Nat) : Prop where
  dst : UsizeAt d (off (x.partAt i) 0) (x.part i).dst.toNat
  dstLen : UsizeAt d (off (x.partAt i) 8) (x.part i).dstLen
  run : UsizeAt d (off (x.partAt i) 16) (x.part i).run.toNat
  runLen : UsizeAt d (off (x.partAt i) 24) (x.part i).runLen
  lp : UsizeAt d (off (x.partAt i) 32) (x.part i).lp.toNat
  liveLen : UsizeAt d (off (x.partAt i) 40) (x.part i).live.length
  pos : UsizeAt d (x.part i).run (x.part i).pos
  live : ∀ j (h : j < (x.part i).live.length), UsizeAt d (off (x.part i).lp (8 * j)) (x.part i).live[j]
  src : KsAt d (x.srcAt i) (x.ys i)

/-- **The job's words in memory.** -/
structure Words [Kraken.Labels] (d : DataMem) : Prop where
  env : UsizeAt d x.env x.e.toNat
  e0 : UsizeAt d (off x.e 0) x.clp.toNat
  e8 : UsizeAt d (off x.e 8) x.view.toNat
  view0 : UsizeAt d (off x.view 0) x.parts.toNat
  view8 : UsizeAt d (off x.view 8) 1
  view16 : UsizeAt d (off x.view 16) x.cnt
  clp : UsizeAt d x.clp x.cl.toNat
  cl0 : UsizeAt d (off x.cl 0) x.aLog.toNat
  cl8 : UsizeAt d (off x.cl 8) x.aLanes.toNat
  cl16 : UsizeAt d (off x.cl 16) x.b.toNat
  log : WordAt d x.aLog 1 x.lb
  lanes : UsizeAt d x.aLanes x.lanes
  b0 : UsizeAt d (off x.b 0) x.s.toNat
  b8 : UsizeAt d (off x.b 8) x.ntt.toNat
  b16 : UsizeAt d (off x.b 16) x.aDim.toNat
  b24 : UsizeAt d (off x.b 24) x.aNum.toNat
  b32 : UsizeAt d (off x.b 32) x.aDeep.toNat
  s0 : UsizeAt d (off x.s 0) x.vec.toNat
  s8 : UsizeAt d (off x.s 8) x.aSub.toNat
  vec8 : UsizeAt d (off x.vec 8) x.src.toNat
  vec16 : UsizeAt d (off x.vec 16) x.srcLen
  sub : UsizeAt d x.aSub x.words
  dim : UsizeAt d x.aDim x.dim
  deep : UsizeAt d x.aDeep x.deep
  num : UsizeAt d x.aNum x.lanes
  table : NttAt d x.ntt x.ev x.tb x.dim
  tabs : ∀ t ∈ runLayersTables, BytesAt d (addrOf t.1) t.2
  part : ∀ i < x.cnt, x.PartIn d i

/-- **The shape of task `i`**: its sub-block, its live rows in order, the output's part, and its source. -/
structure TaskOk (i : Nat) : Prop where
  blk : (x.part i).pos / 2 ^ x.lb = (x.part i).blk
  blkLt : (x.part i).blk < 2 ^ x.deep
  runLen : (x.part i).runLen ≠ 0
  some : 0 < (x.part i).live.length
  sorted : (x.part i).live.Pairwise (· ≤ ·)
  row : ∀ r ∈ (x.part i).live, r < 2 ^ x.lb
  dst : (x.part i).dstLen = (x.part i).live.length * x.lanes
  src : x.at_ i + x.words ≤ x.srcLen
  ys : (x.ys i).length = x.words
  lpNe : (x.part i).lp ≠ 0
  srcNe : x.srcAt i ≠ 0

/-- **The job's shape.** -/
structure Shape : Prop where
  deep : x.deep ≤ x.dim
  dim : x.dim ≤ 63
  dimPos : 0 < x.dim
  pos : 0 < x.lanes
  fits : x.lanes * 2 ^ x.dim ≤ 2 ^ 61
  srcLen : x.srcLen ≤ 2 ^ 61
  cnt : x.cnt < 2 ^ 58
  task : ∀ i < x.cnt, x.TaskOk i

end BrArgs

/-! ## The frame -/

/-- **The frame's words**, by offset: after the prologue; from the head on; a task's words, at the borrow; and with the
task's number and its sub-block, from the borrow on. -/
def proW (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(72, reg m0 .rdx), (112, reg m0 .rbx), (120, reg m0 .r12), (128, reg m0 .r13), (136, reg m0 .r14),
    (144, reg m0 .r15), (152, reg m0 .rbp)]
def headW (x : BrArgs) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  (16, cell) :: (32, cell + 8#64) :: (64, x.e) :: proW m0
def capW (x : BrArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  (88, BitVec.ofNat 64 (x.part i).dstLen) :: (x.v.n 40 48, BitVec.ofNat 64 (x.part i).live.length) ::
    (56, (x.part i).lp) :: (24, BitVec.ofNat 64 x.words) :: (96, x.aLanes) :: headW x m0 cell
def blkW (x : BrArgs) (i : Nat) : Nat × BitVec 64 := (x.v.n 104 80, BitVec.ofNat 64 (x.part i).blk)
def bodyW (x : BrArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  (x.v.n 80 40, BitVec.ofNat 64 i) :: blkW x i :: capW x m0 i cell

/-- **The registers of task `i`**: `build`'s captures, and the output's part. -/
structure Task (x : BrArgs) (i : Nat) (r : Reg64 → BitVec 64) : Prop where
  r12 : r .r12 = x.b
  r14 : r .r14 = (x.part i).dst

/-! ## The scratch of a task -/

/-- **The lines `line` of the borrowed scratch are ready to use, or to resize** (there, or at the return of
`do_reserve_and_handle`). -/
structure Ready [Host] (k : Nat) (x : BrArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame (bodyW x m0 i cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  task : Task x i (reg st.data)
  place : (st.pc = Host.addrOf (k + x.v.n 149 148) ∧ x.words ≤ 8 * len ∧
      reg st.data x.v.wr = BitVec.ofNat 64 x.words ∧ reg st.data .rbp = BitVec.ofNat 64 (8 * len) ∧
      reg st.data .r15 = cell) ∨
    ((st.pc = Host.addrOf (k + x.v.n 268 247) ∨
        (st.pc = Host.addrOf (k + x.v.n 113 112) ∧ reg st.data .r15 = BitVec.ofNat 64 len)) ∧
      8 * len < x.words ∧ x.need ≤ line.2 ∧ reg st.data .rbx = BitVec.ofNat 64 (x.need - len) ∧
      reg st.data .rbp = BitVec.ofNat 64 x.need ∧ reg st.data .r13 = BitVec.ofNat 64 len)

/-- **The closure's call of `do_reserve_and_handle`**, for the lines `line`, with the callee-saved registers `sv`. -/
def resOf [Host] (k : Nat) (x : BrArgs) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (sv : Reg64 → BitVec 64) : ReservePcsSeg.Res where
  base := gbase m0
  cell := cell + 8#64
  ret := (Host.addrOf (k + x.v.n 268 247)).toBitVec
  cap := BitVec.ofNat 64 line.2
  ptr := line.1
  sv := sv

/-- **The numbers of a growth**: the capacity is too small, the new capacity `nc` is enough; and the closure's registers
that the growth keeps. -/
structure Nums (x : BrArgs) (i : Nat) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) :
    Prop where
  short : 8 * len < x.words
  few : line.2 < x.need
  le : len ≤ line.2
  enough : x.need ≤ nc.toNat
  small : 64 * nc.toNat + 64 ≤ 2 ^ 63
  rbx : sv .rbx = BitVec.ofNat 64 (x.need - len)
  rbp : sv .rbp = BitVec.ofNat 64 x.need
  r13 : sv .r13 = BitVec.ofNat 64 len
  task : Task x i sv

/-- **At the return of `posix_memalign`** in `finish_grow` (placed at `kf`), for the old capacity 0 (98) or not (66).
`do_reserve_and_handle` is placed at `ka`. -/
structure Asked [Host] (k ka kf : Nat) (x : BrArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gbase m0 + 8#64
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  nums : Nums x i line len sv nc
  place : (line.2 = 0 ∧ st.pc = Host.addrOf (kf + 98) ∧
      ReservePcsSeg.Mid (resOf k x m0 cell line sv) ka nc 64#64 (sv .r12) st.data) ∨
    (line.2 ≠ 0 ∧ st.pc = Host.addrOf (kf + 66) ∧
      ReservePcsSeg.Mid (resOf k x m0 cell line sv) ka nc 64#64 64#64 st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))

/-- **At the return of `free`** of the old lines `line`; the new block is at `q`. -/
structure Freed [Host] (k ka kf : Nat) (x : BrArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kf + 80)
  rsp : rspOf st.data = gbase m0 + 8#64
  bare : Bare st.data.dmem cell len
  nums : Nums x i line len sv nc
  mid : ReservePcsSeg.Mid (resOf k x m0 cell line sv) ka nc 64#64 q st.data
  align : q.toNat % 64 = 0

/-! ## Where a claim is -/

/-- The claim's entry: the arguments, and its stack. -/
structure BrPre (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) : Prop where
  rdi : reg m0 .rdi = x.env
  lo : (reg m0 .rsi).toNat = c.start
  hi : (reg m0 .rdx).toNat = c.stop
  stack : StackOk m0 D.S
  align : (rspOf m0).toNat % 16 = 8
  stk : rspOf m0 = D.stk c.worker

/-- The entry. -/
def At0 (D : Disp) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = D.job.entry ∧ (∀ r, reg st.data r = reg m0 r) ∧ Frame [] m0 st.data.dmem ∧ Rested D c tk st.data.dmem

/-- Before task `i`: `__tls_get_addr`'s return, or the head. -/
def At1 [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧ reg st.data .rbx = BitVec.ofNat 64 i ∧
    reg st.data .r13 = x.e ∧
    ((st.pc = Host.addrOf (k + 15) ∧ reg st.data .rax = D.tbs c.worker ∧ Frame (proW m0) m0 st.data.dmem) ∨
      (st.pc = Host.addrOf (k + 30) ∧ reg st.data .r15 = cellOf D c ∧
        Frame (headW x m0 (cellOf D c)) m0 st.data.dmem))

/-- `register`'s return, or the borrow. The sub-block's number is in the frame of one copy and in RBP of the other. -/
def At2 [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧
    (st.pc = Host.addrOf (k + x.v.n 257 236) ∨ st.pc = Host.addrOf (k + x.v.n 90 89)) ∧
    reg st.data .r15 = cellOf D c ∧ reg st.data .rbx = BitVec.ofNat 64 i ∧ Task x i (reg st.data) ∧
    Frame (capW x m0 i (cellOf D c)) m0 st.data.dmem ∧
    x.v.n (Frame [blkW x i] m0 st.data.dmem) (reg st.data .rbp = BitVec.ofNat 64 (x.part i).blk)

/-- The lines are ready; or `posix_memalign` returned, with the block `(q, 64 * nc)` or with none. -/
def At3 [Host] (k ka kf : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ line len, (tk = lineTok line ∧ Ready k x m0 i (cellOf D c) line len st) ∨
    ∃ sv nc, Asked k ka kf x m0 i (cellOf D c) line len sv nc st ∧
      Frame (bodyW x m0 i (cellOf D c)) m0 st.data.dmem ∧
      ((tk = lineTok line ∧ (reg st.data .rax).setWidth 32 ≠ 0#32) ∨
        ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
          ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q ∧ q.toNat % 64 = 0)

/-- The lines are ready; or `free` took the old lines, and the worker holds the new block only. -/
def At4 [Host] (k ka kf : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (∃ line len, tk = lineTok line ∧ Ready k x m0 i (cellOf D c) line len st) ∨
    ∃ line len sv nc q, tk = [(q, 64 * nc.toNat)] ∧ Freed k ka kf x m0 i (cellOf D c) line len sv nc q st ∧
      Frame (bodyW x m0 i (cellOf D c)) m0 st.data.dmem

/-- The claim has returned, its worker's scratch at rest. -/
def BrFin (D : Disp) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m0 r) ∧
    Rested D c tk st.data.dmem

/-- **The claim before its own segment `e` of task `i`.** -/
def BrOwn [Host] (k ka kf : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i e : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  match e with
  | 0 => i < c.stop ∧ At1 k D x c m0 i tk st
  | 1 => i < c.stop ∧ At2 k D x c m0 i tk st
  | 2 => i < c.stop ∧ At3 k ka kf D x c m0 i tk st
  | _ => i < c.stop ∧ At4 k ka kf D x c m0 i tk st

/-- **The number of a claim's segments.** -/
def segs (c : Claim) : Nat := 1 + 4 * (c.stop - c.start)

/-- **Where the claim is at boundary `n`**, without the output and the shared bytes. -/
def BrAtB [Host] (k ka kf : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (n : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  BrPre D x c m0 ∧ st.data.df = false ∧
    match n with
    | 0 => At0 D c m0 tk st
    | n + 1 => (c.start + n / 4 = c.stop ∧ n % 4 = 0 ∧ BrFin D c m0 tk st) ∨
        BrOwn k ka kf D x c m0 (c.start + n / 4) (n % 4) tk st

/-- **The boundaries**: the shared bytes are the dispatch's, and the rows of the tasks behind are in the output. -/
def BrBd [Host] (k ka kf : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (n : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  BrAtB k ka kf D x c m0 n tk st ∧ (∀ q, x.R q → st.data.dmem.get? q = D.mem.get? q) ∧
    ∀ i, c.start ≤ i → i < c.start + (n - 1) / 4 → x.Good i st.data.dmem

/-! ## The site -/

/-- **What the dispatch of the job gives**: the pool's facts at the entry, the places of the closure and of its callees,
the job's arguments, its regions, and the contract of `run_layers`.

- `stop`: the dispatch may stop where the growth of the scratch was refused.
- `small`: a task asks for so few lines that their layout does not overflow.
- `bytes`: a byte that the claims read, or a byte of the output's parts, is shared data memory, off the runtime's, the
  pool's and the scratches' cells.
- `outNw`, `outOff`, `outApart`: the output's parts are apart from each other and from what the claims read.
- `rsGot`: the job's regions hold no byte of the runtime's GOT slots (`run_layers` reads `memcpy`'s slot and a task's
  source). -/
structure BrAt [Host] (D : Disp) (x : BrArgs) (k ka kf kr N0 : Nat) : Prop where
  entryOk : LocalJob.EntryOk D
  stop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st
  small : x.need < 2 ^ 55
  code : NativeRustcX64.Placed x.v.code k
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  layers : RunLayersLive N0
  entry : D.job.entry = Host.addrOf (k + 0)
  data : D.job.data = x.env
  tasks : D.job.tasks = x.cnt
  roomRt : D.rt.budget + 288 ≤ D.S
  roomLay : D.rt.budget + N0 + 208 ≤ D.S
  shape : x.Shape
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  words : x.Words D.mem
  bytes : ∀ q, x.R q ∨ (∃ i < x.cnt, InRange (x.part i).dst (x.outLen i) q) → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  rsGot : ∀ q, InRegions x.rs q → GotApart q 1
  outNw : ∀ i < x.cnt, NoWrap (x.part i).dst (x.outLen i)
  outOff : ∀ i < x.cnt, ∀ q, InRange (x.part i).dst (x.outLen i) q → ¬ x.R q ∧ ¬ D.Fixed q
  outApart : ∀ i < x.cnt, ∀ j < x.cnt, i ≠ j → ∀ q, InRange (x.part i).dst (x.outLen i) q →
    ¬ InRange (x.part j).dst (x.outLen j) q
  cells : CellsGot D.T D.tbs D.off
  tls : TlsIndexAt D.mem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff D.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0

/-- **A claim in a state of the dispatch**, in the memory `d`. -/
structure Cx [Host] (D : Disp) (x : BrArgs) (k ka kf kr N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (d : DataMem) : Prop where
  at_ : BrAt D x k ka kf kr N0
  co : ClaimOf D.T D.job.tasks c
  pre : BrPre D x c m0
  words : ∀ q, x.R q → d.get? q = D.mem.get? q
  solid : Solid D γ d
  hands : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q
  ghost : GhostOk D.rt D.T γ d

/-- The bytes that a claim's own code reads and writes before the copies: no byte of the output. -/
abbrev Rd0 [Kraken.Labels] (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jRd D True (fun _ => x.R) (fun _ _ => False) c m0 γ
abbrev Wr0 (D : Disp) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jWr D True (fun _ _ => False) c m0 γ

/-- A boundary of task `i`, whatever its number. -/
def Loc (D : Disp) (x : BrArgs) (i : Nat)
    (A : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData)
    (_ : Nat) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  BrPre D x c m0 ∧ st.data.df = false ∧ i < c.stop ∧ A c m0 i tk st

/-- `SegPost` before the copies: no rows, no fact of the claim's. -/
abbrev Post0 [Kraken.Labels] (D : Disp)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData)
    (e : Nat) (γ : Ghost) (st : MachineState) (fr : BitVec 64 → Prop) (st' : MachineState) : Prop :=
  SegPost D True False (fun _ _ => False) (fun _ _ _ => True) (fun _ => 0) B c m0 e γ st fr st'

end

end ProverX64V3Clmul.Ntt.BuiltRows
