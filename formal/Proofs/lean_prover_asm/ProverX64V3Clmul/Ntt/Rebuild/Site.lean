module

public import ProverX64V3Clmul.Ntt.Rebuild.Walks
public import ProverX64V3Clmul.Ntt.BuiltRows.Site
public import ProverX64V3Clmul.Ntt.GatheredRun.FillRun
public import ProverAsm.Model.Ntt.Drivers.Rebuild
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the site, and where a claim is

A claim takes the batches of 8 residues from its start to its stop. It borrows its worker's `SCRATCH` once. It writes,
    in
each sub-block of the rows built, the 8 rows of each of its batches, its stack, its worker's cell, and the blocks in its
worker's hands. It has five segments:

| boundary | state |
| --- | --- |
| 0 | the entry |
| 1 | `__tls_get_addr`'s return (28) |
| 2 | the borrow (34), or `register`'s return (619) |
| 3 | the lines ready (84), or `posix_memalign`'s return |
| 4 | the lines ready, or `free`'s return |
| 5 | the return |

- `RbArgs`: the job's numbers and addresses. `RbArgs.rs`, `RbArgs.R`: the bytes that every claim reads and none writes.
  `RbArgs.W`: the bytes of the rows built that a claim writes. `RbArgs.cell`, `RbArgs.val`: a word there and its value.
- `RbAt`: what the dispatch gives. `RbBd`: the boundaries.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.Fill (StageAt stageOf)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLive)

set_option Elab.async false

@[expose] public section

/-! ## The job -/

/-- **The job's numbers and addresses**: the plan, the message, its lanes and its address; the sub-blocks; for each
coset its first sub-block, its number, its live rows and their address; the addresses of the environment, of its words,
of the rows built and of the cosets' records; and those of the table. -/
structure RbArgs where
  p : Plan
  msg : Array K
  nLanes : Nat
  msgPtr : BitVec 64
  subs : List Nat
  cnt : Nat
  start : Nat → Nat
  coset : Nat → Nat
  live : Nat → List Nat
  lp : Nat → BitVec 64
  env : BitVec 64
  aRows : BitVec 64
  aN : BitVec 64
  self : BitVec 64
  aDeep : BitVec 64
  aStart : BitVec 64
  aOut : BitVec 64
  aSub : BitVec 64
  out : BitVec 64
  recs : BitVec 64
  ntt : BitVec 64
  ev : BitVec 64
  tb : BitVec 64

namespace RbArgs

variable (x : RbArgs)

/-- The lanes; the rows of a group, and the rows of a sub-block; the words of a sub-block; the rows built. -/
abbrev n : Nat := x.p.numNtts
def g : Nat := x.p.deepStart - x.p.start
def rows : Nat := 2 ^ x.g
def ls : Nat := x.p.logSub
def subLen : Nat := x.n * 2 ^ x.ls
def outRows : Nat := x.subs.length * 2 ^ x.ls

/-- The words that a claim needs in the scratch, the stage's and the transform's, and the lines. -/
def words : Nat := x.rows * 128
def need : Nat := x.rows * 16

/-- Row `r` of the rows built, and its word `l`; the value that the job writes there. -/
def rowAt (r : Nat) : BitVec 64 := x.out + BitVec.ofNat 64 (8 * (r * x.n))
def val (r l : Nat) : K := rebuildT x.p x.msg x.nLanes x.subs r l

def recAt (i : Nat) : BitVec 64 := x.recs + BitVec.ofNat 64 (48 * i)

/-- The regions of the job's words and of its tables, of the message, of the cosets' records and of their live rows. -/
def rs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(x.env, 64), (x.aRows, 8), (x.aN, 8), (x.self, 72), (x.aDeep, 8), (x.aStart, 8), (x.aOut, 8), (x.aSub, 8),
    (addrOf scratchTlsIndexLabel, 16), (x.msgPtr, 8 * x.msg.size)] ++
    (nttRegions x.ntt x.ev x.tb x.p.logD ++ tableRegions runLayersTables ++
      ((List.range x.cnt).map fun i => (x.recAt i, 48)) ++
        (List.range x.cnt).map fun i => (x.lp i, 8 * (x.live i).length))

/-- **The bytes that every claim reads and none writes**, with the GOT slots that the closure calls through. -/
def R [Kraken.Labels] (q : BitVec 64) : Prop :=
  InRegions x.rs q ∨ ∃ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, InRange (gotAddr l) 8 q

/-- **The bytes of the rows built that a claim writes**: the rows of its batches, in each sub-block. -/
def W (c : Claim) (q : BitVec 64) : Prop :=
  ∃ r < x.outRows, c.start ≤ r % 2 ^ x.ls / 8 ∧ r % 2 ^ x.ls / 8 < c.stop ∧ InRange (x.rowAt r) (8 * x.n) q

/-- What a claim leaves: the rows of its batches, and no new block. -/
def Q (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  bs = [] ∧ ∀ r < x.outRows, c.start ≤ r % 2 ^ x.ls / 8 → r % 2 ^ x.ls / 8 < c.stop → ∀ l < x.n,
    BytesAt d (off (x.rowAt r) (8 * l)) (x.val r l).toBytes

/-- **Record `i` in memory**: its first and last sub-blocks, its coset, its live rows. -/
structure RecIn (d : DataMem) (i : Nat) : Prop where
  lo : UsizeAt d (off (x.recAt i) 0) (x.start i)
  hi : UsizeAt d (off (x.recAt i) 8) (x.start i + (x.live i).length)
  coset : UsizeAt d (off (x.recAt i) 16) (x.coset i)
  lp : UsizeAt d (off (x.recAt i) 32) (x.lp i).toNat
  len : UsizeAt d (off (x.recAt i) 40) (x.live i).length
  live : ∀ j (h : j < (x.live i).length), UsizeAt d (off (x.lp i) (8 * j)) (x.live i)[j]

/-- **The job's words in memory.** -/
structure Words [Kraken.Labels] (d : DataMem) : Prop where
  e0 : UsizeAt d (off x.env 0) x.aRows.toNat
  e8 : UsizeAt d (off x.env 8) x.aN.toNat
  e16 : UsizeAt d (off x.env 16) x.self.toNat
  e24 : UsizeAt d (off x.env 24) x.ntt.toNat
  e32 : UsizeAt d (off x.env 32) x.aDeep.toNat
  e40 : UsizeAt d (off x.env 40) x.aStart.toNat
  e48 : UsizeAt d (off x.env 48) x.aOut.toNat
  e56 : UsizeAt d (off x.env 56) x.aSub.toNat
  rows : UsizeAt d x.aRows x.rows
  n : UsizeAt d x.aN x.n
  recs : UsizeAt d (off x.self 8) x.recs.toNat
  cnt : UsizeAt d (off x.self 16) x.cnt
  stage : StageAt d (x.self + 24#64) (stageOf (rebuildGp x.p) x.msgPtr x.msg.size x.nLanes)
  deep : UsizeAt d x.aDeep x.p.deepStart
  start : UsizeAt d x.aStart x.p.start
  out : UsizeAt d x.aOut x.out.toNat
  sub : UsizeAt d x.aSub x.subLen
  msg : KsAt d x.msgPtr x.msg.toList
  table : NttAt d x.ntt x.ev x.tb x.p.logD
  tabs : ∀ t ∈ runLayersTables, BytesAt d (addrOf t.1) t.2
  coset : ∀ i < x.cnt, x.RecIn d i

/-- **The shape of coset `i`**: the next one's first sub-block, its live rows in order,
    each the row of its sub-block. -/
structure CosetOk (i : Nat) : Prop where
  next : x.start (i + 1) = x.start i + (x.live i).length
  some : 0 < (x.live i).length
  sorted : (x.live i).Pairwise (· ≤ ·)
  row : ∀ r ∈ x.live i, r < x.rows
  lt : x.coset i < 2 ^ x.p.start
  sub : ∀ j (h : j < (x.live i).length), x.subs[x.start i + j]? = Option.some (x.coset i * x.rows + (x.live i)[j])
  lpNe : x.lp i ≠ 0

/-- **The job's shape.** -/
structure Shape : Prop where
  start : x.p.start ≤ x.p.deepStart
  deep : x.p.deepStart ≤ x.p.logD
  dim : x.p.logD ≤ 63
  sub8 : 3 ≤ x.ls
  n8 : x.n % 8 = 0
  pos : 0 < x.n
  fits : x.n * 2 ^ x.p.logD ≤ 2 ^ 61
  data : 0 < x.nLanes
  lanes : x.nLanes ≤ x.n
  size : x.msg.size = x.nLanes * 2 ^ (x.p.logD - x.p.start)
  cntPos : 0 < x.cnt
  first : x.start 0 = 0
  last : x.start x.cnt = x.subs.length
  coset : ∀ i < x.cnt, x.CosetOk i

end RbArgs

/-! ## The frame -/

/-- **The frame's words**, by offset: after the prologue, and from the borrow on. -/
def proW (x : RbArgs) (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(72, reg m0 .rdx), (112, x.aN), (64, x.self), (168, x.ntt), (160, x.aDeep), (152, x.aStart), (32, x.aOut),
    (24, x.aSub), (272, reg m0 .rbx), (280, reg m0 .r12), (288, reg m0 .r13), (296, reg m0 .r14), (304, reg m0 .r15),
    (312, reg m0 .rbp)]
def headW (x : RbArgs) (m0 : MachineData) : List (Nat × BitVec 64) := (56, reg m0 .rsi) :: proW x m0
def capW (x : RbArgs) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) := (16, cell) :: headW x m0

/-- **The registers of a claim** while its lines grow: the words that it needs, and the rows. -/
structure Task (x : RbArgs) (r : Reg64 → BitVec 64) : Prop where
  rbx : r .rbx = BitVec.ofNat 64 x.words
  rbp : r .rbp = BitVec.ofNat 64 x.rows

/-! ## The scratch -/

/-- **The lines `line` of the borrowed scratch are ready to use, or to resize** (there, or at the return of
`do_reserve_and_handle`). -/
structure Ready [Host] (k : Nat) (x : RbArgs) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame (capW x m0 cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  task : Task x (reg st.data)
  place : (st.pc = Host.addrOf (k + 84) ∧ x.words ≤ 8 * len ∧ reg st.data .r13 = BitVec.ofNat 64 (8 * len) ∧
      reg st.data .r14 = cell) ∨
    ((st.pc = Host.addrOf (k + 637) ∨
        (st.pc = Host.addrOf (k + 55) ∧ reg st.data .rcx = cell ∧ reg st.data .r12 = BitVec.ofNat 64 len)) ∧
      8 * len < x.words ∧ x.need ≤ line.2 ∧ reg st.data .r14 = BitVec.ofNat 64 (x.need - len) ∧
      reg st.data .r13 = BitVec.ofNat 64 x.need ∧ reg st.data .r15 = BitVec.ofNat 64 len)

/-- **The closure's call of `do_reserve_and_handle`**, for the lines `line`, with the callee-saved registers `sv`. -/
def resOf [Host] (k : Nat) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (sv : Reg64 → BitVec 64) : ReservePcsSeg.Res where
  base := gbase m0
  cell := cell + 8#64
  ret := (Host.addrOf (k + 637)).toBitVec
  cap := BitVec.ofNat 64 line.2
  ptr := line.1
  sv := sv

/-- **The numbers of a growth**: the capacity is too small, the new capacity `nc` is enough; and the closure's registers
that the growth keeps. -/
structure Nums (x : RbArgs) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) :
    Prop where
  short : 8 * len < x.words
  few : line.2 < x.need
  le : len ≤ line.2
  enough : x.need ≤ nc.toNat
  small : 64 * nc.toNat + 64 ≤ 2 ^ 63
  r14 : sv .r14 = BitVec.ofNat 64 (x.need - len)
  r13 : sv .r13 = BitVec.ofNat 64 x.need
  r15 : sv .r15 = BitVec.ofNat 64 len
  task : Task x sv

/-- **At the return of `posix_memalign`** in `finish_grow` (placed at `kf`), for the old capacity 0 (98) or not (66).
`do_reserve_and_handle` is placed at `ka`. -/
structure Asked [Host] (k ka kf : Nat) (x : RbArgs) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gbase m0 + 8#64
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  nums : Nums x line len sv nc
  place : (line.2 = 0 ∧ st.pc = Host.addrOf (kf + 98) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 (sv .r12) st.data) ∨
    (line.2 ≠ 0 ∧ st.pc = Host.addrOf (kf + 66) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 64#64 st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))

/-- **At the return of `free`** of the old lines `line`; the new block is at `q`. -/
structure Freed [Host] (k ka kf : Nat) (x : RbArgs) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kf + 80)
  rsp : rspOf st.data = gbase m0 + 8#64
  bare : Bare st.data.dmem cell len
  nums : Nums x line len sv nc
  mid : ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 q st.data
  align : q.toNat % 64 = 0

/-! ## Where a claim is -/

/-- The claim's entry: the arguments, and its stack. -/
structure RbPre (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) : Prop where
  rdi : reg m0 .rdi = x.env
  lo : (reg m0 .rsi).toNat = c.start
  hi : (reg m0 .rdx).toNat = c.stop
  stack : StackOk m0 D.S
  align : (rspOf m0).toNat % 16 = 8
  stk : rspOf m0 = D.stk c.worker

/-- The entry. -/
def At0 (D : Disp) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = D.job.entry ∧ (∀ r, reg st.data r = reg m0 r) ∧ Frame [] m0 st.data.dmem ∧ Rested D c tk st.data.dmem

/-- `__tls_get_addr`'s return. -/
def At1 [Host] (k : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat))
    (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ st.pc = Host.addrOf (k + 28) ∧ rspOf st.data = fr m0 8 ∧
    reg st.data .rax = D.tbs c.worker ∧ reg st.data .rbp = BitVec.ofNat 64 x.rows ∧
    Frame (headW x m0) m0 st.data.dmem

/-- `register`'s return, or the borrow. -/
def At2 [Host] (k : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat))
    (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧
    (st.pc = Host.addrOf (k + 619) ∨ st.pc = Host.addrOf (k + 34)) ∧ reg st.data .r14 = cellOf D c ∧
    reg st.data .rbp = BitVec.ofNat 64 x.rows ∧ Frame (headW x m0) m0 st.data.dmem

/-- The lines are ready; or `posix_memalign` returned, with the block `(q, 64 * nc)` or with none. -/
def At3 [Host] (k ka kf : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ line len, (tk = lineTok line ∧ Ready k x m0 (cellOf D c) line len st) ∨
    ∃ sv nc, Asked k ka kf x m0 (cellOf D c) line len sv nc st ∧
      Frame (capW x m0 (cellOf D c)) m0 st.data.dmem ∧
      ((tk = lineTok line ∧ (reg st.data .rax).setWidth 32 ≠ 0#32) ∨
        ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
          ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q ∧ q.toNat % 64 = 0)

/-- The lines are ready; or `free` took the old lines, and the worker holds the new block only. -/
def At4 [Host] (k ka kf : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (∃ line len, tk = lineTok line ∧ Ready k x m0 (cellOf D c) line len st) ∨
    ∃ line len sv nc q, tk = [(q, 64 * nc.toNat)] ∧ Freed k ka kf x m0 (cellOf D c) line len sv nc q st ∧
      Frame (capW x m0 (cellOf D c)) m0 st.data.dmem

/-- The claim has returned, its worker's scratch at rest. -/
def RbFin (D : Disp) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m0 r) ∧
    Rested D c tk st.data.dmem

/-- **The number of a claim's segments.** -/
def segs (_ : Claim) : Nat := 5

/-- **Where the claim is at boundary `n`**, without the rows built and the shared bytes. -/
def RbAtB [Host] (k ka kf : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (n : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  RbPre D x c m0 ∧ st.data.df = false ∧
    match n with
    | 0 => At0 D c m0 tk st
    | 1 => At1 k D x c m0 tk st
    | 2 => At2 k D x c m0 tk st
    | 3 => At3 k ka kf D x c m0 tk st
    | 4 => At4 k ka kf D x c m0 tk st
    | _ => RbFin D c m0 tk st

/-- **The boundaries**: the shared bytes are the dispatch's. -/
def RbBd [Host] (k ka kf : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (n : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  RbAtB k ka kf D x c m0 n tk st ∧ ∀ q, x.R q → st.data.dmem.get? q = D.mem.get? q

/-! ## The site -/

/-- **What the dispatch of the job gives**: the pool's facts at the entry, the places of the closure and of its callees,
the job's arguments, its regions, and the contract of `run_layers`.

- `stop`: the dispatch may stop where the growth of the scratch was refused.
- `small`: a task asks for so few lines that their layout does not overflow.
- `bytes`: a byte that the claims read, or a byte of the rows built, is shared data memory, off the runtime's, the
  pool's and the scratches' cells.
- `outOff`: the rows built are apart from what the claims read.
- `outAl`: they are on whole words. -/
structure RbAt [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) : Prop where
  entryOk : LocalJob.EntryOk D
  stop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st
  small : x.need < 2 ^ 55
  code : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code k
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  fill : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl
  layers : RunLayersLive N0
  entry : D.job.entry = Host.addrOf (k + 0)
  data : D.job.data = x.env
  tasks : D.job.tasks = 2 ^ x.ls / 8
  roomRt : D.rt.budget + 448 ≤ D.S
  roomLay : D.rt.budget + N0 + 368 ≤ D.S
  roomFill : 504 ≤ D.S
  shape : x.Shape
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  words : x.Words D.mem
  bytes : ∀ q, x.R q ∨ InRange x.out (8 * (x.outRows * x.n)) q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  outNw : NoWrap x.out (8 * (x.outRows * x.n))
  outAl : x.out.toNat % 8 = 0
  outOff : ∀ q, InRange x.out (8 * (x.outRows * x.n)) q → ¬ x.R q ∧ ¬ D.Fixed q
  cells : CellsGot D.T D.tbs D.off
  tls : TlsIndexAt D.mem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff D.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0

/-- **A claim in a state of the dispatch**, in the memory `d`. -/
structure Cx [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (d : DataMem) : Prop where
  at_ : RbAt D x k ka kf kr kl N0
  co : ClaimOf D.T D.job.tasks c
  pre : RbPre D x c m0
  words : ∀ q, x.R q → d.get? q = D.mem.get? q
  solid : Solid D γ d
  hands : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q
  ghost : GhostOk D.rt D.T γ d

/-- The bytes that a claim's own code reads and writes before the copies: no byte of the output. -/
abbrev Rd0 [Kraken.Labels] (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jRd D True (fun _ => x.R) (fun _ _ => False) c m0 γ
abbrev Wr0 (D : Disp) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jWr D True (fun _ _ => False) c m0 γ

/-- A boundary of the claim, whatever its number. -/
def Loc (D : Disp) (x : RbArgs) (A : Claim → MachineData → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim)
    (m0 : MachineData) (_ : Nat) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  RbPre D x c m0 ∧ st.data.df = false ∧ A c m0 tk st

/-- `SegPost` before the last segment: no rows, no fact of the claim's. -/
abbrev Post0 [Kraken.Labels] (D : Disp)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData)
    (e : Nat) (γ : Ghost) (st : MachineState) (fr : BitVec 64 → Prop) (st' : MachineState) : Prop :=
  SegPost D True False (fun _ _ => False) (fun _ _ _ => True) (fun _ => 0) B c m0 e γ st fr st'

end

end ProverX64V3Clmul.Ntt.Rebuild
