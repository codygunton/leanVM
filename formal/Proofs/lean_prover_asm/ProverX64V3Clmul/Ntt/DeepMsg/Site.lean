module

public import ProverX64V3Clmul.Ntt.HandOver.Pool
public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
public import ProverX64V3Clmul.Ntt.GatheredRun.GrowWalks
public import ProverAsm.Model.Ntt.Drivers.Deep
public import Bridge.ProverX64V3Clmul.Code.Ntt.WithMessageClosure1
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool: the site, and where a claim is

`with_message` builds each task's rows in its worker's scratch from a message held apart, and hands them to the sink from there. There is no output buffer (`Words.out` is `None`), for two reasons: in the prover the
domain has more rows than the message (`log_inv_rate` is at least 1), so the pass gets a message only where it has every layer of the encode; and on x86-64 (`REBUILD_OVER_STORE`) the rows of a deferred pass are
built for the sink only and not stored. An encode with a pass before this one gives it rows in place and no message.

A task has whole replicas of the message (`Shape.reps`). With one replica (`lm = lt`) the code gives the message to `run_layers` as its source and copies nothing. With more (`lm < lt`) it copies them into the
scratch, and `run_layers` has no source. The theorem covers both.

So a claim writes no shared byte: only its stack, its worker's `SCRATCH` cell, and the blocks in its
worker's hands. The scratch is borrowed once for a claim, not once for a task. Before its first task a claim has five segments of its own, before each later task one, and one after the last:

| segment | from | to |
| --- | --- | --- |
| 0, first task | the entry | `__tls_get_addr`'s return (36) |
| 1 | there | the borrow (42), or `register`'s return (355) |
| 2 | there | the lines ready, or `posix_memalign`'s return |
| 3 | there | the lines ready, or `free`'s return |
| 4 | there | the sink's entry for the first task |
| 0, later task | the sink's return (227) | the sink's entry for the task |
| 0, after the last | the sink's return | the closure's return |

- `MsgArgs`: the job's numbers and addresses. `MsgArgs.rs`, `MsgArgs.R`: the bytes that every claim reads and none writes.
- `MsgAt`: what the dispatch gives, on the memory at its entry. `MsgGlob`: what stays between any two moves.
- `MsgBd`: the claim at its own segment. `MsgFrm`: what it needs while a call of the sink runs.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (Bare RunLayersWide)

set_option Elab.async false

@[expose] public section

/-! ## The job -/

/-- **The job's numbers and addresses**: the plan, the log of a task's rows, the message and the log of its rows; the address of the environment and the words that it holds (`MsgArgs.Words`); the table's
buffers; and the sink. -/
structure MsgArgs where
  p : Plan
  lt : Nat
  lm : Nat
  msg : List K
  env : BitVec 64
  a0 : BitVec 64
  out : BitVec 64
  a2 : BitVec 64
  mp : BitVec 64
  ntt : BitVec 64
  ev : BitVec 64
  tb : BitVec 64
  a6 : BitVec 64
  a7 : BitVec 64
  a8 : BitVec 64
  a9 : BitVec 64
  a10 : BitVec 64
  a11 : BitVec 64
  s : Sink

/-- **The message's replicas**, as the state before the deep layers: row `q` is the message's row `q` modulo its `2^lm` rows. -/
def replicas (msg : List K) (numNtts lm : Nat) : Buf := fun q l ↦ msg.getD (q % 2 ^ lm * numNtts + l) 0

namespace MsgArgs

variable (x : MsgArgs)

/-- The words of a task, and the number of tasks: the whole domain. -/
def chunk : Nat := x.p.numNtts * 2 ^ x.lt
def tasks : Nat := 2 ^ (x.p.logD - x.lt)

/-- The regions of the job's words, of the message and of the tables. -/
def rs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(x.env, 96), (x.a0, 8), (x.out, 16), (x.a2, 8), (x.mp, 8 * x.msg.length), (x.a6, 8), (x.a7, 8), (x.a8, 8), (x.a9, 8), (x.a10, 16), (x.a11, 8),
    (x.s.vtable + BitVec.ofNat 64 vtableCall, 8), (addrOf scratchTlsIndexLabel, 16)] ++ (nttRegions x.ntt x.ev x.tb x.p.logD ++ tableRegions runLayersTables)

/-- **The bytes that every claim reads and none writes**, with the GOT slots that the closure calls through. -/
def R [Kraken.Labels] (q : BitVec 64) : Prop := InRegions x.rs q ∨ ∃ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, InRange (gotAddr l) 8 q

/-- **The job's words in memory**: the environment and what it points to, the message, the sink's `call` slot, the table, and the read-only tables. `out`: there is no output buffer. -/
structure Words [Kraken.Labels] (d : DataMem) : Prop where
  env : WordsAt d x.env [(0, x.a0.toNat), (8, x.out.toNat), (16, x.a2.toNat), (24, x.mp.toNat), (32, x.msg.length), (40, x.ntt.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat),
    (72, x.a9.toNat), (80, x.a10.toNat), (88, x.a11.toNat)]
  task : UsizeAt d x.a0 x.chunk
  out : BytesAt d (off x.out 8) [2]
  block : UsizeAt d x.a2 x.msg.length
  msg : KsAt d x.mp x.msg
  logD : UsizeAt d x.a6 x.p.logD
  ntts : UsizeAt d x.a7 x.p.numNtts
  deep : UsizeAt d x.a8 x.p.deepStart
  outer : UsizeAt d x.a9 (x.p.logD - x.lt)
  sink : UsizeAt d x.a10 x.s.data.toNat
  vtable : UsizeAt d (off x.a10 8) x.s.vtable.toNat
  logTask : UsizeAt d x.a11 x.lt
  slot : VtableSlotAt d x.s.vtable vtableCall x.s.entry
  table : NttAt d x.ntt x.ev x.tb x.p.logD
  tabs : ∀ t ∈ runLayersTables, BytesAt d (addrOf t.1) t.2

/-- **The job's shape**: a task holds the deep layers, and whole replicas of the message (`reps`: the pass holds every layer of the encode, so its blocks are not smaller than the message); the numbers fit in
64 bits. -/
structure Shape : Prop where
  sub : x.p.logD - x.p.deepStart ≤ x.lt
  le : x.lt ≤ x.p.logD
  dim : x.p.logD ≤ 63
  dimPos : 0 < x.p.logD
  deep : x.p.deepStart ≤ x.p.logD
  reps : x.lm ≤ x.lt
  len : x.msg.length = 2 ^ x.lm * x.p.numNtts
  pos : 0 < x.p.numNtts
  fits : x.p.numNtts * 2 ^ x.p.logD ≤ 2 ^ 60

end MsgArgs

/-! ## The frame -/

/-- The address at offset `o` of the closure's frame, whose return address is at offset 240. -/
def fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 240 + BitVec.ofNat 64 o

/-- The worker's `SCRATCH` cell. -/
abbrev cellOf (D : Disp) (c : Claim) : BitVec 64 := scratchCell (D.tbs c.worker) D.off

/-- **The frame's words**, by offset: after the prologue; from the borrow on; and in the loop over the tasks, with the lines at `p`. -/
def proW (x : MsgArgs) (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m0 .rdx), (160, x.a0), (168, x.a2), (88, x.mp), (40, BitVec.ofNat 64 x.msg.length), (152, x.ntt), (144, x.a6), (136, x.a7), (128, x.a8), (120, x.a9), (80, x.a10), (112, x.a11),
    (192, reg m0 .rbx), (200, reg m0 .r12), (208, reg m0 .r13), (216, reg m0 .r14), (224, reg m0 .r15), (232, reg m0 .rbp)]
def headW (x : MsgArgs) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) := (16, cell) :: (48, x.out) :: proW x m0
def bodyW (x : MsgArgs) (m0 : MachineData) (cell p : BitVec 64) : List (Nat × BitVec 64) := (24, p) :: (104, BitVec.ofNat 64 x.chunk) :: headW x m0 cell

/-- The frame holds the words `ws`, and the closure's return address. -/
structure Frame (ws : List (Nat × BitVec 64)) (m0 : MachineData) (d : DataMem) : Prop where
  words : ∀ w ∈ ws, WordAt d (fr m0 w.1) 8 w.2.toNat
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **The registers that hold over the whole claim**: RBP a task's words, R13 the output's record. -/
structure Regs (x : MsgArgs) (r : Reg64 → BitVec 64) : Prop where
  rbp : r .rbp = BitVec.ofNat 64 x.chunk
  r13 : r .r13 = x.out

/-! ## The scratch of a claim -/

/-- The lines that a task needs. -/
def MsgArgs.need (x : MsgArgs) : Nat := (x.chunk + 7) / 8

/-- **The lines `line` of the borrowed scratch are ready to use** (97), **or to resize** (67, and `do_reserve_and_handle`'s return, 370). The claim's first task waits in the frame. -/
structure Ready [Host] (k : Nat) (x : MsgArgs) (c : Claim) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame ((32, BitVec.ofNat 64 c.start) :: headW x m0 cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.chunk
  place : (st.pc = Host.addrOf (k + 97) ∧ x.chunk ≤ 8 * len ∧ reg st.data .rbx = BitVec.ofNat 64 (8 * len) ∧ reg st.data .r13 = x.out) ∨
    ((st.pc = Host.addrOf (k + 370) ∨ (st.pc = Host.addrOf (k + 67) ∧ reg st.data .rcx = cell ∧ reg st.data .r14 = BitVec.ofNat 64 len)) ∧
      8 * len < x.chunk ∧ x.need ≤ line.2 ∧ reg st.data .rbx = BitVec.ofNat 64 x.need ∧ reg st.data .r12 = BitVec.ofNat 64 (x.need - len) ∧ reg st.data .r15 = BitVec.ofNat 64 len)

/-- The RSP at the entries of the allocator's functions. -/
def gbase (m0 : MachineData) : BitVec 64 := fr m0 0 - 128#64

/-- **The closure's call of `do_reserve_and_handle`**, for the lines `line`, with the callee-saved registers `sv`. -/
def resOf [Host] (k : Nat) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (sv : Reg64 → BitVec 64) : ReservePcsSeg.Res where
  base := gbase m0
  cell := cell + 8#64
  ret := (Host.addrOf (k + 370)).toBitVec
  cap := BitVec.ofNat 64 line.2
  ptr := line.1
  sv := sv

/-- **The numbers of a growth**: the capacity is too small, the new capacity `nc` is enough; and the closure's registers that the growth keeps. -/
structure Nums (x : MsgArgs) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) : Prop where
  short : 8 * len < x.chunk
  few : line.2 < x.need
  le : len ≤ line.2
  enough : x.need ≤ nc.toNat
  small : 64 * nc.toNat + 64 ≤ 2 ^ 63
  rbx : sv .rbx = BitVec.ofNat 64 x.need
  r12 : sv .r12 = BitVec.ofNat 64 (x.need - len)
  r15 : sv .r15 = BitVec.ofNat 64 len
  rbp : sv .rbp = BitVec.ofNat 64 x.chunk

/-- **At the return of `posix_memalign`** in `finish_grow` (placed at `kf`), for the old capacity 0 (98) or not (66). `do_reserve_and_handle` is placed at `ka`. -/
structure Asked [Host] (k ka kf : Nat) (x : MsgArgs) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gbase m0 + 8#64
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  nums : Nums x line len sv nc
  place : (line.2 = 0 ∧ st.pc = Host.addrOf (kf + 98) ∧ ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 (sv .r12) st.data) ∨
    (line.2 ≠ 0 ∧ st.pc = Host.addrOf (kf + 66) ∧ ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 64#64 st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))

/-- **At the return of `free`** of the old lines `line`; the new block is at `q`. -/
structure Freed [Host] (k ka kf : Nat) (x : MsgArgs) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kf + 80)
  rsp : rspOf st.data = gbase m0 + 8#64
  bare : Bare st.data.dmem cell len
  nums : Nums x line len sv nc
  mid : ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 q st.data
  align : q.toNat % 64 = 0

/-- The frame in the growth. -/
abbrev Grows (x : MsgArgs) (c : Claim) (m0 : MachineData) (cell : BitVec 64) (d : DataMem) : Prop := Frame ((32, BitVec.ofNat 64 c.start) :: headW x m0 cell) m0 d

/-! ## Where a claim is -/

/-- The claim's entry: the arguments, and its stack by the calling rule. -/
structure MsgPre (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) : Prop where
  rdi : reg m0 .rdi = x.env
  lo : (reg m0 .rsi).toNat = c.start
  hi : (reg m0 .rdx).toNat = c.stop
  stack : StackOk m0 D.S
  align : (rspOf m0).toNat % 16 = 8
  stk : rspOf m0 = D.stk c.worker

/-- The worker's scratch is at rest, with the blocks `tk` in the worker's hands. -/
def Rested (D : Disp) (c : Claim) (tk : List (BitVec 64 × Nat)) (d : DataMem) : Prop := ∃ line, ScratchAt d (cellOf D c) line ∧ tk = lineTok line

/-- **In the loop**: the frame, the byte that says that no streaming store is open, and the borrowed lines, long enough for a task. -/
structure Loop (x : MsgArgs) (m0 : MachineData) (cell : BitVec 64) (tk : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  frame : Frame (bodyW x m0 cell line.1) m0 d
  flag : d.get? (fr m0 15) = some 2
  scr : ∃ len, ScratchF d cell line (2 ^ 64 - 1) len ∧ x.chunk ≤ 8 * len
  tok : tk = lineTok line

/-- Boundary 0: the entry, or the sink's return for block `i - 1`. -/
def At0 [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (i = c.start ∧ st.pc = D.job.entry ∧ (∀ r, reg st.data r = reg m0 r) ∧ Frame [] m0 st.data.dmem ∧ Rested D c tk st.data.dmem) ∨
    (c.start < i ∧ st.pc = Host.addrOf (k + 227) ∧ rspOf st.data = fr m0 8 ∧ reg st.data .rbx = BitVec.ofNat 64 (i - 1) ∧ Regs x (reg st.data) ∧ ∃ line, Loop x m0 (cellOf D c) tk line st.data.dmem)

/-- Boundary 1: `__tls_get_addr`'s return. -/
def At1 [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧ reg st.data .rbx = BitVec.ofNat 64 c.start ∧ Regs x (reg st.data) ∧ st.pc = Host.addrOf (k + 36) ∧ reg st.data .rax = D.tbs c.worker ∧
    Frame (proW x m0) m0 st.data.dmem

/-- Boundary 2: `register`'s return, or the borrow. -/
def At2 [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧ (st.pc = Host.addrOf (k + 355) ∨ st.pc = Host.addrOf (k + 42)) ∧ reg st.data .rbx = BitVec.ofNat 64 c.start ∧ reg st.data .r14 = cellOf D c ∧
    Regs x (reg st.data) ∧ Frame (proW x m0) m0 st.data.dmem

/-- Boundary 3: the lines are ready; or `posix_memalign` returned, with the block `(q, 64 * nc)` or with none. -/
def At3 [Host] (k ka kf : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ line len, (tk = lineTok line ∧ Ready k x c m0 (cellOf D c) line len st) ∨
    ∃ sv nc, Asked k ka kf x m0 (cellOf D c) line len sv nc st ∧ Grows x c m0 (cellOf D c) st.data.dmem ∧
      ((tk = lineTok line ∧ (reg st.data .rax).setWidth 32 ≠ 0#32 ∧ Host.refuses) ∨
        ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧ ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q ∧ q.toNat % 64 = 0)

/-- Boundary 4: the lines are ready; or `free` took the old lines, and the worker holds the new block only. -/
def At4 [Host] (k ka kf : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (∃ line len, tk = lineTok line ∧ Ready k x c m0 (cellOf D c) line len st) ∨
    ∃ line len sv nc q, tk = [(q, 64 * nc.toNat)] ∧ Freed k ka kf x m0 (cellOf D c) line len sv nc q st ∧ Grows x c m0 (cellOf D c) st.data.dmem

/-- **The claim at its own segment `e` before block `i`**, with the blocks `tk` in its worker's hands. -/
def MsgBd [Host] (k ka kf : Nat) (D : Disp) (x : MsgArgs) (i : Nat) (c : Claim) (m0 : MachineData) (e : Nat) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  MsgPre D x c m0 ∧ c.start ≤ i ∧ st.data.df = false ∧
    match e with
    | 0 => At0 k D x c m0 i tk st
    | 1 => i = c.start ∧ At1 k D x c m0 tk st
    | 2 => i = c.start ∧ At2 k D x c m0 tk st
    | 3 => i = c.start ∧ At3 k ka kf D x c m0 tk st
    | 4 => i = c.start ∧ At4 k ka kf D x c m0 tk st
    | _ => False

/-- **What the claim needs while the call for block `i`, entered at `m1`, runs**: its frame, and the borrowed scratch, whose lines hold the rows. -/
structure MsgFrm [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (i : Nat) (m1 : MachineData) (tk : List (BitVec 64 × Nat)) (M : DataMem) : Prop where
  pre : MsgPre D x c m0
  lo : c.start ≤ i
  hi : i < c.stop
  rbx : reg m1 .rbx = BitVec.ofNat 64 i
  regs : Regs x (reg m1)
  rsp : rspOf m1 = fr m0 0
  back : retOf m1 = Host.addrOf (k + 227)
  loop : ∃ line, Loop x m0 (cellOf D c) tk line M ∧ reg m1 .rdx = line.1

/-- The claim has returned, its worker's scratch at rest. -/
def MsgFin (D : Disp) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m0 r) ∧ st.data.df = false ∧ Rested D c tk st.data.dmem

/-- **What holds between any two moves of the dispatch.** -/
structure MsgGlob [Kraken.Labels] {Loc : Type} (D : Disp) (x : MsgArgs) (P : SinkParts Loc) (M : DataMem) (γ : Ghost) : Prop where
  words : ∀ q, x.R q → M.get? q = D.mem.get? q
  loc : ∀ q, D.Local q → (M.get? q).isSome
  pool : PoolSince D γ M
  same : SameOutside D.mem M (SinkFoot D P)

/-- The blocks in a worker's hands, and its cell. -/
def Mine (D : Disp) (c : Claim) (tk : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := InRange (cellOf D c) scratchCellBytes q ∨ InWords tk q

/-- **The closure's own code between the sink's calls.** -/
def msgTramp {Loc : Type} [Host] (D : Disp) (x : MsgArgs) (k ka kf : Nat) (P : SinkParts Loc) : SinkTramp Loc where
  np c i := if i = c.start then 5 else 1
  ne _ := 1
  Own c m0 i e γ st _ := MsgBd k ka kf D x i c m0 e (γ.tok c.worker) st
  Frm c m0 i m1 γ M _ := MsgFrm k D x c m0 i m1 (γ.tok c.worker) M
  Fin c m0 γ st _ := MsgFin D c m0 (γ.tok c.worker) st
  RdO c m0 _ _ l := jRd D True (fun _ => x.R) (fun _ _ => False) c m0 ⟨D.σ, fun _ => l, fun _ => False⟩
  WrO c m0 _ _ l := jWr D True (fun _ _ => False) c m0 ⟨D.σ, fun _ => l, fun _ => False⟩
  PrO c _ _ _ γ := Mine D c (γ.tok c.worker)
  PrF c _ _ γ := Mine D c (γ.tok c.worker)
  PrE c γ := Mine D c (γ.tok c.worker)
  Ent _ m0 _ l := { m0 with regs := (m0.regs.set64 .rsp (fr m0 0)).set64 .rdx (l.headD (0, 0)).1 }
  Glob M γ _ := MsgGlob D x P M γ
  Keep _ _ _ := False
  Left _ _ _ _ := True

/-! ## The site -/

/-- **What the dispatch of the job gives**: the pool's facts at the entry, the places of the closure and of its callees, the job's arguments, its regions, the rows that the sink's calls are handed, and the contract
of `run_layers`.

- `null`: the only stop that the claim's own code asks for is a refused `posix_memalign` of `finish_grow`.
- `first`, `logRows`, `blk`: the sink's blocks are the tasks, and their rows are the deep layers of the message's replicas.
- `rs`: a byte that the claims read is shared data memory, off the runtime's, the scratches' cells and the sink's bytes.
- `cellFresh`: the sink allocates in no scratch cell.
- `dataNe`: the sink's data word is not null. The code takes the null word as no sink.
- `msgNe`: the message is not at the null address. `run_layers` takes a null source as no source. -/
structure MsgAt [Host] {Loc : Type} (D : Disp) (x : MsgArgs) (k ka kf kr N0 : Nat) (P : SinkParts Loc) (Bad : BitVec 64 → Prop) : Prop where
  entryOk : LocalJob.EntryOk D
  bar : BarFix D
  null : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st
  code : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code k
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  layers : RunLayersWide N0
  entry : D.job.entry = Host.addrOf (k + 0)
  data : D.job.data = x.env
  tasks : D.job.tasks = x.tasks
  sink : P.sink = x.s
  dataNe : x.s.data ≠ 0
  msgNe : x.mp ≠ 0
  small : x.need < 2 ^ 55
  roomSink : P.S + 240 ≤ D.S
  roomRt : D.rt.budget + 368 ≤ D.S
  roomLay : D.rt.budget + N0 + 288 ≤ D.S
  shape : x.Shape
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  words : x.Words D.mem
  rs : ∀ q, x.R q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧ (∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ ¬ P.J q
  heap : ∀ b ∈ P.H D.mem, ∀ q, InRange b.1 b.2 q → ¬ x.R q
  fresh : ∀ q, x.R q → ¬ P.j.Fresh q
  cellFresh : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → ¬ P.j.Fresh q
  cells : CellsGot D.T D.tbs D.off
  tls : TlsIndexAt D.mem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff D.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  first : P.first = 0
  logRows : P.k = x.lt
  blk : ∀ i < D.job.tasks, P.blk (P.first + i * 2 ^ P.k) = deepRows x.p x.lt i (replicas x.msg x.p.numNtts x.lm)
  room : ∀ w < D.T, D.S ≤ (D.stk w).toNat ∧ (D.stk w).toNat + 8 ≤ 2 ^ 64
  bad : ∀ q, D.Stacks q → ¬ Bad q
  got : ∀ q, P.J q → GotApart q 1

/-- **The contract of the job**: with the site's facts (`MsgAt`), the places of the sink's bytes and the sink's contract, the closure's own code is a caller of the sink (`TrampOk`). The dispatch then has the sink's
end (`sink_dispatch`), each task's rows handed over once. Its claims stop where the sink stops, or at a refused allocation of the scratch. -/
def MsgJob [Host] : Prop :=
  ∀ (Loc : Type) (D : Disp) (x : MsgArgs) (k ka kf kr N0 : Nat) (P : SinkParts Loc) (Bad : BitVec 64 → Prop) (Q : DataMem × (Claim → Loc) → Prop)
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Same : DataMem → DataMem → Prop),
    JobPlace D P → MsgAt D x k ka kf kr N0 P Bad → ProverX64V3Clmul.Ntt.HandOver.HoSinkRep D P → (∀ c i, 0 < (P.segs c i).length) → (∀ d, AlignedWords (P.L d)) →
      TrampOk D P (msgTramp D x k ka kf P) Q Bad steps l0 Same (SinkEnd D P steps l0 Same)

end

public section

/-- **The rows that the sink is handed are the model's**: each block that `with_message` gives to its sink, for any way to cut the tasks into claims, is the block of `MsgAt.blk`. -/
theorem msg_rows_model (p : Plan) (lt lm : Nat) (msg : List K) (hsub : p.logSub ≤ lt) (hle : lt ≤ p.logD) (hds : p.deepStart ≤ p.logD) (cs : List (Nat × Nat))
    (hcs : IsChunking (2 ^ (p.logD - lt)) cs) (b s : Buf) (hn : 0 < p.numNtts) :
    ∃ outs : Sunk, (deepWithMessage (AdditiveNtt.standard p.logD) p lt (fun q l ↦ msg.getD (q * p.numNtts + l) 0) lm false true cs (b, s, [])).2.2 = outs ∧
      outs.map (·.1) = (List.range (2 ^ (p.logD - lt))).map (· * 2 ^ lt) ∧
      ∀ e ∈ outs, ∃ i < 2 ^ (p.logD - lt), e.1 = i * 2 ^ lt ∧
        (List.range (2 ^ lt * p.numNtts)).map (fun y ↦ e.2 (y / p.numNtts) (y % p.numNtts)) = deepRows p lt i (replicas msg p.numNtts lm) := by
  obtain ⟨-, outs, h1, h2, h3⟩ := deepWithMessage_eq p lt (fun q l ↦ msg.getD (q * p.numNtts + l) 0) lm false true hsub hle hds cs hcs (b, s, [])
  refine ⟨outs, by simpa using h1, by simpa using h2, fun e he ↦ ?_⟩
  have hm : e.1 ∈ (List.range (2 ^ (p.logD - lt))).map (· * 2 ^ lt) := by
    have := List.mem_map_of_mem (f := (·.1)) he
    rw [h2] at this
    simpa using this
  obtain ⟨i, hi, e1⟩ := List.mem_map.1 hm
  refine ⟨i, List.mem_range.1 hi, e1.symm, List.map_congr_left fun y hy ↦ ?_⟩
  have hy := List.mem_range.1 hy
  rw [h3 e he _ ((Nat.div_lt_iff_lt_mul hn).2 hy), ← e1]
  rfl

end

#guard_axioms msg_rows_model

end ProverX64V3Clmul.Ntt.DeepMsg
