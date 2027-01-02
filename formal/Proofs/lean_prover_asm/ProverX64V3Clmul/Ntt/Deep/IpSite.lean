module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.Ntt.HandOver.Pool
public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
public import ProverX64V3Clmul.Ntt.Deep.IpWalks
public import ProverAsm.Model.Ntt.Drivers.Deep
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the site, and where a claim is

With a sink the closure runs deferred: it finishes each task's rows in its worker's scratch, and it hands them to the
sink from there. So a claim writes no shared byte: only its stack, its worker's `SCRATCH` cell, and the blocks in its
worker's hands. The claim has five segments of its own before each call of the sink, and one after the last:

| segment | from | to |
| --- | --- | --- |
| 0 | the entry, or the sink's return (192) | `__tls_get_addr`'s return (16), or the head (29) |
| 1 | the head | the borrow (99), or `register`'s return (229) |
| 2 | the borrow | the lines ready, or `posix_memalign`'s return |
| 3 | there | the lines ready, or `free`'s return |
| 4 | there | the sink's entry |

- `IpArgs`: the job's numbers and addresses. `IpArgs.rs`, `IpArgs.R`: the bytes that every claim reads and none writes.
- `IpAt`: what the dispatch gives, on the memory at its entry. `IpGlob`: what stays between any two moves.
- `IpBd`: the claim at its own segment. `IpFrm`: what it needs while a call of the sink runs.
-/

namespace ProverX64V3Clmul.Ntt.Deep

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

/-- **The job's numbers and addresses**: the plan, the log of a task's rows, the window; the addresses of the
environment, its two words, the word with the captures' address, the captures, the view, the window's words, the table
and its buffers; the captures' addresses (`DeepCapsAt`); and the sink. -/
structure IpArgs where
  p : Plan
  lt : Nat
  firstRow : Nat
  held : Nat
  env : BitVec 64
  e : BitVec 64
  clp : BitVec 64
  cl : BitVec 64
  view : BitVec 64
  w : BitVec 64
  ntt : BitVec 64
  ev : BitVec 64
  tb : BitVec 64
  a0 : BitVec 64
  a1 : BitVec 64
  a2 : BitVec 64
  a4 : BitVec 64
  a5 : BitVec 64
  a6 : BitVec 64
  a7 : BitVec 64
  a8 : BitVec 64
  a9 : BitVec 64
  s : Sink

namespace IpArgs

variable (x : IpArgs)

/-- The words of a task, the window's words, the number of tasks, the window's first task. -/
def chunk : Nat := x.p.numNtts * 2 ^ x.lt
def len : Nat := x.held * x.p.numNtts
def tasks : Nat := x.held / 2 ^ x.lt
def ft : Nat := x.firstRow / 2 ^ x.lt

/-- Task `i`'s rows in the window. -/
def rowAddr (i : Nat) : BitVec 64 := x.w + BitVec.ofNat 64 (8 * (i * x.chunk))

/-- The regions of the job's words and of its tables. -/
def rs [Host] : List (BitVec 64 × Nat) :=
  [(x.env, 8), (x.e, 16), (x.clp, 8), (x.view, 24), (x.cl, 80), (x.a0, 8), (x.a1, 81), (x.a2, 8), (x.a4, 8), (x.a5, 8),
    (x.a6, 8), (x.a7, 8), (x.a8, 16), (x.a9, 8), (x.s.vtable + BitVec.ofNat 64 vtableCall, 8),
    (addrOf scratchTlsIndexLabel, 16), winRegion x.w x.p.numNtts x.held] ++
    (nttRegions x.ntt x.ev x.tb x.p.logD ++ tableRegions transformTables)

/-- **The bytes that every claim reads and none writes**, with the GOT slots that the closure calls through. -/
def R [Host] (q : BitVec 64) : Prop :=
  InRegions x.rs q ∨ ∃ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, InRange (gotAddr l) 8 q

/-- **The job's words in memory**, for a deferred task: the environment, the captures and what they point to, the sink's
`call` slot, the window mapped, the table, and the read-only tables. -/
structure Words [Kraken.Labels] (d : DataMem) : Prop where
  env : ChunksEnvAt d x.env x.e x.clp x.cl x.view x.w x.chunk x.len
  caps : WordsAt d x.cl [(0, x.a0.toNat), (8, x.a1.toNat), (16, x.a2.toNat), (24, x.ntt.toNat), (32, x.a4.toNat),
    (40, x.a5.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat), (72, x.a9.toNat)]
  first : UsizeAt d x.a0 x.ft
  defer : BytesAt d (off x.a1 80) [1]
  task : UsizeAt d x.a2 x.chunk
  logD : UsizeAt d x.a4 x.p.logD
  ntts : UsizeAt d x.a5 x.p.numNtts
  deep : UsizeAt d x.a6 x.p.deepStart
  outer : UsizeAt d x.a7 (x.p.logD - x.lt)
  sink : UsizeAt d x.a8 x.s.data.toNat
  vtable : UsizeAt d (off x.a8 8) x.s.vtable.toNat
  logTask : UsizeAt d x.a9 x.lt
  slot : VtableSlotAt d x.s.vtable vtableCall x.s.entry
  win : Mapped d x.w (8 * x.len)
  table : NttAt d x.ntt x.ev x.tb x.p.logD
  tabs : ∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2

/-- **The job's shape**: the task holds the deep layers, the window is a run of tasks in the domain, and the numbers fit
in 64 bits. -/
structure Shape : Prop where
  sub : x.p.logD - x.p.deepStart ≤ x.lt
  le : x.lt ≤ x.p.logD
  dim : x.p.logD ≤ 63
  dimPos : 0 < x.p.logD
  deep : x.p.deepStart ≤ x.p.logD
  first : 2 ^ x.lt ∣ x.firstRow
  held : 2 ^ x.lt ∣ x.held
  dom : x.firstRow + x.held ≤ 2 ^ x.p.logD
  pos : 0 < x.p.numNtts
  fits : x.chunk ≤ 2 ^ 61
  len : x.len ≤ 2 ^ 61

end IpArgs

/-! ## The frame -/

/-- The address at offset `o` of the closure's frame, whose return address is at offset 160. -/
def fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 o

/-- The worker's `SCRATCH` cell. -/
abbrev cellOf (D : Disp) (c : Claim) : BitVec 64 := scratchCell (D.tbs c.worker) D.off

/-- **The frame's words**, by offset: after the prologue; with the cell's address, from the head on; and a task's. -/
def proW (x : IpArgs) (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(96, x.e), (104, reg m0 .rdx), (112, reg m0 .rbx), (120, reg m0 .r12), (128, reg m0 .r13), (136, reg m0 .r14),
    (144, reg m0 .r15), (152, reg m0 .rbp)]
def headW (x : IpArgs) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  (8, cell) :: (32, cell + 8#64) :: proW x m0
def capW (x : IpArgs) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) :=
  (24, BitVec.ofNat 64 x.chunk) :: (56, x.a4) :: (88, x.a8) :: (40, x.a9) :: (80, x.a5) :: (72, x.a6) :: (64, x.ntt) ::
    headW x m0 cell
def bodyW (x : IpArgs) (m0 : MachineData) (cell : BitVec 64) : List (Nat × BitVec 64) := (48, x.a7) :: capW x m0 cell

/-- The frame holds the words `ws`, and the closure's return address. -/
structure Frame (ws : List (Nat × BitVec 64)) (m0 : MachineData) (d : DataMem) : Prop where
  words : ∀ w ∈ ws, WordAt d (fr m0 w.1) 8 w.2.toNat
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **The registers of task `i`**: its rows, their words, its number in the domain, and `i`. -/
structure Task (x : IpArgs) (i : Nat) (r : Reg64 → BitVec 64) : Prop where
  r13 : r .r13 = x.rowAddr i
  rbp : r .rbp = BitVec.ofNat 64 x.chunk
  r14 : r .r14 = BitVec.ofNat 64 (x.ft + i)
  r15 : r .r15 = BitVec.ofNat 64 i

/-! ## The scratch of a task -/

/-- The lines that a task needs. -/
def IpArgs.need (x : IpArgs) : Nat := (x.chunk + 7) / 8

/-- **The lines `line` of the borrowed scratch are ready to use** (157), **or to resize** (122, and
`do_reserve_and_handle`'s return, 240). -/
structure Ready [Host] (k : Nat) (x : IpArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame (bodyW x m0 cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  task : Task x i (reg st.data)
  place : (st.pc = Host.addrOf (k + 157) ∧ x.chunk ≤ 8 * len ∧ reg st.data .r12 = BitVec.ofNat 64 (8 * len) ∧
      reg st.data .rsi = BitVec.ofNat 64 x.chunk) ∨
    (((st.pc = Host.addrOf (k + 240) ∧ WordAt st.data.dmem (fr m0 16) 8 (x.need - len)) ∨
        (st.pc = Host.addrOf (k + 122) ∧ reg st.data .rcx = BitVec.ofNat 64 len ∧
          reg st.data .rdx = BitVec.ofNat 64 (x.need - len))) ∧
      8 * len < x.chunk ∧ x.need ≤ line.2 ∧ reg st.data .rbx = BitVec.ofNat 64 len ∧
      reg st.data .r12 = BitVec.ofNat 64 x.need)

/-- The RSP at the entries of the allocator's functions. -/
def gbase (m0 : MachineData) : BitVec 64 := fr m0 0 - 128#64

/-- **The closure's call of `do_reserve_and_handle`**, for the lines `line`, with the callee-saved registers `sv`. -/
def resOf [Host] (k : Nat) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (sv : Reg64 → BitVec 64) :
    ReservePcsSeg.Res where
  base := gbase m0
  cell := cell + 8#64
  ret := (Host.addrOf (k + 240)).toBitVec
  cap := BitVec.ofNat 64 line.2
  ptr := line.1
  sv := sv

/-- **The numbers of a growth**: the capacity is too small, the new capacity `nc` is enough; and the closure's registers
that the growth keeps. -/
structure Nums (x : IpArgs) (i : Nat) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) :
    Prop where
  short : 8 * len < x.chunk
  few : line.2 < x.need
  le : len ≤ line.2
  enough : x.need ≤ nc.toNat
  small : 64 * nc.toNat + 64 ≤ 2 ^ 63
  rbx : sv .rbx = BitVec.ofNat 64 len
  r12 : sv .r12 = BitVec.ofNat 64 x.need
  task : Task x i sv

/-- **At the return of `posix_memalign`** in `finish_grow` (placed at `kf`), for the old capacity 0 (98) or not (66).
`do_reserve_and_handle` is placed at `ka`. -/
structure Asked [Host] (k ka kf : Nat) (x : IpArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gbase m0 + 8#64
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  nums : Nums x i line len sv nc
  place : (line.2 = 0 ∧ st.pc = Host.addrOf (kf + 98) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 (sv .r12) st.data) ∨
    (line.2 ≠ 0 ∧ st.pc = Host.addrOf (kf + 66) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 64#64 st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))

/-- **At the return of `free`** of the old lines `line`; the new block is at `q`. -/
structure Freed [Host] (k ka kf : Nat) (x : IpArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kf + 80)
  rsp : rspOf st.data = gbase m0 + 8#64
  bare : Bare st.data.dmem cell len
  nums : Nums x i line len sv nc
  mid : ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 q st.data
  align : q.toNat % 64 = 0

/-- **In the growth**: the frame, with the lines to add at offset 16 while they are not there. -/
structure Grows (x : IpArgs) (m0 : MachineData) (cell : BitVec 64) (len : Nat) (d : DataMem) : Prop where
  frame : Frame (bodyW x m0 cell) m0 d
  add : WordAt d (fr m0 16) 8 (x.need - len)

/-! ## Where a claim is -/

/-- The claim's entry: the arguments, and its stack. -/
structure IpPre (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) : Prop where
  rdi : reg m0 .rdi = x.env
  lo : (reg m0 .rsi).toNat = c.start
  hi : (reg m0 .rdx).toNat = c.stop
  stack : StackOk m0 D.S
  align : (rspOf m0).toNat % 16 = 8
  stk : rspOf m0 = D.stk c.worker

/-- The worker's scratch is at rest, with the blocks `tk` in the worker's hands. -/
def Rested (D : Disp) (c : Claim) (tk : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ line, ScratchAt d (cellOf D c) line ∧ tk = lineTok line

/-- Boundary 0: the entry, or the sink's return for block `i - 1`. -/
def At0 [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (i = c.start ∧ st.pc = D.job.entry ∧ (∀ r, reg st.data r = reg m0 r) ∧ Frame [] m0 st.data.dmem ∧
      Rested D c tk st.data.dmem) ∨
    (c.start < i ∧ st.pc = Host.addrOf (k + 192) ∧ rspOf st.data = fr m0 8 ∧
      reg st.data .r15 = BitVec.ofNat 64 (i - 1) ∧ Frame (headW x m0 (cellOf D c)) m0 st.data.dmem ∧
      ∃ line len, ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len ∧ tk = lineTok line)

/-- Boundary 1: `__tls_get_addr`'s return, or the head. -/
def At1 [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧ reg st.data .r15 = BitVec.ofNat 64 i ∧
    ((st.pc = Host.addrOf (k + 16) ∧ reg st.data .rax = D.tbs c.worker ∧ Frame (proW x m0) m0 st.data.dmem) ∨
      (st.pc = Host.addrOf (k + 29) ∧ Frame (headW x m0 (cellOf D c)) m0 st.data.dmem))

/-- Boundary 2: `register`'s return, or the borrow. -/
def At2 [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Rested D c tk st.data.dmem ∧ rspOf st.data = fr m0 8 ∧
    (st.pc = Host.addrOf (k + 229) ∨ st.pc = Host.addrOf (k + 99)) ∧ reg st.data .rbx = cellOf D c ∧
    reg st.data .r12 = x.a7 ∧ Task x i (reg st.data) ∧ Frame (capW x m0 (cellOf D c)) m0 st.data.dmem

/-- Boundary 3: the lines are ready; or `posix_memalign` returned, with the block `(q, 64 * nc)` or with none. -/
def At3 [Host] (k ka kf : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ line len, (tk = lineTok line ∧ Ready k x m0 i (cellOf D c) line len st) ∨
    ∃ sv nc, Asked k ka kf x m0 i (cellOf D c) line len sv nc st ∧ Grows x m0 (cellOf D c) len st.data.dmem ∧
      ((tk = lineTok line ∧ (reg st.data .rax).setWidth 32 ≠ 0#32 ∧ Host.refuses) ∨
        ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
          ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q ∧ q.toNat % 64 = 0)

/-- Boundary 4: the lines are ready; or `free` took the old lines, and the worker holds the new block only. -/
def At4 [Host] (k ka kf : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (∃ line len, tk = lineTok line ∧ Ready k x m0 i (cellOf D c) line len st) ∨
    ∃ line len sv nc q, tk = [(q, 64 * nc.toNat)] ∧ Freed k ka kf x m0 i (cellOf D c) line len sv nc q st ∧
      Grows x m0 (cellOf D c) len st.data.dmem

/-- **The claim at its own segment `e` before block `i`**, with the blocks `tk` in its worker's hands. -/
def IpBd [Host] (k ka kf : Nat) (D : Disp) (x : IpArgs) (i : Nat) (c : Claim) (m0 : MachineData) (e : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  IpPre D x c m0 ∧ c.start ≤ i ∧ st.data.df = false ∧
    match e with
    | 0 => At0 k D x c m0 i tk st
    | 1 => i < c.stop ∧ At1 k D x c m0 i tk st
    | 2 => i < c.stop ∧ At2 k D x c m0 i tk st
    | 3 => i < c.stop ∧ At3 k ka kf D x c m0 i tk st
    | 4 => i < c.stop ∧ At4 k ka kf D x c m0 i tk st
    | _ => False

/-- **What the claim needs while the call for block `i`, entered at `m1`, runs**: its frame, and the borrowed scratch,
whose lines hold the rows. -/
structure IpFrm [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat) (m1 : MachineData)
    (tk : List (BitVec 64 × Nat)) (M : DataMem) : Prop where
  pre : IpPre D x c m0
  lo : c.start ≤ i
  hi : i < c.stop
  r15 : reg m1 .r15 = BitVec.ofNat 64 i
  rsp : rspOf m1 = fr m0 0
  back : retOf m1 = Host.addrOf (k + 192)
  frame : Frame (headW x m0 (cellOf D c)) m0 M
  scr : ∃ line len, ScratchF M (cellOf D c) line (2 ^ 64 - 1) len ∧ tk = lineTok line ∧ x.chunk ≤ 8 * len ∧
    reg m1 .rdx = line.1

/-- The claim has returned, its worker's scratch at rest. -/
def IpFin (D : Disp) (c : Claim) (m0 : MachineData) (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m0 r) ∧
    st.data.df = false ∧ Rested D c tk st.data.dmem

/-- **What holds between any two moves of the dispatch.** -/
structure IpGlob [Host] {Loc : Type} (D : Disp) (x : IpArgs) (P : SinkParts Loc) (M : DataMem) (γ : Ghost) :
    Prop where
  words : ∀ q, x.R q → M.get? q = D.mem.get? q
  loc : ∀ q, D.Local q → (M.get? q).isSome
  pool : PoolSince D γ M
  same : SameOutside D.mem M (SinkFoot D P)

/-- The blocks in a worker's hands, and its cell. -/
def Mine (D : Disp) (c : Claim) (tk : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  InRange (cellOf D c) scratchCellBytes q ∨ InWords tk q

/-- **The closure's own code between the sink's calls.** -/
def ipTramp {Loc : Type} [Host] (D : Disp) (x : IpArgs) (k ka kf : Nat) (P : SinkParts Loc) : SinkTramp Loc where
  np _ _ := 5
  ne _ := 1
  Own c m0 i e γ st _ := IpBd k ka kf D x i c m0 e (γ.tok c.worker) st
  Frm c m0 i m1 γ M _ := IpFrm k D x c m0 i m1 (γ.tok c.worker) M
  Fin c m0 γ st _ := IpFin D c m0 (γ.tok c.worker) st
  RdO c m0 _ _ l := jRd D True (fun _ => x.R) (fun _ _ => False) c m0 ⟨D.σ, fun _ => l, fun _ => False⟩
  WrO c m0 _ _ l := jWr D True (fun _ _ => False) c m0 ⟨D.σ, fun _ => l, fun _ => False⟩
  PrO c _ _ _ γ := Mine D c (γ.tok c.worker)
  PrF c _ _ γ := Mine D c (γ.tok c.worker)
  PrE c γ := Mine D c (γ.tok c.worker)
  Ent _ m0 _ l := { m0 with regs := (m0.regs.set64 .rsp (fr m0 0)).set64 .rdx (l.headD (0, 0)).1 }
  Glob M γ _ := IpGlob D x P M γ
  Keep _ _ _ := False
  Left _ _ _ _ := True

/-! ## The site -/

/-- **What the dispatch of the job gives**: the pool's facts at the entry, the places of the closure and of its callees,
the job's arguments, its regions, the rows that the sink's calls are handed, and the contract of `run_layers`.

- `first`, `logRows`, `blk`: the sink's blocks are the tasks, and their rows are the deep layers of the window.
- `rs`: a byte that the claims read is shared data memory, off the runtime's, the scratches' cells and the sink's bytes.
- `cellFresh`: the sink allocates in no scratch cell.
- `dataNe`: the sink's data word is not null. The code takes the null word as no sink.
- `winNe`: the window is not at the null address. `run_layers` takes a null source as no source. -/
structure IpAt [Host] {Loc : Type} (D : Disp) (x : IpArgs) (k ka kf kr N0 : Nat) (P : SinkParts Loc)
    (Bad : BitVec 64 → Prop) : Prop where
  entryOk : LocalJob.EntryOk D
  bar : BarFix D
  small : x.need < 2 ^ 55
  null : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st
  code : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  layers : RunLayersWide N0
  entry : D.job.entry = Host.addrOf (k + 0)
  data : D.job.data = x.env
  tasks : D.job.tasks = x.tasks
  sink : P.sink = x.s
  dataNe : x.s.data ≠ 0
  winNe : x.w ≠ 0
  roomSink : P.S + 160 ≤ D.S
  roomRt : D.rt.budget + 288 ≤ D.S
  roomLay : D.rt.budget + N0 + 208 ≤ D.S
  shape : x.Shape
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ transformTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  words : x.Words D.mem
  rs : ∀ q, x.R q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
    (∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ ¬ P.J q
  heap : ∀ b ∈ P.H D.mem, ∀ q, InRange b.1 b.2 q → ¬ x.R q
  fresh : ∀ q, x.R q → ¬ P.j.Fresh q
  cellFresh : ∀ w < D.T, ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → ¬ P.j.Fresh q
  cells : CellsGot D.T D.tbs D.off
  tls : TlsIndexAt D.mem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff D.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  first : P.first = x.firstRow
  logRows : P.k = x.lt
  blk : ∀ i < D.job.tasks, P.blk (P.first + i * 2 ^ P.k) =
    deepRows x.p x.lt (x.ft + i) (winBuf D.mem x.w x.p.numNtts x.firstRow)
  room : ∀ w < D.T, D.S ≤ (D.stk w).toNat ∧ (D.stk w).toNat + 8 ≤ 2 ^ 64
  bad : ∀ q, D.Stacks q → ¬ Bad q
  got : ∀ q, P.J q → GotApart q 1
  /-- The job's regions hold no byte of the runtime's GOT slots: `run_layers` reads `memcpy`'s slot and a task's
  rows. -/
  rsGot : ∀ q, InRegions x.rs q → GotApart q 1

end

public section

/-- The site's facts do not name the cause of a refused request, and no stop but its own. -/
theorem IpAt.because [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop} (h : IpAt D x k ka kf kr N0 P Bad) (short : Prop)
    (stop : MachineState → Prop) (hs : ∀ st, @ClaimStop (Host.because short) (@ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls (Host.because short) kf) st → stop st) : @IpAt (Host.because short) Loc { D with stop } x k ka kf kr N0 P Bad := by
  have a := h.entryOk.toStop stop
  have b := h.bar.toStop stop
  because_of h at short

end

end ProverX64V3Clmul.Ntt.Deep
