module

public import ProverAsm.Layout.FillJob.Tramp.Cuts
public import ProverAsm.Layout.FillJob.Tramp.Window
public import ProverAsm.Witness.X64.Tramp.Stream
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Runtime.X64.CallRule

/-!
# The fills' trampolines: a claim and what each cut carries

A claim of one of the four trampolines (`Ctx`): the machine at its entry `m0`, the claim's tasks, the job (`kind`,
`y`,
`a`, `TABLES`' buffers `tb`), and the stacks: the claim's `S`, the block piece's `Sb` (its `FillBlockIn`'s),
`memcpy`'s
`Sm`. `Ok` is what the trampoline's precondition and the job's invariant give at the entry. A step of the claim
(`Ctx.tr`) reads what the claims read, the claim's rows and its stack, and writes only the last two.

The cut proof's parameters (`ProverAsm.Contract.Layout.FillTramp.Cuts`): no heap part; the outer memory `Out` is the
claim's stack below the frame's region (the callees' stacks) and the windows of the height; the facts at each cut are
the ghosts' meanings and:

- `MemOk`: memory as at the entry but on the claim's stack and in the windows, the direction flag clear;
- `WinOk t col n`: the windows' bytes the claim wrote (`Done t col n`: its tasks before `t`, of task `t` the columns
  before `col` and the first `n` bytes of column `col`) the model's (`want`), every other byte of the windows the
  entry's.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Statement.Commit (KsAt)

@[expose] public section

/-- **A claim of a fill's trampoline.** -/
structure Ctx where
  m0 : MachineData
  rt : Runtime
  /-- The claim's stack, the block piece's, `memcpy`'s. -/
  S : Nat
  Sb : Nat
  Sm : Nat
  cl : Claim
  kind : TableKind
  y : FillEnv
  a : FillArgs
  tb : List (BitVec 64 × Nat)
  /-- The stops the claim may end at. -/
  Stp : MachineState → Prop

namespace Ctx

variable (x : Ctx) (O : Offs)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame's region: from `fsz` below the entry's RSP. -/
def fr : BitVec 64 := x.rsp0 - BitVec.ofNat 64 O.fsz

/-- RSP after the prologue. -/
def rsp : BitVec 64 := x.fr O + 8#64

/-- The claim's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

variable [Kraken.Labels] in
/-- The job's bytes. -/
abbrev J : BitVec 64 → Prop := FillBytes x.kind x.y x.a x.tb

/-- Task `t`'s row count. -/
def L (t : Nat) : Nat := min runRows (x.a.height - runRows * t)

/-- **The outer memory**: the claim's stack below the frame's region and the windows of the height. -/
def Out (p : BitVec 64) : Prop := InRange x.lo (x.fr O - x.lo).toNat p ∨ InRegions (fillColRegions x.kind x.a) p

/-- What the claim may write: its rows and its stack. -/
def Wr (p : BitVec 64) : Prop := fillW x.kind x.a x.cl p ∨ scratchRet x.m0 x.S p

/-- What the claim may read: what the fill's claims read, its rows and its stack. -/
def Rd [Kraken.Labels] (p : BitVec 64) : Prop :=
  FillRd x.kind x.y x.a x.tb p ∨ fillW x.kind x.a x.cl p ∨ scratchRet x.m0 x.S p

/-- **A step of the claim.** -/
def tr [Host] : MachineState → (MachineState → Prop) → Prop := RunStepIn Host.exe x.rt.loose x.Rd x.Wr

/-- **The windows' bytes written** by the claim at task `t`'s column `col`, `n` of its bytes copied: byte `o` of
window `i` when its task `o / 256` is the claim's and before `t`, or `t` and its column before `col`, or `col` and
its byte among the first `n` of the task's. -/
def Done (t col n : Nat) (i o : Nat) : Prop :=
  x.cl.start ≤ o / 256 ∧ (o / 256 < t ∨ (o / 256 = t ∧ (i < col ∨ (i = col ∧ o % 256 < n))))

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives.** -/
structure Ok (O : Offs) (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.y.data
  rsi : (reg x.m0 .rsi).toNat = x.cl.start
  rdx : (reg x.m0 .rdx).toNat = x.cl.stop
  claim : x.cl.start < x.cl.stop
  stopLe : x.cl.stop ≤ (x.a.height + runRows - 1) / runRows
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : O.fsz + x.Sb + x.Sm + 16 ≤ x.S
  fsz56 : 56 ≤ O.fsz
  fsz16 : O.fsz % 16 = 0
  stackJ : ∀ p, scratchRet x.m0 x.S p → ¬ x.J p
  inv : FillInv x.kind x.y x.a x.tb x.m0.dmem
  got : GotSeen x.m0 x.S
  df : x.m0.df = false
  nCols : O.nCols = x.kind.nCommittedColumns
  colsPos : 0 < O.nCols
  stops : FillStop x.a.trace x.a.prog x.Stp

/-- A byte of the claim's stack or of the windows of the height. -/
abbrev StkWin (x : Ctx) (p : BitVec 64) : Prop :=
  scratchRet x.m0 x.S p ∨ InRegions (fillColRegions x.kind x.a) p

/-- **The memory at a cut**: as at the entry but on the claim's stack and in the windows, the direction flag clear. -/
structure MemOk (x : Ctx) (d : MachineData) : Prop where
  out : SameOutside x.m0.dmem d.dmem (StkWin x)
  df : d.df = false

/-- **The windows at a cut**: the bytes the claim wrote (`Done t col n`) the model's, the others the entry's. -/
abbrev WinOk (x : Ctx) (t col n : Nat) (d : DataMem) : Prop :=
  WinMem x.kind x.a (x.Done t col n) x.m0.dmem d

/-! ## The ghosts -/

/-- The environment's ghosts, from a task's head on: the words' addresses and the claim's stop. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 5 = x.y.data ∧ g 20 = x.y.hp ∧ g 21 = x.y.pad ∧ g 22 = x.y.np ∧ g 23 = x.y.clo ∧ g 24 = x.y.wo ∧
    g 26 = BitVec.ofNat 64 x.cl.stop

/-- The ghosts of the cuts' regions: the frame's base, `memcpy`'s GOT slot, the environment's words. -/
def RegG (O : Offs) (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 17 = x.fr O ∧ g 18 = gotAddr "memcpy" ∧ BaseG x g

/-- The task (ghost `25`) and its frame words. -/
def TaskG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  x.cl.start ≤ (g 25).toNat ∧ (g 25).toNat < x.cl.stop ∧
    g 27 = BitVec.ofNat 64 (32 * (g 25).toNat) ∧ g 28 = 0#64 - BitVec.ofNat 64 (32 * (g 25).toNat) ∧
    g 29 = BitVec.ofNat 64 (256 * (g 25).toNat + 63) ∧ g 30 = 0#64 - BitVec.ofNat 64 (256 * (g 25).toNat) ∧
    g 31 = BitVec.ofNat 64 (256 * (g 25).toNat)

/-- The task's height and row count (ghosts `32`, `33`). -/
def BlockG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 32 = BitVec.ofNat 64 x.a.height ∧ g 33 = BitVec.ofNat 64 (x.L (g 25).toNat)

/-- A column (ghost `35`): its entry of the windows' array, its source in the buffer plus `32`, `8 L`. -/
def ColG (O : Offs) (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  (g 35).toNat < O.nCols ∧ g 36 = x.y.wo + BitVec.ofNat 64 (16 * (g 35).toNat) ∧
    g 37 = x.rsp O + BitVec.ofNat 64 (O.buf + 32 + 256 * (g 35).toNat) ∧
    g 38 = BitVec.ofNat 64 (8 * x.L (g 25).toNat) ∧ g 39 = BitVec.ofNat 64 (8 * x.L (g 25).toNat)

/-- The distance from `a` to the next 64-byte boundary. -/
def hOf (a : Nat) : Nat := (64 - a % 64) % 64

/-- A column's copy: the window, the destination, the head's length (the distance to the next 64-byte boundary, at
most `8 L`), the rest's, the source in the buffer. -/
def CopyG (O : Offs) (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  (winAt x.a (g 35).toNat).2 ≠ 0 ∧ g 40 = (winAt x.a (g 35).toNat).1 ∧
    g 41 = (winAt x.a (g 35).toNat).1 + BitVec.ofNat 64 (256 * (g 25).toNat) ∧
    (g 42).toNat = min (8 * x.L (g 25).toNat) (hOf (g 41).toNat) ∧
    (g 43).toNat = 8 * x.L (g 25).toNat - (g 42).toNat ∧
    g 44 = x.rsp O + BitVec.ofNat 64 (O.buf + 256 * (g 35).toNat)

/-! ## The facts at the cuts -/

/-- The task at a cut. -/
abbrev tk (g : Nat → BitVec 64) : Nat := (g 25).toNat
abbrev col (g : Nat → BitVec 64) : Nat := (g 35).toNat

/-- At a task's head. -/
def P47 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RegG O x g ∧ TaskG x g ∧ MemOk x d ∧ WinOk x (tk g) 0 0 d.dmem

/-- After the padding's copy: the padding block in the buffer. -/
def P63 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P47 O x g d ∧ BlockG x g ∧ BufAt d.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (padBuf x.kind)

/-- At the block's piece: the trace rows' count. -/
def P67 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P63 O x g d ∧ g 34 = BitVec.ofNat 64 (fillRows x.kind x.a.trace)

/-- After the piece: the block in the buffer. -/
def P730 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P47 O x g d ∧ BlockG x g ∧ BufAt d.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a (tk g))

/-- In the column loop, `n` bytes of the column copied. -/
def PC (O : Offs) (x : Ctx) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RegG O x g ∧ TaskG x g ∧ ColG O x g ∧ MemOk x d ∧ WinOk x (tk g) (col g) n d.dmem ∧
    BufAt d.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a (tk g))

/-- At a column's head. -/
def P761 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := PC O x 0 g d

/-- After the head's copy. -/
def P786 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC O x (g 42).toNat g d ∧ CopyG O x g

/-- At the tail: the head and the aligned middle copied. -/
def P745 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC O x ((g 42).toNat + (g 43).toNat / 64 * 64) g d ∧ CopyG O x g

/-- After the tail's copy: the column done. -/
def P755 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RegG O x g ∧ TaskG x g ∧ ColG O x g ∧ MemOk x d ∧ WinOk x (tk g) (col g + 1) 0 d.dmem ∧
    BufAt d.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a (tk g))

/-- At the epilogue: the claim's rows done. -/
def P814 (O : Offs) (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RegG O x g ∧ MemOk x d ∧ WinOk x x.cl.stop 0 0 d.dmem

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

end

/-- **An instruction that accesses only what a step of the claim may is a step of the claim.** -/
theorem Ctx.lift [Host] (x : Ctx) (s : MachineState) (P : MachineState → Prop)
    (h : step1Acc x.Rd x.Wr Host.exe s P) : x.tr s P := .inl (step1Acc_iff.mp h)

end

end ProverAsm.Contract.Layout.FillTramp
