module

public import ProverAsm.Layout.FillJob.Block.Shape
public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Block.Tables
public import ProverAsm.Runtime.X64.CallRule

/-!
# The fills' block closures: the block and the facts every cut carries

The block (`Blk`): the runtime's contracts and the job at the start `m0` of `FillBlockPre`, task `t`, of a trampoline
of shape
`sh`. Its rows `32 t + j`, `j < cnt` (`cnt`, the trace rows the block holds); `bufAt j`, the buffer once rows
`0 … j - 1` are written (`fillBlockFn`'s fold so far), `bufAt cnt` the block's (`blockOut`).

Every cut but the start carries `Com`: the direction flag clear, memory the start's but on the block's stack
(`BlockMem`), the frame's live slots (`keep`) the start's. A row's cuts carry `RowF j`: `j` (ghost 26) below `cnt`,
`32 t` (27), `cnt` (36), the buffer
`bufAt j`; every cut `Gh`, the regions' bases (18 … 22). A step of the block (`Blk.tr`) reads what
a claim reads and the block's stack (`Blk.Rd`), and writes the block's stack (`Blk.Wr`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind runRows FillCtx)

@[expose] public section

/-- The block: the runtime's contracts, the stack's size, the job (its environment, arguments and `TABLES`' buffers),
task `t`, the start `m0`, the stops `Stp` its run may end at. -/
structure Blk where
  rt : Runtime
  S : Nat
  y : FillEnv
  a : FillArgs
  tb : List (BitVec 64 × Nat)
  t : Nat
  m0 : MachineData
  Stp : MachineState → Prop

namespace Blk

variable (sh : Shape) (B : Blk)

/-- The block's first row, `32 t`. -/
abbrev start : Nat := B.t * runRows

/-- The trace rows the block holds. -/
def cnt : Nat := min (min runRows (B.a.height - B.start)) (fillRows sh.kind B.a.trace - B.start)

/-- The buffer once the block's rows `0 … j - 1` are written. -/
def bufAt (j : Nat) : ProverAsm.Model.Witness.Tables.Buf sh.kind.nCommittedColumns :=
  fillBlockFn sh.kind (B.a.ctx sh.kind) B.start j (padBuf sh.kind)

/-- The block's precondition. -/
abbrev Pre [Kraken.Labels] : Prop :=
  FillBlockPre B.S sh.frameSize sh.bufOff sh.kind sh.FrameAt B.y B.a B.tb B.t B.m0

/-- The block's outer memory. -/
abbrev Out [Kraken.Labels] : BitVec 64 → Prop := OutB B.S sh.frameSize sh.kind B.y B.a B.tb B.m0

/-- What a step of the block reads: what a claim reads, and the block's stack. -/
def Rd [Kraken.Labels] (p : BitVec 64) : Prop :=
  FillRd sh.kind B.y B.a B.tb p ∨ BlockStk B.S sh.frameSize B.m0 p

/-- What a step of the block writes: the block's stack. -/
def Wr (p : BitVec 64) : Prop := BlockStk B.S sh.frameSize B.m0 p

/-- A step of the block: an instruction or a call of the runtime's, within `Rd` and `Wr`. -/
abbrev tr [Host] : MachineState → (MachineState → Prop) → Prop := RunStepIn Host.exe B.rt.loose (B.Rd sh) (B.Wr sh)

/-- **An instruction within `Rd` and `Wr` is a step of the block.** -/
theorem lift [Host] (s : MachineState) (P : MachineState → Prop) (h : step1Acc (B.Rd sh) (B.Wr sh) Host.exe s P) :
    B.tr sh s P := .inl (step1Acc_iff.mp h)

/-- What the block's stops hold. -/
abbrev Stops [Kraken.Labels] : Prop := FillStop B.a.trace B.a.prog B.Stp

/-- The buffer's address. -/
abbrev bufA : BitVec 64 := rspOf B.m0 + BitVec.ofNat 64 sh.bufOff

end Blk

section
variable [Kraken.Labels] (sh : Shape) (B : Blk)

/-- **Every cut's facts but the start's**: the direction flag clear, memory the start's but on the block's
stack, the live slots the start's. -/
def Com (d : MachineData) : Prop :=
  d.df = false ∧ BlockMem B.S sh.frameSize B.m0 d.dmem ∧
    ∀ o ∈ sh.keep, ∀ i < o.2, d.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i)) =
      B.m0.dmem.get? (rspOf B.m0 + BitVec.ofNat 64 (o.1 + i))

/-- **A row's facts**, row `j`: `j`, `32 t`, `cnt` in their ghosts, the rows before it in the buffer. -/
def RowF (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 26).toNat = j ∧ j < B.cnt sh ∧ g 27 = BitVec.ofNat 64 B.start ∧ (g 36).toNat = B.cnt sh ∧
    BufAt d.dmem (B.bufA sh) (B.bufAt sh j)

/-- **The regions' bases**, every cut's: the closure, the word holding `ctx`, `ctx`, the table's rows' `Rows`,
`TABLES`. -/
def Gh (g : Nat → BitVec 64) : Prop :=
  g 18 = B.y.clo ∧ g 19 = B.y.cs ∧ g 20 = B.y.ctx ∧ g 21 = off B.y.ta (traceRowsOff sh.kind) ∧
    g 22 = addrOf gPowTablesLabel

/-- **The end or a stop**: at the piece's end (`tl`, of the code placed at `k`) with `FillBlockPost`, or at a stop. -/
def Done [Host] (k tl : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + tl) ∧
    FillBlockPost B.S sh.frameSize sh.bufOff sh.keep sh.regs sh.kind B.a B.t B.m0 st.data) ∨ B.Stp st

/-- **The facts at a row's head.** -/
def AtLoop (g : Nat → BitVec 64) (d : MachineData) : Prop := Gh sh B g ∧ Com sh B d ∧ ∃ j, RowF sh B j g d

end

end

end ProverAsm.Layout.FillJob.Block
