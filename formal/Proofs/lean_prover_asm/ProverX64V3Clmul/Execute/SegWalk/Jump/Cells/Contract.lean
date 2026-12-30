module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Contract

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `cells`: its contract

The handler's first piece, from its entry `.LBB520_855` (directive 4782) under `OpPre`: the three
cells `ac = fp + oc`, `ad = fp + od`, `af = fp + of` of the op (`JumpAt`), each checked against
`MAX_CELLS` (the model's `cellAt`, `jump_step`):

- all three below: at the reads' entry `.LBB520_866` (directive 4830) in `CellsDone`: memory as at
  the entry but in `Arith.cellsW` (which the piece does not write), RBX `ac`, R12 `ad`, R14 `af`;
- one past it: at its error exit (`9593`, `9660`, `10464`, after `ExecError::new`) with the
  `OutOfMemory` error (`OpErrOut`), the model's `.error .outOfMemory`;
- or a stop entry, in `ExecError::new`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellsW CellsOk)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **At the reads' entry** (directive 4830, `.LBB520_866`), the cells computed: the handler's end
so far (`OpEnd`), memory kept and changed only in `cellsW` since the entry, RBX `ac`, R12 `ad`,
R14 `af`. -/
structure CellsDone [Kraken.Labels] (c : OpCtx) (ac ad af : Nat) (m : MachineData) : Prop
    extends OpEnd c (fw c) m where
  kept : Kept c.m0.dmem m.dmem
  same : ∀ p, ¬ cellsW c p → m.dmem.get? p = c.m0.dmem.get? p
  rbx : (reg m .rbx).toNat = ac
  r12 : (reg m .r12).toNat = ad
  r14 : (reg m .r14).toNat = af

/-- The cells' error exits, after `ExecError::new` (`oc`, `od`, `of`). -/
def cellsErrExits : List Nat := [9593, 9660, 10464]

/-- **`cells`' contract**, the code placed at `k`: from the handler's entry (4782), the reads'
entry with the cells, an error exit with `OutOfMemory`, or a stop entry. -/
def CellsSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (oc od of : Nat) : Prop :=
  Eventually E.tr
    (fun st ↦
      (st.pc = Host.addrOf (k + 4830) ∧ CellsOk c.fp oc od of ∧
        CellsDone c (c.fp + oc) (c.fp + od) (c.fp + of) st.data) ∨
      (∃ e ∈ cellsErrExits, st.pc = Host.addrOf (k + e) ∧ ¬ CellsOk c.fp oc od of ∧
        OpErrOut c (fw c) (faultTag .outOfMemory) e st.data) ∨ E.Stp st)
    ⟨c.m0, Host.addrOf (k + 4782)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
