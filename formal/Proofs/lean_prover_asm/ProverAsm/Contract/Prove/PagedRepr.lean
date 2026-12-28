module

public import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Heavy

/-!
# A published run with at least the model's pages

The memory of a run may have more pages than the serial run's: `segments::run` reserves the pages of all cells that its dispatches reach, used or not. `withPages e P` is the run
`e` with `P` pages. `pageRepr P` represents `e` by it, and `pagedRepr` by one with some `P`, at least `e`'s.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.ProveExec (HeadRepr headRepr_run)

@[expose] public section

/-- The run `e` with `P` pages. -/
def withPages {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (P : Nat) : Execution (EntryTypes RunTrace Block) :=
  { e with mem := { e.mem with pages := P } }

/-- **A run in memory with `P` pages**, at least the model's. -/
def pageRepr (Block : Type) (P : Nat) : ExecRepr RunTrace Block where
  execAt d a e bl := e.mem.pages ≤ P ∧ (runRepr Block).execAt d a (withPages e P) bl
  execAt_move h h1 h2 := ⟨h.1, (runRepr Block).execAt_move h.2 h1 h2⟩
  lanesAt := (runRepr Block).lanesAt
  lanesAt_frame := (runRepr Block).lanesAt_frame
  lanesAt_ptr := (runRepr Block).lanesAt_ptr

/-- **A run in memory with at least the model's pages.** -/
def pagedRepr (Block : Type) : ExecRepr RunTrace Block where
  execAt d a e bl := ∃ P, (pageRepr Block P).execAt d a e bl
  execAt_move := fun ⟨P, h⟩ h1 h2 ↦ ⟨P, (pageRepr Block P).execAt_move h h1 h2⟩
  lanesAt := (runRepr Block).lanesAt
  lanesAt_frame := (runRepr Block).lanesAt_frame
  lanesAt_ptr := (runRepr Block).lanesAt_ptr

end

public section

theorem headRepr_page (Block : Type) (P : Nat) : HeadRepr (pageRepr Block P) :=
  fun d ea v e ks ebl kbl h hv hn ↦ headRepr_run Block d ea v (withPages e P) ks ebl kbl h.2 hv hn

end

#guard_axioms headRepr_page

end ProverAsm.Contract.Prove
