module

public import ProverX64V3Clmul.Shim.ProveExec.RunRepr
import ProverAsm.Heavy

/-!
# A published run with the pages that the machine has

The memory of a run may have one page more than the serial run's: `segments::run` reserves the pages of all cells that its dispatches reach, used or not. `withPages e P` is the run
`e` with `P` pages. `PagesOf e P`: `P` is at least `e`'s, and at most one more than the pages that `e`'s cells fill. `pageRepr P` represents `e` by `withPages e P` with `PagesOf e P`, and
`pagedRepr` by one with some such `P`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.ProveExec (HeadRepr headRepr_run)

@[expose] public section

/-- The run `e` with `P` pages. -/
def withPages {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (P : Nat) : Execution (EntryTypes RunTrace Block) :=
  { e with mem := { e.mem with pages := P } }

/-- **The page counts that a call may leave for the run `e`**: at least `e`'s, and at most one more than the pages that the cells `e` covers fill. -/
def PagesOf {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (P : Nat) : Prop :=
  e.mem.pages ≤ P ∧ P ≤ e.memUsed / ProverAsm.Model.Execute.page + 1

/-- **A run in memory with `P` pages** (`PagesOf`). -/
def pageRepr (Block : Type) (P : Nat) : ExecRepr RunTrace Block where
  execAt d a e bl := PagesOf e P ∧ (runRepr Block).execAt d a (withPages e P) bl
  execAt_move h h1 h2 := ⟨h.1, (runRepr Block).execAt_move h.2 h1 h2⟩
  lanesAt := (runRepr Block).lanesAt
  lanesAt_frame := (runRepr Block).lanesAt_frame
  lanesAt_ptr := (runRepr Block).lanesAt_ptr

/-- **A run in memory with one of the page counts `PagesOf`.** -/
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
