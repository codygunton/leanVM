module

public import ProverX64V3Clmul.Shim.ProveExec.RunRepr
public import ProverAsm.Contract.Prove.ExecuteOnceShared
import ProverAsm.Heavy

/-!
# A published run with at least the model's pages

The memory of a run may have more pages than the serial run's: `segments::run` reserves the pages of all cells that its dispatches reach, used or not. `withPages e P` is the run
`e` with `P` pages. `pageRepr P` represents `e` by it, and `pagedRepr` by one with some `P`, at least `e`'s.

`pageReprOf N`, `pagedReprOf N`: the same for the page counts that `N` allows. `pagedRepr` is the one with the lower bound alone. **`pagedReprExact`** has `PagesOf`: at least `e`'s pages, and at
most one more than those that `e`'s cells fill. It says more, and gives `pagedRepr` (`ExecuteOncePost.paged`, `ExecuteOnceSharedIn.paged`).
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

/-- **The page counts that a call may leave for the run `e`**: at least `e`'s, and at most one more than the pages that the cells `e` covers fill. -/
def PagesOf {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (P : Nat) : Prop :=
  e.mem.pages ≤ P ∧ P ≤ e.memUsed / ProverAsm.Model.Execute.page + 1

/-- A run in memory with `P` pages, a count that `N` allows for it. -/
def pageReprOf (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (P : Nat) : ExecRepr RunTrace Block where
  execAt d a e bl := N e P ∧ (runRepr Block).execAt d a (withPages e P) bl
  execAt_move h h1 h2 := ⟨h.1, (runRepr Block).execAt_move h.2 h1 h2⟩
  lanesAt := (runRepr Block).lanesAt
  lanesAt_frame := (runRepr Block).lanesAt_frame
  lanesAt_ptr := (runRepr Block).lanesAt_ptr

/-- A run in memory with one of the page counts that `N` allows for it. `pagedRepr Block` is it for the counts that are at least the model's. -/
def pagedReprOf (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) : ExecRepr RunTrace Block where
  execAt d a e bl := ∃ P, (pageReprOf Block N P).execAt d a e bl
  execAt_move := fun ⟨P, h⟩ h1 h2 ↦ ⟨P, (pageReprOf Block N P).execAt_move h h1 h2⟩
  lanesAt := (runRepr Block).lanesAt
  lanesAt_frame := (runRepr Block).lanesAt_frame
  lanesAt_ptr := (runRepr Block).lanesAt_ptr

/-- **A run in memory with one of the page counts `PagesOf`**: both bounds. -/
abbrev pagedReprExact (Block : Type) : ExecRepr RunTrace Block := pagedReprOf Block PagesOf

end

public section

theorem headRepr_page (Block : Type) (P : Nat) : HeadRepr (pageRepr Block P) :=
  fun d ea v e ks ebl kbl h hv hn ↦ headRepr_run Block d ea v (withPages e P) ks ebl kbl h.2 hv hn

section
open EntryImage

variable {Block : Type} {rt : Runtime} {S : Nat}

/-- **`execute_once`'s postcondition with both bounds on the pages** gives the one with the lower bound. -/
theorem EntryImage.ExecuteOncePost.paged [Kraken.Labels] {R : OnceRel RunTrace Block} {V : ExecVocab} {σ : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}
    (h : ExecuteOncePost V R (pagedReprExact Block) rt S σ H program seg m m') : ExecuteOncePost V R (pagedRepr Block) rt S σ H program seg m m' := by
  obtain ⟨σ', H', hS, o, ks, ebl, kbl, hR, hv, hO, hs, ht⟩ := h
  refine ⟨σ', H', hS, o, ks, ebl, kbl, hR, hv, hO, ?_, ht⟩
  rcases o with e | ⟨_ | e⟩
  · exact hs
  · exact hs
  · obtain ⟨h1, h2, P, hP, h3⟩ := hs
    exact ⟨h1, h2, P, hP.1, h3⟩

/-- **`execute_once`'s contract with both bounds on the pages** gives the one with the lower bound. -/
theorem EntryImage.ExecuteOnceSharedIn.paged [Host] {R : OnceRel RunTrace Block} {V : ExecVocab} {Stp : MachineState → Prop} {PR : ProgramRepr} {x : ProverAsm.Statement.Input} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData}
    (h : ExecuteOnceSharedIn Stp V PR R (pagedReprExact Block) rt S x Z σ0 m0) : ExecuteOnceSharedIn Stp V PR R (pagedRepr Block) rt S x Z σ0 m0 :=
  fun σ H program bl seg m hm ↦ (h σ H program bl seg m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.paged⟩

end

end

#guard_axioms headRepr_page
#guard_axioms EntryImage.ExecuteOnceSharedIn.paged

end ProverAsm.Contract.Prove
