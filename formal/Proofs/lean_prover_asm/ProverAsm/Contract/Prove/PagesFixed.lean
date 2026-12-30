module

public import ProverAsm.Contract.Prove.PagedRepr
import ProverAsm.Contract.Layout.TraceFrame
import ProverAsm.Heavy

/-!
# The number of pages of a run in memory is one word

`RunAt` reads the number of pages in the word at `16`. So a published run with `P` pages (`withPages e P`) is not the run `e` at the same address, if `P` is not `e`'s number.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Model.End ProverAsm.Model.Orch

public section

variable {Block : Type} {d : DataMem} {a : BitVec 64} {e e' : Execution (EntryTypes RunTrace Block)} {bl bl' : List HeapBlock}

/-- **Two runs at one address have the same number of pages.** -/
theorem execAt_pages (h : (runRepr Block).execAt d a e bl) (h' : (runRepr Block).execAt d a e' bl') : e.mem.pages = e'.mem.pages := by
  obtain ⟨_, h, -⟩ := h
  obtain ⟨_, h', -⟩ := h'
  exact (ProverAsm.Contract.Layout.wordOf_usizeAt h.np).symm.trans (ProverAsm.Contract.Layout.wordOf_usizeAt h'.np)

/-- **Memory with `P` pages holds the run `e` itself if and only if `P` is `e`'s number of pages.** -/
theorem execAt_withPages_iff {P : Nat} (h : (runRepr Block).execAt d a (withPages e P) bl) : (∃ bl', (runRepr Block).execAt d a e bl') ↔ e.mem.pages = P := by
  refine ⟨fun ⟨_, h'⟩ ↦ execAt_pages h' h, fun hP ↦ ⟨bl, ?_⟩⟩
  subst hP
  exact h

end

#guard_axioms execAt_pages
#guard_axioms execAt_withPages_iff

end ProverAsm.Contract.Prove
