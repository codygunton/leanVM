module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Room
import ProverAsm.Heavy

/-!
# The loop head's facts of the model do not bound the links' lists (x86-64)

`LinksBy s` is not a consequence of what the cuts say of the model's state `s`: `GoOk`, `CountsBy`, and links to cells below `used`. None of them reads how long a
list is, and a list may name one cell many times. So `linksBy_free`: each state that has them gives a state that has them too, with the same run, cells and `used`,
and without `LinksBy`. It says nothing of machine memory: no machine state is built here.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (LinksBy linkBumps)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

public section

/-- **The facts of the loop's head do not give `LinksBy`**: cell `k`'s list may be longer than the steps allow. -/
theorem linksBy_free [Kraken.Labels] {c : Ctx} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {k : Nat} (h : GoOk c x es) (hc : CountsBy x)
    (hl : ∀ i, ∀ p ∈ x.1.links i, p < x.1.used) (hk : k < x.1.used) :
    ∃ y : WalkState GPow, GoOk c y es ∧ CountsBy y ∧ (∀ i, ∀ p ∈ y.1.links i, p < y.1.used) ∧
      y.2 = x.2 ∧ y.1.cells = x.1.cells ∧ y.1.used = x.1.used ∧ ¬ LinksBy y := by
  refine ⟨(x.1.setLinks k (List.replicate (linkBumps * x.2.1.steps + 1) k), x.2), ⟨h.counts, h.cnts, h.marks, h.inv, h.streams, h.ins⟩, hc, fun i p hp ↦ ?_,
    rfl, rfl, rfl, fun hb ↦ ?_⟩
  · rw [ProverAsm.Model.Execute.Mem.links_setLinks] at hp
    split at hp
    · rw [List.eq_of_mem_replicate hp]
      exact hk
    · exact hl i p hp
  · have h1 := hb k
    rw [ProverAsm.Model.Execute.Mem.links_setLinks, ite_eq_left rfl, List.length_replicate] at h1
    exact Nat.not_succ_le_self _ h1

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.linksBy_free
