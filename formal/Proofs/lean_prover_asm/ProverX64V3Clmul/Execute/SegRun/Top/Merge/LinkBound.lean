module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
import ProverAsm.Heavy

/-!
# `segments::run`'s merge (x86-64): how long the links' lists are

`linksFit_of_by`: the lists before the merge of output `j` (`LinksFit`), with the hypotheses of
`fits_of_countsBy` and the links' bound at the loop's head (`LinksBy`,
`ProverAsm/Model/Segments/LinkBound.lean`). `replay_links_le`: one event.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

export ProverAsm.Model.Segments (LinksBy LinksFit linkEvents)

open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

public section

/-- **One event** lengthens a list by at most two. -/
theorem replay_links_le {sk : Nat → Bool} {m m' : Mem GPow} {e : Event} (h : replay sk m e = some m') (k : Nat) :
    (m'.links k).length ≤ (m.links k).length + 2 := by
  have h1 := replay_links h k
  have h2 : (if e.isLink then 1 else 0) ≤ 1 := by split <;> decide
  omega

variable [Kraken.Labels] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}

/-- **The links' lists fit** after the first `j` merges. -/
theorem linksFit_of_by {s' w : WalkState GPow} {gs : List SegOut} {j segs : Nat} (hl : LinksBy s) (hs : CountsBy s)
    (hP : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n))
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) segs 0 s' (gs.take j) = some w) :
    LinksFit w (gs.drop j) := by
  obtain ⟨v, hP, hy⟩ := hP
  exact (linksFit_start (.reaches (plan := c.plan) hP.walk.reaches hl)
    (CountsBy.reaches (plan := c.plan) hP.walk.reaches hs).2 hP.prep hy hr).merged hm

end

#guard_axioms linksFit_of_by

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
