module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Fit
public import ProverX64V3Clmul.Execute.SegRun.Launch.ConstKeep
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.ReadyOf

/-!
# `segments::run`'s dispatch (x86-64): a segment worker's entry, the model's facts

What `WorkerPre` asks of the dispatched prediction alone, from `Pass`: the bounds increase and are
at least `2` (`Pass.incr`, `Pass.two`), the predicted frames and heaps fit (`Pass.fits`); two
segments own no common cell, and a cell one segment owns is none another reads (`Pass.own_once`,
`Pass.own_not_read`): it is the next segment's first frame or foreign (`par_lo`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount bound bounds_getD bound_mono
  bound_lt_succ firstIter_le_bound bound_le_last prep_segs ready_of_prep parLo_le)
open ProverX64V3Clmul.Execute.SegRun (segOwn segReads seg0)

public section

variable [Kraken.Labels] {c : Ctx} {s t v yp : WalkState GPow} {p : Prediction Arg} {n : Nat}

omit [Kraken.Labels] in
/-- Bound `j` of the dispatch. -/
theorem bs_getD {n threads j : Nat} (hj : j ≤ segmentCount n threads) :
    (Pass.bs n threads).getD j 0 = bound n (segmentCount n threads) j :=
  bounds_getD hj

/-- **The bounds increase.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.incr {i j : Nat} (hij : i < j)
    (hj : j ≤ segmentCount n c.threads) :
    (Pass.bs n c.threads).getD i 0 < (Pass.bs n c.threads).getD j 0 := by
  rw [bs_getD (by omega), bs_getD hj]
  exact Nat.lt_of_lt_of_le (bound_lt_succ (Nat.min_le_left _ _) (by omega))
    (bound_mono n (segmentCount n c.threads) (Nat.succ_le_of_lt hij))

/-- Every bound is at least `2`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.two {i : Nat}
    (hi : i ≤ segmentCount n c.threads) : 2 ≤ (Pass.bs n c.threads).getD i 0 := by
  rw [bs_getD hi]
  exact Nat.le_trans (by decide) (firstIter_le_bound n (segmentCount n c.threads) i)

/-- Every bound is at most `n`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.bs_le (hp : Pass c s t p n v) {i : Nat}
    (hi : i ≤ segmentCount n c.threads) : (Pass.bs n c.threads).getD i 0 ≤ n := by
  obtain ⟨h2, h5⟩ := prep_segs hp.prep
  rw [bs_getD hi]
  exact Nat.le_trans (bound_le_last (Nat.lt_of_lt_of_le (by decide) h2) h5 hi) (Nat.sub_le _ _)

/-- **Two segments own no common cell.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.own_once (hp : Pass c s t p n v)
    {i j k : Nat} (hi : i < segmentCount n c.threads) (hj : j < segmentCount n c.threads)
    (h1 : segOwn (seg0 yp p (Pass.bs n c.threads) i) k = true)
    (h2 : segOwn (seg0 yp p (Pass.bs n c.threads) j) k = true) : i = j := by
  rw [segOwn_iff] at h1 h2
  have mono : ∀ {a b : Nat}, a ≤ b → b ≤ segmentCount n c.threads →
      (Pass.bs n c.threads).getD a 0 ≤ (Pass.bs n c.threads).getD b 0 := fun {a b} hab hb ↦ by
    rcases Nat.lt_or_eq_of_le hab with h | rfl
    · exact Nat.le_of_lt (Pass.incr h hb)
    · exact Nat.le_refl _
  have hD := ready_of_prep hp.prep
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (hD.owns_disjoint (mono (Nat.succ_le_of_lt h) (by omega))
      (mono (Nat.le_succ j) hj) (hp.bs_le hj) h1 h2).elim
  · exact h
  · exact (hD.owns_disjoint (mono (Nat.succ_le_of_lt h) (by omega))
      (mono (Nat.le_succ i) hi) (hp.bs_le hi) h2 h1).elim

/-- **A cell segment `i` owns is none another segment reads.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Pass.own_not_read (hp : Pass c s t p n v)
    {i j k : Nat} (hi : i < segmentCount n c.threads) (hj : j < segmentCount n c.threads)
    (hij : j ≠ i) (h1 : segOwn (seg0 yp p (Pass.bs n c.threads) i) k = true) :
    segReads (seg0 yp p (Pass.bs n c.threads) j) k = false := by
  have h2 : segOwn (seg0 yp p (Pass.bs n c.threads) j) k = false := by
    cases h : segOwn (seg0 yp p (Pass.bs n c.threads) j) k with
    | false => rfl
    | true => exact absurd (hp.own_once hj hi h h1) hij
  have ho := segOwn_iff.mp h1
  have hpl : ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads) ≤ k := by
    refine parLo_le (threads := c.threads) hi ?_
    rw [← bs_getD (Nat.le_of_lt hi), ← bs_getD hi]
    exact ho
  have hlow : ProverAsm.Model.Segments.low ≤ k := by
    unfold Prediction.Owns at ho
    omega
  have hf : (ProverAsm.Model.Segments.inRange (seg0 yp p (Pass.bs n c.threads) j).next k ||
      SegRun.segForeign (seg0 yp p (Pass.bs n c.threads) j) k) = true := by
    unfold SegRun.segForeign
    rw [show (seg0 yp p (Pass.bs n c.threads) j).parLo =
      ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads) from rfl, Nat.ble_eq.mpr hpl,
      Nat.ble_eq.mpr hlow]
    cases ProverAsm.Model.Segments.inRange (seg0 yp p (Pass.bs n c.threads) j).next k <;> rfl
  unfold segReads
  rw [h2, hf]
  rfl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
