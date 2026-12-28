module

public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Segments.Bounds
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.RawTable
public import ProverAsm.Model.Segments.Ready
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.Sim.Link
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public meta import ProverAsm.Heavy

/-!
# A merged dispatch leaves `fp` below `MAX_CELLS` (the model)

`dispatch_fp`: a merge puts the run at the predicted start of the bound its segment ends at (`mergeRun`), so after the
last one `fp` is a predicted frame of an iteration before the stream's end. The test before the dispatch (`qualifies`)
keeps these frames below the heap's start when the loop started, and the heap below `MAX_CELLS`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open ProverAsm.Model.Execute (WalkState Plan arms maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
public section
/-- A dispatch of at least one segment has an out. -/
theorem runSegs_ne {S E A G : Type} {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat} {c : Nat} {s : S}
    {o : Option (S × List G)} (h : RunSegs M p bs c s o) (hc : c + 1 < bs.length) :
    ∀ y, o = some y → y.2 ≠ [] := by
  cases h with
  | done h1 => omega
  | failed => intro y hy; cases hy
  | ran =>
    intro y hy
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact List.cons_ne_nil _ _
/-- After the merges of one or more segments, `fp` is the predicted frame of a bound. -/
theorem mergeAll_fp {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {gs : List SegOut} {c : Nat} {w w' : WalkState GPow}, gs ≠ [] →
      mergeAll (segMachine plan) p bs segs c w gs = some w' → ∃ j, w'.2.1.fp = (p.start (bs.getD j 0)).fp
  | [], _, _, _, hne, _ => absurd rfl hne
  | g :: gs, c, w, w', _, hm => by
    unfold mergeAll at hm
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    have h3 : segMerge w g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some w1 := h1
    obtain ⟨m1, -, -, -, -, -, -, rfl⟩ := segMerge_some h3
    rcases gs with _ | ⟨g2, gs⟩
    · cases h2
      exact ⟨c + 1, rfl⟩
    · exact mergeAll_fp (List.cons_ne_nil _ _) h2
/-- **`fp` after a merged dispatch is below `MAX_CELLS`**, for the dispatch the tests lead to. -/
theorem dispatch_fp {plan : Plan} {threads n : Nat} {p : Prediction Arg} {s v y w : WalkState GPow}
    (hq : prep (execDriver plan) threads s (.ready p n v))
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) y (some w)) : w.2.1.fp < maxCells := by
  obtain ⟨hsegs, hn⟩ := prep_segs hq
  obtain ⟨u, _, hsu, _, hat2, hqu, _⟩ := prep_ready hq
  obtain ⟨-, hres, -, hreach⟩ := qualifies_eq_true.mp hqu
  have hnf : s.2.1.nextFree ≤ p.at2.nextFree := by
    rw [hat2]
    exact Reaches.nextFree_le (arms GPow) hsu
  have hr : reach p n < maxCells := hreach
  have hfp : ∀ j, (p.start ((bounds n (segmentCount n threads)).getD j 0)).fp < maxCells := fun j ↦ by
    have hj : (bounds n (segmentCount n threads)).getD j 0 ≤ n := by
      by_cases hj : j ≤ segmentCount n threads
      · rw [bounds_getD hj]
        exact (bound_le_last (by omega) hn hj).trans (Nat.sub_le _ _)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bounds_length]; omega)]
        exact Nat.zero_le _
    have h1 : (p.start ((bounds n (segmentCount n threads)).getD j 0)).fp ≤ s.2.1.nextFree :=
      Prediction.start_fp_le hres (by simp only [firstIter] at hn; omega) hj
    unfold reach at hr
    omega
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs h =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    obtain ⟨j, hj⟩ := mergeAll_fp (runSegs_ne h (by rw [bounds_length]; omega) _ rfl) hm
    exact lt_of_eq_of_lt hj (hfp j)
end
#guard_axioms dispatch_fp
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
