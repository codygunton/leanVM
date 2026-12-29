module

public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.ReadyDef

/-!
# The segments' cells are apart, from the tests before a dispatch

`E1`'s `segCells_owns` and `owns_unique` from `DispatchReady` instead of `prep`: they say nothing of the serial run that led to the dispatch.
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (WalkState Plan GPowTable)

public section

variable {T : Type} [GPowTable T] {plan : Plan} {threads : Nat} {v : WalkState T} {p : Prediction Arg} {n : Nat}

/-- Segment `j`'s cells are cells it owns: its predicted arguments at or above `low` are. -/
theorem DispatchReady.segCells_owns (hq : DispatchReady plan threads p n v) {j k : Nat}
    (hj : j < segmentCount n threads) (h : SegCells p (bounds n (segmentCount n threads)) j k) :
    p.Owns (bound n (segmentCount n threads) j) (bound n (segmentCount n threads) (j + 1)) k := by
  rcases h with h | ⟨hlow, hk⟩
  · exact (ownIn_segOwn hj).1 h
  · rw [bounds_getD hj.le] at hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have h5 := firstIter_le_bound n (segmentCount n threads) j
    simp only [firstIter] at h5
    exact Prediction.seed_owned p (by omega) (bound_lt_succ (segmentCount_le n threads) hj)
      (hq.args a ha).1 hlow

/-- Two segments own no common cell. -/
theorem DispatchReady.owns_unique (hq : DispatchReady plan threads p n v)
    {j j' k : Nat} (hj : j < segmentCount n threads) (hj' : j' < segmentCount n threads)
    (h : p.Owns (bound n (segmentCount n threads) j) (bound n (segmentCount n threads) (j + 1)) k)
    (h' : p.Owns (bound n (segmentCount n threads) j') (bound n (segmentCount n threads) (j' + 1))
      k) : j = j' := by
  obtain ⟨h2, hn⟩ := hq.segs
  have hle : ∀ i, i ≤ segmentCount n threads → bound n (segmentCount n threads) i ≤ n :=
    fun i hi ↦ (bound_le_last (by omega) hn hi).trans (Nat.sub_le n 1)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hq.owns_disjoint (bound_mono _ _ hlt) (bound_mono _ _ (Nat.le_succ _))
      (hle _ hj') h h'
  · exact hq.owns_disjoint (bound_mono _ _ hlt) (bound_mono _ _ (Nat.le_succ _))
      (hle _ hj) h' h

end

end ProverAsm.Model.Segments
