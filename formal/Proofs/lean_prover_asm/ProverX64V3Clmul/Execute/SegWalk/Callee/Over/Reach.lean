module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Probe
public import ProverX64V3Clmul.Execute.SegRun.HashTableSeg
public import ProverAsm.Model.HashTable.Rehash

/-!
# `Segment::over`: the probe ends

A table holding a map (hashbrown's generic `Rep`) has an `EMPTY` bucket: its capacity is below its
buckets' count and `growth_left` counts the buckets neither full nor `DELETED` within it
(`rep_exists_empty`). So a group of every probe sequence holds an `EMPTY` byte
(`rep_empty_reach`): the first group of a table of fewer than 16 buckets (its trailing byte
`mask + 1`), else the group that covers the `EMPTY` bucket (`probeAt_covers`). `stepPos` from the
probe's start is `probeAt` (`stepPos_probeAt`), which the machine's probe loops end by.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable

public section

variable {K V W : Type} {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

/-- **A table holding a map has an `EMPTY` bucket.** -/
theorem rep_exists_empty (hr : t.Rep hash m) : ∃ e ≤ t.mask, t.ctrl e = ctrlEmpty := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  -- Every bucket is full or `DELETED`.
  have hpart : t.count none + t.count (some ctrlDeleted) = t.mask + 1 := by
    rw [count_none_eq, count_some_eq]
    have hsplit := List.length_eq_length_filter_add (l := List.range (t.mask + 1))
      (fun j ↦ decide ((t.ctrl j).toNat < 0x80))
    rw [List.length_range] at hsplit
    have hdel : (List.range (t.mask + 1)).filter (fun j ↦ !decide ((t.ctrl j).toNat < 0x80)) =
        (List.range (t.mask + 1)).filter (fun j ↦ t.ctrl j == ctrlDeleted) := by
      refine List.filter_congr fun j hj ↦ ?_
      have hj' := List.mem_range.1 hj
      rcases hr.ctrlOk j (by omega) with h | h | h
      · exact absurd h (hne j (by omega))
      · rw [h]; decide
      · have hne' : t.ctrl j ≠ ctrlDeleted := fun he ↦ deleted_not_full (he ▸ h)
        simp [h, hne']
    rw [← hdel]
    exact hsplit.symm
  have hg := hr.growth
  have hc := capOf_lt t.mask
  rw [hr.items] at hg
  omega

/-- **A group of every probe sequence holds an `EMPTY` byte**, within the buckets' count. -/
theorem rep_empty_reach (hr : t.Rep hash m) (h : Nat) :
    ∃ n < t.mask + 1, ∃ j < 16, t.ctrl (t.probeAt h n + j) = ctrlEmpty := by
  have hs := hr.shape
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨e, he, hce⟩ := rep_exists_empty hr
    obtain ⟨b, hb⟩ := hr.pow2
    obtain ⟨n, hn, j, hj, hij⟩ := RawTable.probeAt_covers hb h16 h he
    refine ⟨n, by omega, j, hj, ?_⟩
    rw [hs.ctrl_group h16 (RawTable.probeAt_le t h n) hj, hij, hce]
  · have hpos := RawTable.probeAt_le t h 0
    refine ⟨0, by omega, t.mask + 1 - t.probeAt h 0, by omega, ?_⟩
    rw [show t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0) = t.mask + 1 by omega]
    exact hs.ctrl_pad (by omega)

/-- The probe sequence depends only on the mask. -/
theorem probeAt_seg {t : RawTable K V} {s : ProverAsm.Model.Segments.RawTable W}
    (hm : s.mask = t.mask) (h : Nat) : ∀ n, s.probeAt h n = t.probeAt h n
  | 0 => by simp only [ProverAsm.Model.Segments.RawTable.probeAt, RawTable.probeAt, hm]
  | n + 1 => by
    simp only [ProverAsm.Model.Segments.RawTable.probeAt, RawTable.probeAt, hm, probeAt_seg hm h n]

/-- `stepPos` from the probe's group `m` is the probe sequence's. -/
theorem stepPos_probeAt (s : ProverAsm.Model.Segments.RawTable W) (h : Nat) :
    ∀ n m, stepPos s.mask n (s.probeAt h m) (16 * m) = s.probeAt h (m + n)
  | 0, _ => rfl
  | n + 1, m => by
    rw [stepPos, show 16 * m + 16 = 16 * (m + 1) by omega]
    rw [show (s.probeAt h m + 16 * m + 16) &&& s.mask = s.probeAt h (m + 1) from rfl,
      stepPos_probeAt s h n (m + 1), show m + 1 + n = m + (n + 1) by omega]

/-- **The probe of a segments' table with the control bytes and mask of a table holding a map
meets an `EMPTY` byte** within its fuel, from its first group. -/
theorem seg_empty_reach {s : ProverAsm.Model.Segments.RawTable W} (hr : t.Rep hash m)
    (hm : s.mask = t.mask) (hc : ∀ j, s.ctrl j = t.ctrl j) (h : Nat) :
    ∃ n < s.mask + 1, HasEmpty s (stepPos s.mask n (h &&& s.mask) 0) := by
  obtain ⟨n, hn, j, hj, he⟩ := rep_empty_reach hr h
  refine ⟨n, by omega, j, hj, ?_⟩
  have := stepPos_probeAt s h n 0
  rw [Nat.zero_add] at this
  rw [show h &&& s.mask = s.probeAt h 0 from rfl, show (0 : Nat) = 16 * 0 from rfl, this,
    probeAt_seg hm, hc, he]
  rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
