module

public import ProverAsm.Runtime.HashTableInsert

/-!
# The generic table as the segments' overlay table

`ProverAsm.Model.Segments.RawTable` is the `Nat`-keyed, `Fold`-hashed table the fixups' lookup
reads, with a weaker `Rep` (no counts, no shape). `RawTable.toSeg` and `Rep.toSeg`: a generic table
holding a map under `foldHash` is one there.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

namespace RawTable

variable {V : Type}

/-- The table as the segments' `RawTable` (no `growth_left`). -/
def toSeg (t : RawTable Nat V) : ProverAsm.Model.Segments.RawTable V :=
  ⟨t.mask, t.items, t.ctrl, t.key, t.val⟩

theorem probeAt_toSeg (t : RawTable Nat V) (h : Nat) :
    ∀ n, t.toSeg.probeAt h n = t.probeAt h n
  | 0 => rfl
  | n + 1 => by
    show (t.toSeg.probeAt h n + 16 * n + 16) &&& t.mask = _
    rw [probeAt_toSeg t h n]; rfl

/-- **A generic table holding `m` under `Fold`'s hash holds it as the segments' table.** -/
theorem Rep.toSeg {t : RawTable Nat V} {m : Nat → Option V}
    (hr : t.Rep ProverAsm.Model.Segments.foldHash m) : t.toSeg.Rep m := by
  have hs := hr.shape
  refine ⟨fun i hi hf ↦ ?_, fun k v hk ↦ ?_, fun h0 k ↦ ?_⟩
  · -- A full byte, a bucket's or its mirror's.
    show m (t.key (i &&& t.mask)) = some (t.val (i &&& t.mask))
    change (t.ctrl i).toNat < 0x80 at hf
    have hi' : i < t.mask + 1 + 16 := by
      have hm : t.toSeg.mask = t.mask := rfl
      omega
    have hb : (i &&& t.mask) ≤ t.mask := Nat.and_le_right
    refine hr.full _ hb ?_
    by_cases hle : i ≤ t.mask
    · rwa [hs.and_mask, Nat.mod_eq_of_lt (by omega)]
    · by_cases hlast : i ≤ t.mask + 15
      · have := hs.ctrl_full (pos := t.mask) (j := i - t.mask) le_rfl (by omega)
          (by rwa [show t.mask + (i - t.mask) = i by omega])
        rw [show t.mask + (i - t.mask) = i by omega] at this
        show (t.ctrl _).toNat < 0x80
        rw [← this]; exact hf
      · -- Byte `mask + 16`: the trailing group's last.
        have hm := hr.mirror 15 (by decide)
        rw [show t.mask + 1 + 15 = i by omega] at hm
        rw [hm] at hf
        unfold trail at hf
        obtain ⟨b, hbB⟩ := hs.pow2
        show (t.ctrl _).toNat < 0x80
        by_cases h16 : 16 ≤ t.mask + 1
        · simp only [h16, ↓reduceIte] at hf
          have hb16 : 16 ∣ t.mask + 1 := by
            have hb4 : 4 ≤ b := by
              by_contra hlt
              have : 2 ^ b < 2 ^ 4 := Nat.pow_lt_pow_right (by decide) (by omega)
              omega
            rw [hbB]; exact Nat.pow_dvd_pow 2 hb4
          obtain ⟨c, hc⟩ := hb16
          rw [hs.and_mask, show i = 15 + (t.mask + 1) * 1 by omega, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
          exact hf
        · simp only [h16, ↓reduceIte, show ¬ (t.mask + 1 + 15 < 16) by omega] at hf
          have hb4 : b ≤ 4 := by
            by_contra hgt
            have : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          obtain ⟨c, hc⟩ : t.mask + 1 ∣ 16 := by
            rw [hbB, show (16 : Nat) = 2 ^ 4 from rfl]; exact Nat.pow_dvd_pow 2 hb4
          rw [hs.and_mask, show i = (t.mask + 1 + 15 - 16) + (t.mask + 1) * c by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          exact hf
  · obtain ⟨n, hn, j, hj, hf, hkey, hbef⟩ := hr.reach k v hk
    obtain ⟨j', hj', hb', hc'⟩ := hs.byte_of_bucket (probeAt_le t _ n) hj
    refine ⟨n, hn, j', hj', ?_, ?_, fun n' hn' j'' hj'' he ↦ ?_⟩
    · show t.ctrl (t.toSeg.probeAt _ n + j') = _
      rw [probeAt_toSeg, hc', hr.h2Ok _ Nat.and_le_right hf, hkey]; rfl
    · show t.key ((t.toSeg.probeAt _ n + j') &&& t.mask) = k
      rw [probeAt_toSeg, hb']; exact hkey
    · exact hbef n' hn' j'' hj'' (by rw [← probeAt_toSeg]; exact he)
  · rcases hm : m k with _ | v
    · rfl
    · exfalso
      obtain ⟨n, -, j, -, hf, -, -⟩ := hr.reach k v hm
      have h0' : t.items = 0 := h0
      rw [hr.items] at h0'
      unfold count at h0'
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0'
      have := h0' _ (List.mem_range.2 (Nat.lt_succ_of_le (Nat.and_le_right
        (n := t.probeAt (ProverAsm.Model.Segments.foldHash k) n + j) (m := t.mask))))
      simp only [decide_eq_true_eq] at this
      exact this hf

end RawTable

end

end ProverAsm.Runtime.HashTable
