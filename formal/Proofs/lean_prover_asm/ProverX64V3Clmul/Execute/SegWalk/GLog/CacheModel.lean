module

public import ProverAsm.Model.HashTable.Insert
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmptyDef
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel

/-!
# hashbrown's probe on the generic table, as the machine runs it

`Pool.Fixups.ProbeModel`'s scan of a group, for hashbrown's generic table
(`ProverAsm.Runtime.HashTable.RawTable K V` under `hash`), which a segment's cache
(`HashMap<u64, u32>`, `CacheAt`) is. The machine scans a group's bytes equal to the key's `h2` from
the lowest (`tzcnt`, then clearing the lowest bit), comparing each bucket's key with the key.
`BitInv hash t k pos R j0`: the mask `R` holds the group's `h2` bytes from `j0` on, and no byte
below `j0` is a hit. From there the scan finds `RawTable.probe`'s byte (`bitInv_hit`), or clears
the bit and goes on (`bitInv_next`), or runs out when the group holds no hit (`bitInv_none`).

- `probe_hit`, `probe_miss`, `probe_step`: a group's outcome in `RawTable.probe`: its hit, none at
  a group holding an `EMPTY` byte (`HasEmpty`), else the next group (`stepPos`, `stepPos_probeAt`);
- `hasEmpty_of_rep`: the probe ends: a group of the probe sequence from any hash, within the
  buckets' count, holds an `EMPTY` byte.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty)

open ProverX64V3Clmul.Pool.Fixups (find?_range_of_first find?_range_none testBit_and_sub_one)

@[expose] public section

variable {K V : Type} [DecidableEq K] (hash : K → Nat)

/-- The mask `R` holds the group's bytes equal to `k`'s `h2` from `j0` on, and no byte below `j0`
is a hit. -/
structure BitInv (t : RawTable K V) (k : K) (pos R j0 : Nat) : Prop where
  bits : ∀ j, R.testBit j = (decide (j0 ≤ j ∧ j < 16) && t.ctrl (pos + j) == h2 (hash k))
  miss : ∀ j < j0, t.hit hash k pos j = false

/-- The group at `pos` holds an `EMPTY` byte. -/
def HasEmpty (t : RawTable K V) (pos : Nat) : Prop := ∃ j < 16, t.ctrl (pos + j) = ctrlEmpty

/-- The group `n` steps on from position `pos` and stride `s`, as `probe` goes. -/
def stepPos (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, pos, _ => pos
  | n + 1, pos, s => stepPos mask n ((pos + s + 16) &&& mask) (s + 16)

end

public section

variable {K V : Type} [DecidableEq K] {hash : K → Nat} {t : RawTable K V} {k : K} {pos : Nat}

/-! ## The scan of a group -/

theorem BitInv.lowest_ge {R j0 b : Nat} (h : BitInv hash t k pos R j0) (hb : R.testBit b = true) :
    j0 ≤ b ∧ b < 16 ∧ t.ctrl (pos + b) = h2 (hash k) := by
  rw [h.bits] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

/-- A byte of the scanned range not in the mask is not the key's `h2`. -/
theorem BitInv.ne_of_low {R j0 j : Nat} (h : BitInv hash t k pos R j0) (hj0 : j0 ≤ j) (hj : j < 16)
    (hR : R.testBit j = false) : t.ctrl (pos + j) ≠ h2 (hash k) := fun he ↦ by
  rw [h.bits] at hR
  simp [he, hj0, hj] at hR

/-- **A hit**: the lowest byte of the mask whose bucket holds the key is `find?`'s. -/
theorem bitInv_hit {R j0 b : Nat} (h : BitInv hash t k pos R j0) (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (hk : t.key ((pos + b) &&& t.mask) = k) :
    (List.range 16).find? (t.hit hash k pos) = some b := by
  obtain ⟨h0, h16, hc⟩ := h.lowest_ge hb
  refine find?_range_of_first 16 b h16 (by simp [RawTable.hit, hc, hk]) fun j hj ↦ ?_
  rcases Nat.lt_or_ge j j0 with hj0 | hj0
  · exact h.miss j hj0
  · simp [RawTable.hit, h.ne_of_low hj0 (by omega) (hlow j hj)]

/-- **A miss**: the mask with its lowest bit cleared holds the rest. -/
theorem bitInv_next {R j0 b : Nat} (h : BitInv hash t k pos R j0) (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (hk : t.key ((pos + b) &&& t.mask) ≠ k) :
    BitInv hash t k pos (R &&& (R - 1)) (b + 1) := by
  obtain ⟨h0, h16, hc⟩ := h.lowest_ge hb
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [testBit_and_sub_one hb hlow, h.bits]
    by_cases hjb : j = b
    · subst hjb; simp
    · by_cases hj : j < b
      · have := hlow j hj
        rw [h.bits] at this
        rw [this]
        simp [show ¬ (b + 1 ≤ j) by omega]
      · simp [hjb, show (j0 ≤ j ↔ b + 1 ≤ j) by omega]
  · rcases Nat.lt_or_ge j j0 with hj0 | hj0
    · exact h.miss j hj0
    · rcases Nat.lt_or_ge j b with hjb | hjb
      · simp [RawTable.hit, h.ne_of_low hj0 (by omega) (hlow j hjb)]
      · obtain rfl : j = b := by omega
        simp [RawTable.hit, hk]

/-- **No byte left**: the group holds no hit. -/
theorem bitInv_none {j0 : Nat} (h : BitInv hash t k pos 0 j0) :
    (List.range 16).find? (t.hit hash k pos) = none := by
  refine find?_range_none fun j hj ↦ ?_
  rcases Nat.lt_or_ge j j0 with hj0 | hj0
  · exact h.miss j hj0
  · simp [RawTable.hit, h.ne_of_low hj0 hj (Nat.zero_testBit j)]

/-- The mask of the whole group. -/
theorem bitInv_start {R : Nat}
    (h : ∀ j, R.testBit j = (decide (j < 16) && t.ctrl (pos + j) == h2 (hash k))) :
    BitInv hash t k pos R 0 :=
  ⟨fun j ↦ by rw [h]; simp, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-! ## A group in `probe` -/

/-- A group holding a hit: the probe's bucket. -/
theorem probe_hit {fuel stride j : Nat} (hf : (List.range 16).find? (t.hit hash k pos) = some j) :
    t.probe hash k (fuel + 1) pos stride = some ((pos + j) &&& t.mask) := by
  simp only [RawTable.probe, hf]

/-- A group without a hit, holding an `EMPTY` byte: the probe finds nothing. -/
theorem probe_miss {fuel stride : Nat} (hf : (List.range 16).find? (t.hit hash k pos) = none)
    (he : HasEmpty t pos) : t.probe hash k (fuel + 1) pos stride = none := by
  obtain ⟨j, hj, hje⟩ := he
  have hany : ((List.range 16).any fun j ↦ t.ctrl (pos + j) == ctrlEmpty) = true :=
    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by simp [hje]⟩
  simp only [RawTable.probe, hf, hany, ↓reduceIte]

/-- A group without a hit or an `EMPTY` byte: the probe goes on to the next group. -/
theorem probe_step {fuel stride : Nat} (hf : (List.range 16).find? (t.hit hash k pos) = none)
    (he : ¬ HasEmpty t pos) :
    t.probe hash k (fuel + 1) pos stride =
      t.probe hash k fuel ((pos + stride + 16) &&& t.mask) (stride + 16) := by
  have hany : ((List.range 16).any fun j ↦ t.ctrl (pos + j) == ctrlEmpty) = false := by
    rw [List.any_eq_false]
    intro j hj
    simp only [beq_iff_eq]
    exact fun hje ↦ he ⟨j, List.mem_range.mp hj, hje⟩
  simp only [RawTable.probe, hf, hany, Bool.false_eq_true, ↓reduceIte]

/-! ## The probe ends -/

omit [DecidableEq K] in
/-- **`stepPos` is the probe sequence**: from group `m` with its stride, `n` steps on. -/
theorem stepPos_probeAt (g : RawTable K V) (h : Nat) :
    ∀ n m, stepPos g.mask n (g.probeAt h m) (16 * m) = g.probeAt h (m + n)
  | 0, _ => rfl
  | n + 1, m => by
    show stepPos g.mask n ((g.probeAt h m + 16 * m + 16) &&& g.mask) (16 * m + 16) = _
    rw [show (g.probeAt h m + 16 * m + 16) &&& g.mask = g.probeAt h (m + 1) from rfl,
      show 16 * m + 16 = 16 * (m + 1) by omega, stepPos_probeAt g h n (m + 1), Nat.add_right_comm]
    rfl

/-- **The probe ends**: a table holding a map has a group of the probe sequence from any hash,
within the buckets' count, holding an `EMPTY` byte (an `EMPTY` bucket, `rep_exists_empty`, which
the first `B/16` groups cover, `probeAt_covers`; a table of fewer than 16 buckets has its padding
byte `EMPTY` in the first group). -/
theorem hasEmpty_of_rep {mp : K → Option V} (hr : t.Rep hash mp) (h : Nat) :
    ∃ n < t.mask + 1, HasEmpty t (stepPos t.mask n (h &&& t.mask) 0) := by
  have hs := hr.shape
  obtain ⟨e, he, hee⟩ := WalkMem.Spread.rep_exists_empty hr
  obtain ⟨b, hb⟩ := hr.pow2
  have hsp : ∀ n, stepPos t.mask n (h &&& t.mask) 0 = t.probeAt h n := fun n ↦ by
    have := stepPos_probeAt t h n 0
    rwa [Nat.mul_zero, Nat.zero_add, show t.probeAt h 0 = h &&& t.mask from rfl] at this
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨n, hn, j, hj, hnj⟩ := RawTable.probeAt_covers hb h16 h he
    refine ⟨n, by have := Nat.div_le_self (t.mask + 1) 16; omega, j, hj, ?_⟩
    rw [hsp, hs.ctrl_group h16 (RawTable.probeAt_le t h n) hj, hnj, hee]
  · have hp := RawTable.probeAt_le t h 0
    refine ⟨0, by omega, t.mask + 1 - t.probeAt h 0, by omega, ?_⟩
    rw [hsp, show t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0) = t.mask + 1 by omega,
      hs.ctrl_pad (by omega)]

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
