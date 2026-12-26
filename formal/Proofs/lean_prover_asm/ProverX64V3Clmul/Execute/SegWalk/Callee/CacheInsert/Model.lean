module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Reach
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Slot

/-!
# The cache's insert: one probe for the key and its slot, the model

`HashMap::insert` walks the key's probe sequence once: at each group it compares the buckets whose byte
is the key's `h2`, remembers the first special byte's bucket, and stops at a group with an `EMPTY` byte.

- `Seen t k n`: the groups before `n` hold neither the key nor an `EMPTY` byte; `SlotSt t h n o`: `o` is
  what the search for a slot has after them.
- `find_none`: at an `EMPTY` byte the key is not in the table; `slot_found`: the bucket remembered, fixed
  up, is `findInsertSlot`'s.
- `Bits`: the bytes left in a group's mask (`Pool.Fixups.BitInv` for any key and hash).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable

variable {K V : Type}

@[expose] public section

/-- The group at `pos` holds an `EMPTY` byte. -/
def Emp (t : RawTable K V) (pos : Nat) : Prop := ∃ j < 16, t.ctrl (pos + j) = ctrlEmpty

/-- **The groups before `n`** hold no hit for `k` and no `EMPTY` byte. -/
structure Seen [DecidableEq K] (hash : K → Nat) (t : RawTable K V) (k : K) (n : Nat) : Prop where
  miss : ∀ n' < n, ∀ j < 16, t.hit hash k (t.probeAt (hash k) n') j = false
  noEmp : ∀ n' < n, ¬Emp t (t.probeAt (hash k) n')

/-- **The slot's search after the groups before `n`**: no special byte yet, or the first one's bucket. -/
def SlotSt (t : RawTable K V) (h n : Nat) : Option Nat → Prop
  | none => ∀ n' < n, t.firstSpecial (t.probeAt h n') = none
  | some i => ∃ n0 < n, ∃ j, (∀ n' < n0, t.firstSpecial (t.probeAt h n') = none) ∧
      t.firstSpecial (t.probeAt h n0) = some j ∧ i = (t.probeAt h n0 + j) &&& t.mask

/-- The mask `R` holds a group's `h2` bytes `C` from `j0` on, and no byte below `j0` is one whose bucket
holds the key (`E`). -/
structure Bits (C E : Nat → Bool) (R j0 : Nat) : Prop where
  bits : ∀ j, R.testBit j = (decide (j0 ≤ j ∧ j < 16) && C j)
  miss : ∀ j < j0, (C j && E j) = false

end

public section

theorem Bits.start {C E : Nat → Bool} {R : Nat} (h : ∀ j, R.testBit j = (decide (j < 16) && C j)) :
    Bits C E R 0 := ⟨fun j ↦ by rw [h]; simp, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- The lowest byte left is an `h2` byte. -/
theorem Bits.low {C E : Nat → Bool} {R j0 b : Nat} (h : Bits C E R j0) (hb : R.testBit b = true) :
    j0 ≤ b ∧ b < 16 ∧ C b = true := by
  rw [h.bits] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

/-- **Its bucket does not hold the key**: the mask with the bit cleared holds the rest. -/
theorem Bits.next {C E : Nat → Bool} {R j0 b : Nat} (h : Bits C E R j0) (hb : R.testBit b = true)
    (hlow : ∀ j < b, R.testBit j = false) (hk : E b = false) : Bits C E (R &&& (R - 1)) (b + 1) := by
  obtain ⟨h0, h16, -⟩ := h.low hb
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [ProverX64V3Clmul.Pool.Fixups.testBit_and_sub_one hb hlow, h.bits]
    by_cases hjb : j = b
    · subst hjb; simp
    · by_cases hj : j < b
      · have := hlow j hj
        rw [h.bits] at this
        rw [this]
        simp [show ¬(b + 1 ≤ j) by omega]
      · simp [hjb, show (j0 ≤ j ↔ b + 1 ≤ j) by omega]
  · rcases Nat.lt_or_ge j j0 with hj0 | hj0
    · exact h.miss j hj0
    · rcases Nat.lt_or_ge j b with hjb | hjb
      · have := hlow j hjb
        rw [h.bits] at this
        have hc : C j = false := by simpa [hj0, show j < 16 by omega] using this
        rw [hc, Bool.false_and]
      · obtain rfl : j = b := by omega
        rw [hk, Bool.and_false]

/-- **No byte left**: no bucket of the group holds the key. -/
theorem Bits.none {C E : Nat → Bool} {j0 : Nat} (h : Bits C E 0 j0) : ∀ j < 16, (C j && E j) = false :=
  fun j hj ↦ by
    rcases Nat.lt_or_ge j j0 with hj0 | hj0
    · exact h.miss j hj0
    · have := h.bits j
      rw [Nat.zero_testBit] at this
      have hc : C j = false := by simpa [hj0, hj] using this.symm
      rw [hc, Bool.false_and]

variable {t : RawTable K V} {hash : K → Nat} {m : K → Option V}

theorem Emp.special {pos : Nat} (h : Emp t pos) : t.firstSpecial pos ≠ none := fun h0 ↦ by
  obtain ⟨j, hj, he⟩ := h
  have := firstSpecial_none h0 j hj
  rw [he] at this
  exact absurd this (by decide)

/-! ## The slot -/

theorem SlotSt.init {h : Nat} : SlotSt t h 0 none := fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem SlotSt.keep {h n i : Nat} (hs : SlotSt t h n (some i)) : SlotSt t h (n + 1) (some i) := by
  obtain ⟨n0, hn, hr⟩ := hs
  exact ⟨n0, by omega, hr⟩

theorem SlotSt.none_next {h n : Nat} (hs : SlotSt t h n none) (h0 : t.firstSpecial (t.probeAt h n) = none) :
    SlotSt t h (n + 1) none := fun n' hn' ↦ by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn') with h | rfl
  · exact hs n' h
  · exact h0

theorem SlotSt.some_next {h n j : Nat} (hs : SlotSt t h n none)
    (h0 : t.firstSpecial (t.probeAt h n) = some j) :
    SlotSt t h (n + 1) (some ((t.probeAt h n + j) &&& t.mask)) := ⟨n, by omega, j, hs, h0, rfl⟩

theorem slotFrom_skip {h j : Nat} : ∀ (d s fuel : Nat), d < fuel →
    (∀ n', s ≤ n' → n' < s + d → t.firstSpecial (t.probeAt h n') = none) →
    t.firstSpecial (t.probeAt h (s + d)) = some j →
    t.slotFrom fuel (t.probeAt h s) (16 * s) = some ((t.probeAt h (s + d) + j) &&& t.mask)
  | _, _, 0, hd, _, _ => absurd hd (Nat.not_lt_zero _)
  | 0, s, fuel + 1, _, _, hj => by
    rw [Nat.add_zero] at hj
    simp only [slotFrom, hj, Nat.add_zero]
  | d + 1, s, fuel + 1, hd, hn, hj => by
    simp only [slotFrom, hn s le_rfl (by omega)]
    have := slotFrom_skip d (s + 1) fuel (by omega) (fun n' h1 h2 ↦ hn n' (by omega) (by omega))
      (by rw [show s + 1 + d = s + (d + 1) by omega]; exact hj)
    rw [show s + 1 + d = s + (d + 1) by omega, show 16 * (s + 1) = 16 * s + 16 by omega] at this
    exact this

/-- **The bucket remembered, fixed up, is `find_insert_slot`'s.** -/
theorem slot_found {h n i : Nat} (hs : SlotSt t h n (some i)) (hn : n ≤ t.mask + 1) :
    t.findInsertSlot h = some (t.fixup i) := by
  obtain ⟨n0, hn0, j, h1, h2, rfl⟩ := hs
  have := slotFrom_skip (t := t) (h := h) (j := j) n0 0 (t.mask + 1) (by omega)
    (fun n' _ h' ↦ h1 n' (by omega)) (by rw [Nat.zero_add]; exact h2)
  rw [Nat.zero_add] at this
  unfold findInsertSlot
  rw [show t.slotFrom (t.mask + 1) (h &&& t.mask) 0 = _ from this]
  rfl

/-! ## The key -/

theorem probe_none [DecidableEq K] {k : K} : ∀ (d s fuel : Nat),
    (∀ n', s ≤ n' → n' ≤ s + d → ∀ j < 16, t.hit hash k (t.probeAt (hash k) n') j = false) →
    (∀ n', s ≤ n' → n' < s + d → ¬Emp t (t.probeAt (hash k) n')) → Emp t (t.probeAt (hash k) (s + d)) →
    t.probe hash k fuel (t.probeAt (hash k) s) (16 * s) = none
  | _, _, 0, _, _, _ => rfl
  | d, s, fuel + 1, hm, hn, he => by
    have hf : (List.range 16).find? (t.hit hash k (t.probeAt (hash k) s)) = none :=
      ProverX64V3Clmul.Pool.Fixups.find?_range_none (hm s le_rfl (by omega))
    simp only [probe, hf]
    split
    · rfl
    · rename_i hany
      rcases d with _ | d
      · refine absurd ?_ hany
        obtain ⟨j, hj, hje⟩ := he
        exact List.any_eq_true.2 ⟨j, List.mem_range.2 hj, beq_iff_eq.2 hje⟩
      · have := probe_none d (s + 1) fuel (fun n' h1 h2 ↦ hm n' (by omega) (by omega))
          (fun n' h1 h2 ↦ hn n' (by omega) (by omega))
          (by rw [show s + 1 + d = s + (d + 1) by omega]; exact he)
        rw [show 16 * (s + 1) = 16 * s + 16 by omega] at this
        exact this

/-- **At an `EMPTY` byte the table does not hold the key.** -/
theorem find_none [DecidableEq K] (hr : t.Rep hash m) {k : K} (hh : hash k < 2 ^ 64) {n : Nat}
    (hs : Seen hash t k n) (hm : ∀ j < 16, t.hit hash k (t.probeAt (hash k) n) j = false)
    (he : Emp t (t.probeAt (hash k) n)) : m k = none := by
  have h0 : t.find hash k = none := by
    refine probe_none (t := t) (hash := hash) (k := k) n 0 (t.mask + 1) (fun n' _ h' ↦ ?_)
      (fun n' _ h' ↦ hs.noEmp n' (by omega)) (by rw [Nat.zero_add]; exact he)
    rcases Nat.lt_or_eq_of_le (show n' ≤ n by omega) with h | rfl
    · exact hs.miss n' h
    · exact hm
  cases hk : m k with
  | none => rfl
  | some v =>
    obtain ⟨i, hi, -⟩ := hr.find_of_mem hk hh
    rw [h0] at hi
    cases hi

/-- **A hit's bucket** is full and holds the key. -/
theorem hit_bucket [DecidableEq K] (hs : t.Shape) {k : K} (hh : hash k < 2 ^ 64) {pos j : Nat} (hp : pos ≤ t.mask)
    (hj : j < 16) (hc : t.ctrl (pos + j) = h2 (hash k)) : t.Full ((pos + j) &&& t.mask) := by
  have hlt : (t.ctrl (pos + j)).toNat < 0x80 := by rw [hc]; exact h2_lt hh
  unfold Full
  rw [← hs.ctrl_full hp hj hlt]
  exact hlt

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
