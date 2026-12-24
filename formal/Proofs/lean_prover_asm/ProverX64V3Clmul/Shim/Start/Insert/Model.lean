module

public import ProverAsm.Model.HashTable.Insert

/-!
# The hint map's `insert`: the probe loop on the table model

What the machine's probe loop needs of `RawTable` (`ProverAsm.Model.HashTable`):

- `slotFrom_at`: the search's slot is the first special byte of the first group with one;
- `Rep.exists_empty`: a table holding a map with room to grow into has an `EMPTY` byte in a group of
  every probe sequence, within as many groups as buckets: the loop ends;
- `Rep.fixup_full`: a slot the search finds full (a small table) is replaced by the first special
  byte of the group at 0, which exists;
- `mirror_eq`: `((i - 16) & mask) + 16` is `mirrorPos`.
-/

namespace ProverAsm.Runtime.HashTable.RawTable

variable {K V : Type} {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

public section

/-- **The search's slot** from group `s`: the first special byte of group `n`, the groups from `s`
before it without one. -/
theorem slotFrom_at (t : RawTable K V) (h : Nat) {n j : Nat}
    (hn : t.firstSpecial (t.probeAt h n) = some j) :
    ∀ fuel s, s ≤ n → n < s + fuel →
      (∀ n', s ≤ n' → n' < n → t.firstSpecial (t.probeAt h n') = none) →
      t.slotFrom fuel (t.probeAt h s) (16 * s) = some ((t.probeAt h n + j) &&& t.mask)
  | 0, _, _, h2, _ => by omega
  | fuel + 1, s, h1, h2, hb => by
    simp only [slotFrom]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [hn]
    · rw [hb s le_rfl hlt]
      have := slotFrom_at t h hn fuel (s + 1) (by omega) (by omega)
        (fun n' h1' h2' ↦ hb n' (by omega) h2')
      rwa [show t.probeAt h (s + 1) = (t.probeAt h s + 16 * s + 16) &&& t.mask from rfl,
        show 16 * (s + 1) = 16 * s + 16 by omega] at this

/-- Two predicates that agree on a list filter it to lists of one length. -/
theorem filter_len_congr {l : List Nat} {p q : Nat → Bool} (h : ∀ i ∈ l, p i = q i) :
    (l.filter p).length = (l.filter q).length := by
  rw [List.filter_congr h]

/-- **A bucket is `EMPTY`** in a table holding a map with room to grow into. -/
theorem Rep.exists_empty_bucket (hr : t.Rep hash m) (hg : 1 ≤ t.growth) :
    ∃ e ≤ t.mask, t.ctrl e = ctrlEmpty := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hg' := hr.growth
  rw [hr.items] at hg'
  have hc := capOf_lt t.mask
  -- every bucket is full or `DELETED`: the two counts make up the buckets.
  have hsplit := List.length_eq_length_filter_add (l := List.range (t.mask + 1))
    (fun i ↦ decide (t.Full i))
  have hdel : ((List.range (t.mask + 1)).filter fun i ↦ !decide (t.Full i)).length =
      t.count (some ctrlDeleted) := by
    unfold count
    refine filter_len_congr fun i hi ↦ ?_
    have hi' : i ≤ t.mask := by have := List.mem_range.1 hi; omega
    show (!decide (t.Full i)) = (t.ctrl i == ctrlDeleted)
    rcases hr.ctrlOk i hi' with h | h | h
    · exact absurd h (hne i hi')
    · have : ¬ t.Full i := by unfold Full; rw [h]; decide
      rw [decide_eq_false this, h]
      rfl
    · have : t.ctrl i ≠ ctrlDeleted := fun he ↦ by unfold Full at h; rw [he] at h; exact absurd h (by decide)
      rw [decide_eq_true h, beq_eq_false_iff_ne.mpr this]
      rfl
  have hfull : ((List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i)).length = t.count none :=
    rfl
  rw [List.length_range, hfull, hdel] at hsplit
  omega

/-- **The probe sequence of `h` reaches an `EMPTY` byte** within as many groups as buckets. -/
theorem Rep.exists_empty (hr : t.Rep hash m) (hg : 1 ≤ t.growth) (h : Nat) :
    ∃ ne < t.mask + 1, ∃ j < 16, t.ctrl (t.probeAt h ne + j) = ctrlEmpty := by
  obtain ⟨b, hb⟩ := hr.pow2
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨e, he, hempty⟩ := hr.exists_empty_bucket hg
    obtain ⟨n, hn, j, hj, hij⟩ := probeAt_covers hb h16 h he
    refine ⟨n, by have := Nat.div_le_self (t.mask + 1) 16; omega, j, hj, ?_⟩
    rw [hr.shape.ctrl_group h16 (probeAt_le t h n) hj, hij, hempty]
  · have hp := probeAt_le t h 0
    refine ⟨0, by omega, t.mask + 1 - t.probeAt h 0, by omega, ?_⟩
    rw [show t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0) = t.mask + 1 by omega,
      hr.shape.ctrl_pad (by omega)]

/-- **A slot the search finds full** (a small table, through the trailing bytes): the group at 0
has a special byte, and `find_insert_slot` gives the first. -/
theorem Rep.fixup_full (hr : t.Rep hash m) {h i0 : Nat}
    (hs : t.slotFrom (t.mask + 1) (t.probeAt h 0) 0 = some i0) (hf : t.Full i0) :
    t.mask + 1 < 16 ∧ ∃ j0, t.firstSpecial 0 = some j0 ∧ t.findInsertSlot h = some j0 := by
  obtain ⟨n, -, -, j, hj, rfl, -⟩ := slotFrom_spec t h _ 0 _ (by simpa using hs)
  obtain ⟨hj16, hsp⟩ := firstSpecial_some hj
  have h16 : t.mask + 1 < 16 := by
    by_contra h16
    rw [hr.shape.ctrl_group (by omega) (probeAt_le t h n) hj16] at hsp
    unfold Full at hf
    omega
  obtain ⟨e, he, hne⟩ := hr.exists_not_full
  obtain ⟨j0, -, hj0⟩ := firstSpecial_isSome (pos := 0) (j := e) (by omega)
    (by rw [Nat.zero_add]; exact hr.shape.special he hne)
  refine ⟨h16, j0, hj0, ?_⟩
  unfold findInsertSlot
  rw [show h &&& t.mask = t.probeAt h 0 from rfl, hs]
  simp [fixup, hf, hj0]

/-- A slot the search finds not full is `find_insert_slot`'s. -/
theorem findInsertSlot_of_not_full {h i0 : Nat}
    (hs : t.slotFrom (t.mask + 1) (t.probeAt h 0) 0 = some i0) (hf : ¬ t.Full i0) :
    t.findInsertSlot h = some i0 := by
  unfold findInsertSlot
  rw [show h &&& t.mask = t.probeAt h 0 from rfl, hs]
  simp [fixup, hf]

/-- **The mirror's place**: `(i - 16) & mask`, the subtraction modulo `W` (a multiple of the
buckets, by at least 16), is `mirrorPos`'s less 16. -/
theorem mirror_mod {M i W : Nat} (hM : ∃ b, M + 1 = 2 ^ b) (hW : (M + 1) ∣ W) (hW16 : 16 * (M + 1) ≤ W) : (i + (W - 16)) % W &&& M = (i + 16 * M) % (M + 1) := by
  obtain ⟨b, hb⟩ := hM
  obtain ⟨Q, rfl⟩ := hW
  have hand : ∀ x, x &&& M = x % (M + 1) := fun x ↦ by
    have hM' : M = 2 ^ b - 1 := by omega
    rw [hM', Nat.and_two_pow_sub_one_eq_mod, Nat.sub_add_cancel Nat.one_le_two_pow]
  rw [hand, Nat.mod_mod_of_dvd _ (Dvd.intro Q rfl)]
  have hQ : 16 ≤ Q := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm]; exact hW16) (by omega)
  have h1 : (M + 1) * (Q - 16) = (M + 1) * Q - (M + 1) * 16 := Nat.mul_sub _ _ _
  have h2 : (M + 1) * 16 ≤ (M + 1) * Q := Nat.mul_le_mul_left _ hQ
  rw [show i + ((M + 1) * Q - 16) = (i + 16 * M) + (M + 1) * (Q - 16) by omega,
    Nat.add_mul_mod_self_left]

end

end ProverAsm.Runtime.HashTable.RawTable
