module

public import ProverAsm.Runtime.HashTableRehash

/-!
# hashbrown's `erase` and `retain`

- `RawTable.erase t i`: hashbrown's `erase(bucket i)`: the bucket's byte (and its mirror, as
  `set_ctrl` writes it) `EMPTY` when no group of 16 bytes holding it can be one of only full and
  `DELETED` bytes (the run of non-`EMPTY` bytes before it, `leading_zeros` of the group at
  `(i - 16) & mask`'s `EMPTY` mask, and from it, `trailing_zeros` of the group at `i`'s, together
  below 16), else `DELETED`; one item fewer, one more to grow into for `EMPTY`. The key and value
  stay.
- `Rep.erase`: erasing a full bucket removes its key from the map.
- `RawTable.retain t p`, `Rep.retain`: the full buckets in increasing order, each erased where `p`
  is false of its entry: the map filtered by `p`.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

namespace RawTable

variable {K V : Type}

/-- The first of the 16 bits `f` that is set, or 16: `trailing_zeros` of a 16-bit mask. -/
def firstOr16 (f : Nat → Bool) : Nat := ((List.range 16).find? f).getD 16

/-- The group before bucket `i`: `i.wrapping_sub(16) & mask`, modulo the buckets. -/
def beforeOf (mask i : Nat) : Nat := (i + 16 * mask) % (mask + 1)

/-- The run of non-`EMPTY` bytes ending the group before `i` (`leading_zeros` of its `EMPTY`
mask). -/
def runBefore (t : RawTable K V) (i : Nat) : Nat :=
  firstOr16 fun e ↦ t.ctrl (beforeOf t.mask i + (15 - e)) == ctrlEmpty

/-- The run of non-`EMPTY` bytes from `i` (`trailing_zeros` of the group at `i`'s `EMPTY` mask). -/
def runAfter (t : RawTable K V) (i : Nat) : Nat :=
  firstOr16 fun j ↦ t.ctrl (i + j) == ctrlEmpty

/-- Whether `erase` marks bucket `i` `DELETED`: the runs make a group of 16. -/
def eraseDel (t : RawTable K V) (i : Nat) : Bool := decide (16 ≤ t.runBefore i + t.runAfter i)

/-- The byte `erase` writes: `DELETED` or `EMPTY`. -/
def eraseCtrl (t : RawTable K V) (i : Nat) : UInt8 := if t.eraseDel i then ctrlDeleted else ctrlEmpty

/-- **hashbrown's `erase(bucket i)`.** -/
def erase (t : RawTable K V) (i : Nat) : RawTable K V :=
  { t with ctrl := (t.setCtrl i (t.eraseCtrl i)).ctrl, items := t.items - 1,
           growth := if t.eraseDel i then t.growth else t.growth + 1 }

/-- **`retain`**: the full buckets in increasing order, each erased where `p` is false of its
entry. -/
def retain (t : RawTable K V) (p : K → V → Bool) : RawTable K V :=
  t.fullList.foldl (fun t' i ↦ if p (t'.key i) (t'.val i) then t' else t'.erase i) t

/-! ## Facts -/

theorem le_firstOr16 {f : Nat → Bool} {r : Nat} (hr : r ≤ 16) (h : ∀ j < r, f j = false) :
    r ≤ firstOr16 f := by
  unfold firstOr16
  rcases hf : (List.range 16).find? f with _ | j
  · exact hr
  · simp only [Option.getD_some]
    by_contra hlt
    have := h j (by omega)
    rw [List.find?_some hf] at this
    cases this

@[simp] theorem erase_mask (t : RawTable K V) (i : Nat) : (t.erase i).mask = t.mask := rfl
@[simp] theorem erase_key (t : RawTable K V) (i : Nat) : (t.erase i).key = t.key := rfl
@[simp] theorem erase_val (t : RawTable K V) (i : Nat) : (t.erase i).val = t.val := rfl
@[simp] theorem erase_items (t : RawTable K V) (i : Nat) : (t.erase i).items = t.items - 1 := rfl

theorem erase_ctrl (t : RawTable K V) (i : Nat) :
    (t.erase i).ctrl = (t.setCtrl i (t.eraseCtrl i)).ctrl := rfl

variable {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

/-- **In the `EMPTY` case no group holding bucket `i` is all non-`EMPTY`**: a group at `p` (a
bucket) whose byte `j` is bucket `i` (or its mirror) has an `EMPTY` byte. -/
theorem Shape.group_has_empty (hs : t.Shape) {i p j : Nat} (hi : i ≤ t.mask) (hp : p ≤ t.mask)
    (hj : j < 16) (hx : p + j = i ∨ p + j = mirrorPos t.mask i) (hE : t.eraseDel i = false) :
    ∃ j' < 16, t.ctrl (p + j') = ctrlEmpty := by
  by_contra hno
  push Not at hno
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨b, hb⟩ := hs.pow2
    set B := t.mask + 1 with hB
    have hmod : (p + j) % B = i := by
      rcases hx with hx | hx
      · rw [hx, Nat.mod_eq_of_lt (by omega)]
      · have hmp := (hs.mirrorPos_eq hi).1 h16
        by_cases hi16 : 16 ≤ i
        · rw [hx, hmp.1 hi16, Nat.mod_eq_of_lt (by omega)]
        · rw [hx, hmp.2 (by omega), show t.mask + 1 + i = i + B * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hcg : ∀ x ≤ t.mask, ∀ d < 16, t.ctrl (x + d) = t.ctrl ((x + d) % B) := fun x hx d hd ↦ by
      rw [hs.ctrl_group h16 hx hd, hs.and_mask]
    -- The run after `i` covers the group's bytes from `j` on.
    have hafter : 16 - j ≤ t.runAfter i := le_firstOr16 (by omega) fun d hd ↦ by
      rw [hcg i hi d (by omega), beq_eq_false_iff_ne]
      have := hno (j + d) (by omega)
      rw [hcg p hp (j + d) (by omega)] at this
      have hm2 : (p + (j + d)) % B = (i + d) % B := by
        rw [← Nat.add_assoc, Nat.add_mod, hmod, Nat.add_mod i d B, Nat.mod_eq_of_lt (show i < B by omega)]
      rwa [hm2] at this
    -- The run before `i` covers the group's bytes below `j`.
    have hbefore : j ≤ t.runBefore i := le_firstOr16 (by omega) fun e he ↦ by
      have hbl : beforeOf t.mask i ≤ t.mask := by
        unfold beforeOf; have := Nat.mod_lt (i + 16 * t.mask) (show 0 < t.mask + 1 by omega); omega
      rw [hcg _ hbl (15 - e) (by omega), beq_eq_false_iff_ne]
      have := hno (j - (e + 1)) (by omega)
      rw [hcg p hp _ (by omega)] at this
      convert this using 2
      -- `(i - 16 + 15 - e) ≡ (p + j - (e + 1))` modulo `B`.
      obtain ⟨q, hq⟩ : ∃ q, p + j = i + B * q := ⟨(p + j) / B, by
        have := Nat.mod_add_div (p + j) B; omega⟩
      unfold beforeOf
      rw [Nat.mod_add_mod]
      generalize hQ : B * q = Q at hq
      have e1 : p + (j - (e + 1)) + B * 16 = (i + 16 * t.mask + (15 - e)) + Q := by omega
      have e2 : (p + (j - (e + 1))) % B = (p + (j - (e + 1)) + B * 16) % B :=
        (Nat.add_mul_mod_self_left _ _ _).symm
      rw [e2, e1]
      subst hQ
      rw [Nat.add_mul_mod_self_left]
    unfold eraseDel at hE
    simp only [decide_eq_false_iff_not] at hE
    omega
  · -- A small table: the byte after the buckets is `EMPTY`, in every group.
    have := hno (t.mask + 1 - p) (by omega)
    rw [show p + (t.mask + 1 - p) = t.mask + 1 by omega, hs.ctrl_pad (by omega)] at this
    exact this rfl

/-- **Erasing a full bucket removes its key.** -/
theorem Rep.erase [DecidableEq K] (hr : t.Rep hash m) {i : Nat} (hi : i ≤ t.mask)
    (hf : t.Full i) :
    (t.erase i).Rep hash (fun k ↦ if k = t.key i then none else m k) := by
  have hs := hr.shape
  set c := t.eraseCtrl i with hc
  have hc' : c = ctrlEmpty ∨ c = ctrlDeleted ∨ c.toNat < 0x80 := by
    rw [hc, eraseCtrl]; split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  have hcF : ¬ c.toNat < 0x80 := by
    rw [hc, eraseCtrl]; split
    · exact deleted_not_full
    · exact empty_not_full
  have hs1 := hs.setCtrl hi hc'
  have hse : (t.erase i).Shape := ⟨hs1.pow2, hs1.ctrlOk, hs1.mirror⟩
  have hctrl := erase_ctrl t i
  have hci : (t.erase i).ctrl i = c := by rw [hctrl]; exact setCtrl_self _ _ _
  have hco : ∀ b ≤ t.mask, b ≠ i → (t.erase i).ctrl b = t.ctrl b := fun b hb hne ↦ by
    rw [hctrl]; exact hs.setCtrl_other hi hb hne c
  have hfull : ∀ b ≤ t.mask, ((t.erase i).Full b ↔ b ≠ i ∧ t.Full b) := fun b hb ↦ by
    by_cases hbi : b = i
    · subst hbi; unfold Full; rw [hci]; simp [hcF]
    · unfold Full; rw [hco b hb hbi]; simp [hbi]
  have hkey : ∀ b ≤ t.mask, t.Full b → b ≠ i → t.key b ≠ t.key i := fun b hb hfb hne he ↦
    hne (hr.uniq b hb i hi hfb hf he)
  have hpa : ∀ h n, (t.erase i).probeAt h n = t.probeAt h n := probeAt_congr (erase_mask t i)
  -- Counts.
  have e1 := count_setCtrl hs hi c (fun x ↦ decide (x.toNat < 0x80))
  have e2 := count_setCtrl hs hi c (fun x ↦ x == ctrlDeleted)
  have hfi : (t.ctrl i).toNat < 0x80 := hf
  have hnd : (t.ctrl i == ctrlDeleted) = false := by
    rw [beq_eq_false_iff_ne]; intro he; rw [he] at hfi; exact deleted_not_full hfi
  simp only [decide_eq_true hfi, decide_eq_false hcF, hnd, Bool.false_eq_true, ↓reduceIte] at e1 e2
  have hgr := hr.growth
  have hit := hr.items
  refine ⟨hse.pow2, hr.small, fun h0 ↦ ?_, hse.ctrlOk, hse.mirror, fun b hb hfb ↦ ?_,
    fun b hb hfb ↦ ?_, fun b hb b' hb' h1 h2 he ↦ ?_, fun k v hk ↦ ?_, ?_, ?_⟩
  · -- The empty table has no full bucket.
    rw [erase_mask] at h0
    obtain ⟨-, -, hE⟩ := hr.empty h0
    have := hE i (by omega)
    unfold Full at hf; rw [this] at hf; exact absurd hf empty_not_full
  · rw [erase_mask] at hb
    obtain ⟨hne, hfb'⟩ := (hfull b hb).1 hfb
    simp only [erase_key, erase_val, hkey b hb hfb' hne, ↓reduceIte]
    exact hr.full b hb hfb'
  · rw [erase_mask] at hb
    obtain ⟨hne, hfb'⟩ := (hfull b hb).1 hfb
    rw [hco b hb hne, erase_key]
    exact hr.h2Ok b hb hfb'
  · rw [erase_mask] at hb hb'
    rw [erase_key] at he
    exact hr.uniq b hb b' hb' ((hfull b hb).1 h1).2 ((hfull b' hb').1 h2).2 he
  · -- A key the erase keeps: its bucket and the groups before it.
    by_cases hki : k = t.key i
    · simp [hki] at hk
    simp only [hki, ↓reduceIte] at hk
    obtain ⟨n, hn, j, hj, hfb, hkb, hbef⟩ := hr.reach k v hk
    set b := (t.probeAt (hash k) n + j) &&& t.mask
    have hb : b ≤ t.mask := Nat.and_le_right
    have hbi : b ≠ i := fun he ↦ hki (by rw [← hkb, he])
    simp only [erase_mask, hpa, erase_key]
    refine ⟨n, hn, j, hj, (hfull b hb).2 ⟨hbi, hfb⟩, hkb, fun n' hn' j' hj' he ↦ ?_⟩
    rw [hctrl] at he
    simp only [RawTable.setCtrl] at he
    split at he
    · rename_i hx
      -- The group `n'` holds bucket `i`: it was all non-`EMPTY`, so the erase was `DELETED`.
      by_cases hdel : t.eraseDel i
      · simp only [eraseCtrl, hdel, ↓reduceIte] at he
        exact absurd he (by decide)
      · obtain ⟨j'', hj'', he''⟩ := hs.group_has_empty hi (probeAt_le t _ n') hj' hx
          (Bool.eq_false_iff.2 hdel)
        exact hbef n' hn' j'' hj'' he''
    · exact hbef n' hn' j' hj' he
  · show t.items - 1 = (t.setCtrl i c).count none
    rw [hit, count_none_eq, count_none_eq]
    simp only [setCtrl_mask]
    omega
  · -- `growth_left` up by one for `EMPTY`.
    show (if t.eraseDel i then t.growth else t.growth + 1) + (t.items - 1) +
      (t.setCtrl i c).count (some ctrlDeleted) = capOf t.mask
    rw [count_none_eq] at hit
    rw [count_some_eq] at hgr ⊢
    simp only [setCtrl_mask]
    by_cases hdel : t.eraseDel i
    · have hcd : c = ctrlDeleted := by simp only [hc, eraseCtrl, hdel, ↓reduceIte]
      rw [hcd] at e2
      simp only [beq_self_eq_true, ↓reduceIte] at e2
      simp only [hdel, ↓reduceIte]
      rw [hcd]
      omega
    · have hce : c = ctrlEmpty := by simp only [hc, eraseCtrl, hdel, Bool.false_eq_true, ↓reduceIte]
      rw [hce] at e2
      simp only [show (ctrlEmpty == ctrlDeleted) = false by decide, Bool.false_eq_true,
        ↓reduceIte] at e2
      simp only [hdel, Bool.false_eq_true, ↓reduceIte]
      rw [hce]
      omega

/-! ## `retain` -/

/-- `retain`'s fold over buckets `l`, from a table holding `m`. -/
theorem Rep.foldErase [DecidableEq K] (p : K → V → Bool) :
    ∀ (l : List Nat) (t : RawTable K V) (m : K → Option V), t.Rep hash m → l.Nodup →
      (∀ i ∈ l, i ≤ t.mask ∧ t.Full i) →
      (l.foldl (fun t' i ↦ if p (t'.key i) (t'.val i) then t' else t'.erase i) t).Rep hash
        (fun k ↦ if ∃ i ∈ l, t.key i = k ∧ p k (t.val i) = false then none else m k) ∧
      (l.foldl (fun t' i ↦ if p (t'.key i) (t'.val i) then t' else t'.erase i) t).key = t.key ∧
      (l.foldl (fun t' i ↦ if p (t'.key i) (t'.val i) then t' else t'.erase i) t).val = t.val ∧
      (l.foldl (fun t' i ↦ if p (t'.key i) (t'.val i) then t' else t'.erase i) t).mask = t.mask
  | [], t, m, hr, _, _ => ⟨by simpa using hr, rfl, rfl, rfl⟩
  | i :: l, t, m, hr, hnd, hl => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hi, hfi⟩ := hl i (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    by_cases hp : p (t.key i) (t.val i) = true
    · simp only [hp, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := Rep.foldErase p l t m hr hnd.2 fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)
      refine ⟨?_, h2, h3, h4⟩
      convert h1 using 2 with k
      congr 1
      apply propext
      constructor
      · rintro ⟨j, hj, h1', h2'⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [← h1'] at h2'; rw [hp] at h2'; cases h2'
        · exact ⟨j, hj, h1', h2'⟩
      · rintro ⟨j, hj, h1', h2'⟩; exact ⟨j, List.mem_cons_of_mem _ hj, h1', h2'⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hr1 := hr.erase hi hfi
      have hl1 : ∀ j ∈ l, j ≤ (t.erase i).mask ∧ (t.erase i).Full j := fun j hj ↦ by
        obtain ⟨a, b⟩ := hl j (List.mem_cons_of_mem _ hj)
        have hne : j ≠ i := fun he ↦ hnd.1 (he ▸ hj)
        refine ⟨by rw [erase_mask]; exact a, ?_⟩
        unfold Full
        rw [erase_ctrl, hr.shape.setCtrl_other hi a hne]
        exact b
      obtain ⟨h1, h2, h3, h4⟩ := Rep.foldErase p l _ _ hr1 hnd.2 hl1
      rw [erase_key] at h2 h1
      rw [erase_val] at h3 h1
      rw [erase_mask] at h4
      refine ⟨?_, h2, h3, h4⟩
      convert h1 using 2 with k
      by_cases hk : k = t.key i
      · subst hk
        have : ∃ j ∈ i :: l, t.key j = t.key i ∧ p (t.key i) (t.val j) = false :=
          ⟨i, List.mem_cons_self .., rfl, Bool.eq_false_iff.2 hp⟩
        simp only [this, ↓reduceIte]
        split <;> rfl
      · simp only [hk, ↓reduceIte]
        congr 1
        apply propext
        constructor
        · rintro ⟨j, hj, h1', h2'⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · exact absurd h1'.symm hk
          · exact ⟨j, hj, h1', h2'⟩
        · rintro ⟨j, hj, h1', h2'⟩; exact ⟨j, List.mem_cons_of_mem _ hj, h1', h2'⟩

/-- **`retain` filters the map.** -/
theorem Rep.retain [DecidableEq K] (hr : t.Rep hash m) (p : K → V → Bool) :
    (t.retain p).Rep hash (fun k ↦ (m k).filter (p k)) := by
  have hl : ∀ i ∈ t.fullList, i ≤ t.mask ∧ t.Full i := fun i hi ↦ by
    simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨by omega, hi.2⟩
  obtain ⟨h1, -⟩ := Rep.foldErase p t.fullList t m hr (List.nodup_range.filter _) hl
  unfold RawTable.retain
  convert h1 using 2 with k
  rcases hm : m k with _ | v
  · simp only [Option.filter_none]
    split <;> rfl
  · obtain ⟨n, -, j, -, hf, hkey, -⟩ := hr.reach k v hm
    set b := (t.probeAt (hash k) n + j) &&& t.mask
    have hb : b ≤ t.mask := Nat.and_le_right
    have hval : t.val b = v := by
      have := hr.full b hb hf; rw [hkey, hm] at this; exact (Option.some.inj this).symm
    have hiff : (∃ i ∈ t.fullList, t.key i = k ∧ p k (t.val i) = false) ↔ p k v = false := by
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        obtain ⟨hi', hfi⟩ := hl i hi
        have := hr.full i hi' hfi
        rw [h1, hm] at this
        rw [Option.some.inj this]; exact h2
      · intro h
        refine ⟨b, ?_, hkey, by rw [hval]; exact h⟩
        simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, hf⟩
    by_cases hpv : p k v = true
    · have : ¬ ∃ i ∈ t.fullList, t.key i = k ∧ p k (t.val i) = false := by
        rw [hiff, hpv]; decide
      simp [Option.filter, hpv, this]
    · have : ∃ i ∈ t.fullList, t.key i = k ∧ p k (t.val i) = false :=
        hiff.2 (Bool.eq_false_iff.2 hpv)
      simp [Option.filter, hpv, this]

end RawTable

end

end ProverAsm.Runtime.HashTable
