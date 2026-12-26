module

public import ProverAsm.Runtime.X64.Topology.HashSet.Contract

/-!
# The hash set as `reserve_rehash` fills it

Facts on a `SetTab` that use no hash: only its buckets' control bytes and strings count.

- `SetOk.exists_empty`: a table that only inserts have filled has an `EMPTY` bucket, so every probe ends.
- `put`: a bucket that is not full gets a string and a full byte. `put_shape`, `put_strs`, `put_noDel`: the shape stays,
  the strings are the old ones and the new one, and no byte becomes `DELETED`.
- `fresh`: the table of `EMPTY` bytes.
- `Filled`: the new table while the loop fills it, and `Filled.setOk` its end.
- `rest`: the full buckets from one on, the ones the loop still has to move.
-/

namespace ProverAsm.Runtime.Topo

open ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable

@[expose] public section

/-- Bucket `i` given the string `k`, its control byte `c`. -/
def put (t : SetTab) (i : Nat) (k : Str) (c : UInt8) : SetTab :=
  { t.setCtrl i c with key := fun j ↦ if j = i then k else t.key j }

/-- The table of `mask + 1` `EMPTY` buckets. -/
def fresh (mask : Nat) : SetTab where
  mask := mask
  items := 0
  growth := capOf mask
  ctrl _ := ctrlEmpty
  key _ := ⟨0, 0, 0⟩
  val _ := ()

/-- **The new table while the loop fills it**, with the strings `l`: its counts are not kept yet. -/
structure Filled (mask : Nat) (t : SetTab) (l : List Str) : Prop where
  mask_eq : t.mask = mask
  shape : t.Shape
  noDel : ∀ i ≤ t.mask, t.ctrl i ≠ ctrlDeleted
  strs : (setStrs t).Perm l

/-- The full buckets from `n` on, in order. -/
def rest (t : SetTab) (n : Nat) : List Nat := t.fullList.filter fun i ↦ decide (n ≤ i)

end

public section

variable {t : SetTab} {i n : Nat} {k : Str} {c : UInt8}

/-! ## An empty bucket -/

/-- A table with fewer full buckets than buckets has an `EMPTY` one, if none is `DELETED`. -/
theorem empty_of_count (hs : t.Shape) (hd : ∀ i ≤ t.mask, t.ctrl i ≠ ctrlDeleted) (h : t.count none < t.mask + 1) :
    ∃ i ≤ t.mask, t.ctrl i = ctrlEmpty := by
  have hlt : t.count none < (List.range (t.mask + 1)).length := by rw [List.length_range]; exact h
  unfold count at hlt
  obtain ⟨e, he, hne⟩ := List.length_filter_lt_length_iff_exists.1 hlt
  have hem : e ≤ t.mask := Nat.le_of_lt_succ (List.mem_range.1 he)
  refine ⟨e, hem, ?_⟩
  rcases hs.ctrlOk e hem with h' | h' | h'
  · exact h'
  · exact absurd h' (hd e hem)
  · exact absurd (by simp [h']) hne

/-- **A table that only inserts have filled has an `EMPTY` bucket.** -/
theorem SetOk.exists_empty (h : SetOk t) : ∃ i ≤ t.mask, t.ctrl i = ctrlEmpty := by
  refine empty_of_count h.shape h.noDel ?_
  have h1 := h.growth
  have h2 := capOf_lt t.mask
  rw [← h.items]
  omega

theorem not_full_of_empty (h : t.ctrl i = ctrlEmpty) : ¬ t.Full i := by
  rw [RawTable.Full, h]
  exact empty_not_full

/-! ## Setting a bucket -/

/-- **One more element passes a filter**: the mapped list gets its image, up to a permutation. -/
theorem filter_map_insert {α β : Type} {p p' : α → Bool} {f f' : α → β} {i : α} {b : β} (hp : p i = false)
    (hp' : p' i = true) (hf : f' i = b) (ho : ∀ j, j ≠ i → p' j = p j ∧ f' j = f j) :
    ∀ l : List α, l.Nodup → i ∈ l → ((l.filter p').map f').Perm (b :: (l.filter p).map f)
  | [], _, h => nomatch h
  | a :: l, hn, h => by
    obtain ⟨hal, hn⟩ := List.nodup_cons.mp hn
    by_cases ha : a = i
    · subst ha
      have h1 : l.filter p' = l.filter p := List.filter_congr fun j hj ↦ (ho j fun h ↦ hal (h ▸ hj)).1
      have h2 : (l.filter p).map f' = (l.filter p).map f := List.map_congr_left fun j hj ↦
        (ho j fun h ↦ hal (h ▸ (List.mem_filter.mp hj).1)).2
      rw [List.filter_cons_of_pos hp', List.filter_cons_of_neg (by rw [hp]; decide), List.map_cons, hf, h1, h2]
    · have ih := filter_map_insert hp hp' hf ho l hn ((List.mem_cons.mp h).resolve_left fun h ↦ ha h.symm)
      obtain ⟨h1, h2⟩ := ho a ha
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos (h1.trans hpa), List.filter_cons_of_pos hpa, List.map_cons, List.map_cons, h2]
        exact (ih.cons _).trans (.swap _ _ _)
      · rw [List.filter_cons_of_neg (by rw [h1]; exact hpa), List.filter_cons_of_neg hpa]
        exact ih

theorem put_shape (hs : t.Shape) (hi : i ≤ t.mask) (hc : c.toNat < 0x80) : (put t i k c).Shape :=
  have h := hs.setCtrl hi (.inr (.inr hc))
  ⟨h.pow2, h.ctrlOk, h.mirror⟩

/-- **The strings after a bucket is set.** -/
theorem put_strs (hs : t.Shape) (hi : i ≤ t.mask) (hn : ¬ t.Full i) (hc : c.toNat < 0x80) :
    (setStrs (put t i k c)).Perm (k :: setStrs t) := by
  have key : ∀ j, (put t i k c).key j = if j = i then k else t.key j := fun _ ↦ rfl
  have hcs : (put t i k c).ctrl i = c := setCtrl_self t i c
  have hfull : ∀ j, j ≠ i → j ≤ t.mask → (put t i k c).ctrl j = t.ctrl j := fun j hj hjm ↦
    hs.setCtrl_other hi hjm hj c
  -- `fullList`'s test, only looked at below `mask + 1`.
  have h := filter_map_insert (p := fun j ↦ decide (j ≤ t.mask ∧ t.Full j))
    (p' := fun j ↦ decide (j ≤ t.mask ∧ (put t i k c).Full j)) (f := t.key) (f' := (put t i k c).key) (i := i) (b := k)
    (decide_eq_false fun h ↦ hn h.2) (decide_eq_true ⟨hi, by rw [RawTable.Full, hcs]; exact hc⟩)
    ((key i).trans (by rw [ite_eq_left rfl])) (fun j hj ↦ ⟨by
      by_cases hjm : j ≤ t.mask
      · simp only [RawTable.Full, hfull j hj hjm]
      · simp only [hjm, false_and], (key j).trans (by rw [ite_eq_right hj])⟩) (List.range (t.mask + 1))
    List.nodup_range (List.mem_range.mpr (by omega))
  have e : ∀ u : SetTab, u.mask = t.mask → u.fullList =
      (List.range (t.mask + 1)).filter fun j ↦ decide (j ≤ t.mask ∧ u.Full j) := fun u hu ↦ by
    unfold fullList
    rw [hu]
    refine List.filter_congr fun j hj ↦ ?_
    have hjm : j ≤ t.mask := Nat.le_of_lt_succ (List.mem_range.mp hj)
    simp only [hjm, true_and]
  unfold setStrs
  rw [e (put t i k c) rfl, e t rfl]
  exact h

theorem put_noDel (hs : t.Shape) (hd : ∀ i ≤ t.mask, t.ctrl i ≠ ctrlDeleted) (hi : i ≤ t.mask) (hc : c.toNat < 0x80) :
    ∀ j ≤ (put t i k c).mask, (put t i k c).ctrl j ≠ ctrlDeleted := fun j hj ↦ by
  have hj : j ≤ t.mask := hj
  by_cases h : j = i
  · subst h
    rw [show (put t j k c).ctrl j = c from setCtrl_self t j c]
    exact fun h ↦ deleted_not_full (h ▸ hc)
  · rw [show (put t i k c).ctrl j = t.ctrl j from hs.setCtrl_other hi hj h c]
    exact hd j hj

/-! ## The table while it is filled -/

theorem fresh_shape {mask : Nat} (hp : ∃ n, mask + 1 = 2 ^ n) (hs : mask = 0 ∨ 3 ≤ mask) : (fresh mask).Shape :=
  (rep_fresh (hash := fun _ ↦ 0) (t := fresh mask) hp hs rfl rfl fun _ _ ↦ rfl).shape

theorem Filled.fresh {mask : Nat} (hp : ∃ n, mask + 1 = 2 ^ n) (hs : mask = 0 ∨ 3 ≤ mask) :
    Filled mask (fresh mask) [] where
  mask_eq := rfl
  shape := fresh_shape hp hs
  noDel _ _ := show ctrlEmpty ≠ ctrlDeleted by decide
  strs := by
    have h : (Topo.fresh mask).fullList = [] := List.filter_eq_nil_iff.mpr fun j _ h ↦
      empty_not_full (of_decide_eq_true h)
    rw [setStrs, h]
    exact .refl _

theorem count_none_length (t : SetTab) : t.count none = (setStrs t).length := by
  rw [setStrs, List.length_map]
  rfl

theorem Filled.count {mask : Nat} {l : List Str} (h : Filled mask t l) : t.count none = l.length :=
  (count_none_length t).trans h.strs.length_eq

/-- There is a bucket for one more string. -/
theorem Filled.exists_empty {mask : Nat} {l : List Str} (h : Filled mask t l) (hl : l.length < mask + 1) :
    ∃ i ≤ t.mask, t.ctrl i = ctrlEmpty :=
  empty_of_count h.shape h.noDel (by rw [h.count, h.mask_eq]; exact hl)

/-- **One more string.** -/
theorem Filled.put {mask : Nat} {l : List Str} (h : Filled mask t l) (hi : i ≤ mask) (hn : ¬ t.Full i)
    (hc : c.toNat < 0x80) : Filled mask (put t i k c) (k :: l) :=
  have hi' : i ≤ t.mask := h.mask_eq ▸ hi
  ⟨h.mask_eq, put_shape h.shape hi' hc, put_noDel h.shape h.noDel hi' hc,
    (put_strs h.shape hi' hn hc).trans (h.strs.cons k)⟩

/-- **The end**: the counts the code writes make it a table again. -/
theorem Filled.setOk {mask : Nat} {l : List Str} (h : Filled mask t l) (hm : 3 ≤ mask) (hl : l.length ≤ capOf mask) :
    SetOk { t with items := l.length, growth := capOf mask - l.length } where
  shape := ⟨h.shape.pow2, h.shape.ctrlOk, h.shape.mirror⟩
  small := .inr (show 3 ≤ t.mask by rw [h.mask_eq]; exact hm)
  noDel := h.noDel
  items := h.count.symm
  growth := by
    show capOf mask - l.length + l.length = capOf t.mask
    rw [h.mask_eq]
    omega

/-! ## The buckets still to move -/

theorem mem_rest {j : Nat} : j ∈ rest t n ↔ j ≤ t.mask ∧ t.Full j ∧ n ≤ j := by
  simp only [rest, fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem rest_zero : rest t 0 = t.fullList := List.filter_eq_self.mpr fun _ _ ↦ decide_eq_true (Nat.zero_le _)

/-- A filter of consecutive numbers from a bound on, by its first element. -/
theorem filter_range_next {p : Nat → Bool} {i : Nat} (hi : p i = true) : ∀ N, i < N →
    (List.range N).filter (fun j ↦ p j && decide (i ≤ j)) =
      i :: (List.range N).filter fun j ↦ p j && decide (i + 1 ≤ j)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    rw [List.range_succ, List.filter_append, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [filter_range_next hi N h, List.cons_append]
      have : ([N].filter fun j ↦ p j && decide (i ≤ j)) = [N].filter fun j ↦ p j && decide (i + 1 ≤ j) :=
        List.filter_congr fun j hj ↦ by
          rw [List.mem_singleton] at hj
          subst hj
          simp only [show i ≤ j by omega, show i + 1 ≤ j by omega]
      rw [this]
    · have h1 : (List.range i).filter (fun j ↦ p j && decide (i ≤ j)) = [] := List.filter_eq_nil_iff.mpr fun j hj ↦ by
        have := List.mem_range.mp hj
        simp [show ¬ i ≤ j by omega]
      have h2 : (List.range i).filter (fun j ↦ p j && decide (i + 1 ≤ j)) = [] :=
        List.filter_eq_nil_iff.mpr fun j hj ↦ by
          have := List.mem_range.mp hj
          simp [show ¬ i + 1 ≤ j by omega]
      rw [h1, h2]
      simp [hi]

theorem rest_eq (t : SetTab) (n : Nat) :
    rest t n = (List.range (t.mask + 1)).filter fun j ↦ decide (t.Full j) && decide (n ≤ j) := by
  unfold rest fullList
  rw [List.filter_filter]
  exact List.filter_congr fun _ _ ↦ Bool.and_comm _ _

/-- **The next full bucket.** -/
theorem rest_cons (hi : i ≤ t.mask) (hf : t.Full i) (hni : n ≤ i) (hb : ∀ j, n ≤ j → j < i → ¬ t.Full j) :
    rest t n = i :: rest t (i + 1) := by
  have h1 : rest t n = rest t i := by
    rw [rest_eq, rest_eq]
    refine List.filter_congr fun j _ ↦ ?_
    by_cases hj : t.Full j
    · have : n ≤ j ↔ i ≤ j :=
        ⟨fun h ↦ Nat.le_of_not_lt fun h' ↦ hb j h h' hj, fun h ↦ Nat.le_trans hni h⟩
      simp only [this]
    · simp only [hj, decide_false, Bool.false_and]
  rw [h1, rest_eq, rest_eq]
  exact filter_range_next (p := fun j ↦ decide (t.Full j)) (decide_eq_true hf) _ (by omega)

/-- With a full bucket left, one is in the group at `n` or after it. -/
theorem rest_step {m : Nat} (hnm : n ≤ m) (hb : ∀ j, n ≤ j → j < m → ¬ t.Full j) : rest t n = rest t m := by
  rw [rest_eq, rest_eq]
  refine List.filter_congr fun j _ ↦ ?_
  by_cases hj : t.Full j
  · have : n ≤ j ↔ m ≤ j :=
      ⟨fun h ↦ Nat.le_of_not_lt fun h' ↦ hb j h h' hj, fun h ↦ Nat.le_trans hnm h⟩
    simp only [this]
  · simp only [hj, decide_false, Bool.false_and]

end

end ProverAsm.Runtime.Topo
