module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainModel

/-!
# The segment worker: the `retain` loops' iterator, in the model

What the loops' steps use about `retainTo` and the full buckets' list, apart from the machine:

- `fullList_sorted`, `get_filter_lt`, `take_filter_lt`, `filter_lt_succ`: the full buckets in
  increasing order; the `v`-th is the one with `v` full buckets below it;
- `retainTo_zero`, `retainTo_succ`, `retainTo_rep`: `retain` after `v` full buckets, one more, and
  that it still represents a map, its keys, values and mask `t0`'s;
- `retainTo_ctrl`: a bucket not yet visited keeps `t0`'s control byte;
- `retainTo_items_pos`: a table with a full bucket left to visit has an item;
- `retCells_keep`, `retCells_copy`: the own cells after one more bucket.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash low)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun

public section

/-! ## Sorted lists -/

section
variable {L : List Nat}

/-- **The element of a sorted list with `v` elements below it is its `v`-th.** -/
theorem get_filter_lt (hs : L.Pairwise (· < ·)) {i : Nat} (hi : i ∈ L) :
    L[(L.filter (· < i)).length]? = some i := by
  induction L with
  | nil => cases hi
  | cons a L ih =>
    rw [List.pairwise_cons] at hs
    rcases Nat.lt_trichotomy a i with h | rfl | h
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons,
        List.getElem?_cons_succ]
      exact ih hs.2 ((List.mem_cons.mp hi).resolve_left (by omega))
    · rw [List.filter_cons_of_neg (by simp), List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simpa using Nat.le_of_lt (hs.1 x hx)]
      rfl
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact absurd (hs.1 i hi) (by omega)

/-- **The first elements of a sorted list, as many as are below `x`, are those below `x`.** -/
theorem take_filter_lt (hs : L.Pairwise (· < ·)) (x : Nat) :
    L.take (L.filter (· < x)).length = L.filter (· < x) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : a < x
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons,
        ih hs.2]
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_eq_nil_iff.mpr fun y hy ↦ by
        have := hs.1 y hy; simp only [decide_eq_true_eq]; omega]
      rfl

/-- **No element in `[a, b)`**: as many elements below `b` as below `a`. -/
theorem filter_lt_eq {a b : Nat} (hab : a ≤ b) (h : ∀ x ∈ L, ¬(a ≤ x ∧ x < b)) :
    L.filter (· < b) = L.filter (· < a) :=
  List.filter_congr fun x hx ↦ by
    have := h x hx
    by_cases hxa : x < a
    · simp [hxa, Nat.lt_of_lt_of_le hxa hab]
    · simp only [hxa, decide_false, decide_eq_false_iff_not]; omega

/-- **One more element below `i + 1`**, `i` in the list. -/
theorem filter_lt_succ {i : Nat} (hi : i ∈ L) (hnd : L.Nodup) :
    (L.filter (· < i + 1)).length = (L.filter (· < i)).length + 1 := by
  induction L with
  | nil => cases hi
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp),
        List.length_cons]
      congr 1
      exact congrArg List.length (List.filter_congr fun x hx ↦ by
        have : x ≠ i := fun h ↦ hnd.1 (h ▸ hx)
        simp only [decide_eq_decide]
        omega)
    · have ih' := ih hi' hnd.2
      by_cases ha : a < i
      · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simpa using ha),
          List.length_cons, List.length_cons, ih']
      · have hai : a ≠ i := fun h ↦ hnd.1 (h ▸ hi')
        rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simpa using ha),
          ih']

end

/-! ## The full buckets -/

variable {t0 : RawTable Nat Cell}

/-- The full buckets in increasing order. -/
theorem fullList_sorted : t0.fullList.Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := t0.mask + 1)).filter _

theorem fullList_nodup : t0.fullList.Nodup := (List.nodup_range).filter _

/-- **The `v`-th full bucket**: the full bucket `i` with `v` full buckets below it. -/
theorem fullList_get {v i : Nat} (hv : v = (t0.fullList.filter (· < i)).length) (hi : i ≤ t0.mask)
    (hf : t0.Full i) : t0.fullList[v]? = some i := by
  rw [hv]
  exact get_filter_lt fullList_sorted (mem_fullList hi hf)

/-! ## `retainTo` -/

theorem retainTo_zero (t0 : RawTable Nat Cell) : retainTo t0 0 = t0 := rfl

/-- **`retain` after one more full bucket.** -/
theorem retainTo_succ {v i : Nat} (h : t0.fullList[v]? = some i) :
    retainTo t0 (v + 1) = retainStep (retainTo t0 v) i := by
  unfold retainTo
  rw [List.take_add_one, h, Option.toList_some, List.foldl_append]
  rfl

/-- `retainTo`'s fold is `Rep.foldErase`'s, `keepSeed` its predicate. -/
private theorem retainTo_fold (v : Nat) :
    retainTo t0 v = (t0.fullList.take v).foldl
      (fun t' i ↦ if keepSeed (t'.key i) (t'.val i) then t' else t'.erase i) t0 := rfl

private theorem take_full {v : Nat} :
    ∀ i ∈ t0.fullList.take v, i ≤ t0.mask ∧ t0.Full i := fun _ hi ↦
  of_mem_fullList (List.mem_of_mem_take hi)

/-- **`retainTo` still represents a map**; its keys, values and mask are `t0`'s. -/
theorem retainTo_rep {m : Nat → Option Cell} (hr : t0.Rep foldHash m) (v : Nat) :
    (∃ m', (retainTo t0 v).Rep foldHash m') ∧ (retainTo t0 v).key = t0.key ∧
      (retainTo t0 v).val = t0.val ∧ (retainTo t0 v).mask = t0.mask := by
  obtain ⟨h1, h2, h3, h4⟩ := RawTable.Rep.foldErase keepSeed (t0.fullList.take v) t0 m hr
    (fullList_nodup.sublist (List.take_sublist _ _)) take_full
  rw [← retainTo_fold] at h1 h2 h3 h4
  exact ⟨⟨_, h1⟩, h2, h3, h4⟩

/-- The fold over `l` keeps the control byte of a bucket not in `l`. -/
private theorem fold_ctrl :
    ∀ (l : List Nat) (t : RawTable Nat Cell) (m : Nat → Option Cell), t.Rep foldHash m →
      l.Nodup → (∀ i ∈ l, i ≤ t.mask ∧ t.Full i) → ∀ j ≤ t.mask, j ∉ l →
      (l.foldl (fun t' i ↦ if keepSeed (t'.key i) (t'.val i) then t' else t'.erase i) t).ctrl j =
        t.ctrl j
  | [], _, _, _, _, _, _, _, _ => rfl
  | i :: l, t, m, hr, hnd, hl, j, hj, hjl => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hi, hfi⟩ := hl i (List.mem_cons_self ..)
    have hji : j ≠ i := fun h ↦ hjl (h ▸ List.mem_cons_self ..)
    have hjl' : j ∉ l := fun h ↦ hjl (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    by_cases hp : keepSeed (t.key i) (t.val i) = true
    · simp only [hp, ↓reduceIte]
      exact fold_ctrl l t m hr hnd.2 (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) j hj hjl'
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hr1 := hr.erase hi hfi
      have hl1 : ∀ x ∈ l, x ≤ (t.erase i).mask ∧ (t.erase i).Full x := fun x hx ↦ by
        obtain ⟨a, b⟩ := hl x (List.mem_cons_of_mem _ hx)
        have hne : x ≠ i := fun he ↦ hnd.1 (he ▸ hx)
        refine ⟨a, ?_⟩
        unfold RawTable.Full
        rw [RawTable.erase_ctrl, hr.shape.setCtrl_other hi a hne]
        exact b
      rw [fold_ctrl l _ _ hr1 hnd.2 hl1 j hj hjl', RawTable.erase_ctrl,
        hr.shape.setCtrl_other hi hj hji]

/-- **A bucket not yet visited keeps `t0`'s control byte.** -/
theorem retainTo_ctrl {m : Nat → Option Cell} (hr : t0.Rep foldHash m) {v j : Nat}
    (hj : j ≤ t0.mask) (hn : j ∉ t0.fullList.take v) : (retainTo t0 v).ctrl j = t0.ctrl j := by
  rw [retainTo_fold]
  exact fold_ctrl _ t0 m hr (fullList_nodup.sublist (List.take_sublist _ _)) take_full j hj hn

/-- The full buckets visited, those below `x`, are none from `x` on. -/
theorem not_mem_take {v x j : Nat} (hv : v = (t0.fullList.filter (· < x)).length) (hj : x ≤ j) :
    j ∉ t0.fullList.take v := by
  rw [hv, take_filter_lt fullList_sorted, List.mem_filter]
  simp only [decide_eq_true_eq, not_and, Nat.not_lt]
  exact fun _ ↦ hj

/-- The `v`-th element of a list without duplicates is not among its first `v`. -/
theorem not_mem_take_get {L : List Nat} (hnd : L.Nodup) {v i : Nat} (h : L[v]? = some i) :
    i ∉ L.take v := fun ht ↦ by
  have hd : i ∈ L.drop v := List.mem_of_getElem? (l := L.drop v) (i := 0) (by rw [List.getElem?_drop, Nat.add_zero]; exact h)
  rw [← List.take_append_drop v L, List.nodup_append] at hnd
  exact hnd.2.2 i ht i hd rfl

/-- **The `v`-th full bucket is still full** after `v` buckets. -/
theorem retainTo_fullAt {m : Nat → Option Cell} (hr : t0.Rep foldHash m) {v i : Nat}
    (h : t0.fullList[v]? = some i) : i ≤ t0.mask ∧ (retainTo t0 v).Full i := by
  have hm : i ∈ t0.fullList := List.mem_of_getElem? h
  obtain ⟨hi, hf⟩ := of_mem_fullList hm
  refine ⟨hi, ?_⟩
  unfold RawTable.Full
  rw [retainTo_ctrl hr hi fun ht ↦ ?_]
  · exact hf
  · exact not_mem_take_get fullList_nodup h ht

/-- **A table with a full bucket left to visit has an item.** -/
theorem retainTo_items_pos {m : Nat → Option Cell} (hr : t0.Rep foldHash m) {v i : Nat}
    (h : t0.fullList[v]? = some i) : 0 < (retainTo t0 v).items := by
  obtain ⟨⟨m', hr'⟩, -, -, hmask⟩ := retainTo_rep hr v
  obtain ⟨hi, hf⟩ := retainTo_fullAt hr h
  rw [items_eq hr']
  exact List.length_pos_of_mem (mem_fullList (by rw [hmask]; exact hi) hf)

/-! ## The own cells -/

section
variable {T : Type} {c : Call T} {cc : Nat}

/-- `retCells`' search after one more full bucket `i`. -/
private theorem find_succ {v i : Nat} (h : t0.fullList[v]? = some i) (p : Nat → Bool) :
    (t0.fullList.take (v + 1)).find? p = ((t0.fullList.take v).find? p).or ([i].find? p) := by
  rw [List.take_add_one, h, Option.toList_some, List.find?_append]

/-- **A bucket kept**, its seed below `LOW`: the own cells unchanged. -/
theorem retCells_keep {v i : Nat} (h : t0.fullList[v]? = some i) (hk : t0.key i < low) :
    retCells c cc t0 (v + 1) = retCells c cc t0 v := by
  funext k
  unfold retCells
  split
  · rfl
  rw [find_succ h]
  have : [i].find? (fun i ↦ t0.key i == k && decide (low ≤ k)) = none := by
    simp only [List.find?_cons, List.find?_nil]
    split
    · rename_i hh
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
      omega
    · rfl
  rw [this, Option.or_none]

/-- **A seed at or above `LOW` written**: its cell the seed's value, keys distinct. -/
theorem retCells_copy {m : Nat → Option Cell} (hr : t0.Rep foldHash m) {v i : Nat}
    (h : t0.fullList[v]? = some i) (hc : cc ≠ 0) (hk : low ≤ t0.key i) :
    retCells c cc t0 (v + 1) = Function.update (retCells c cc t0 v) (t0.key i) (t0.val i) := by
  funext k
  unfold retCells
  simp only [hc, ↓reduceIte]
  rw [find_succ h]
  by_cases hki : k = t0.key i
  · subst hki
    rw [Function.update_self]
    have hn : (t0.fullList.take v).find? (fun j ↦ t0.key j == t0.key i && decide (low ≤ t0.key i))
        = none := List.find?_eq_none.mpr fun j hj hjk ↦ by
      simp only [Bool.and_eq_true, beq_iff_eq] at hjk
      have hmi : i ∈ t0.fullList := List.mem_of_getElem? h
      obtain ⟨hil, hif⟩ := of_mem_fullList hmi
      obtain ⟨hjl, hjf⟩ := of_mem_fullList (List.mem_of_mem_take hj)
      have hji := hr.uniq j hjl i hil hjf hif hjk.1
      subst hji
      exact not_mem_take_get fullList_nodup h hj
    rw [hn, Option.none_or]
    simp [hk]
  · rw [Function.update_of_ne hki]
    have : [i].find? (fun j ↦ t0.key j == k && decide (low ≤ k)) = none := by
      simp only [List.find?_cons, List.find?_nil]
      split
      · rename_i hh
        simp only [Bool.and_eq_true, beq_iff_eq] at hh
        exact absurd hh.1.symm hki
      · rfl
    rw [this, Option.or_none]

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
