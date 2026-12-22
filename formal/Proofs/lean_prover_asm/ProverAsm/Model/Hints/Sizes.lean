module

public import ProverAsm.Model.Hints.Equiv
public import ProverAsm.Heavy

/-!
# The sizes of `GPow::new`'s and `GPow::dense`'s tables

`Index::insert` doubles the slots only past half full, so an index keeps at most `4` slots a key
plus `16` (`Index.WF.insert_sizes`). The coarse index gains a key a stride, the index one a `note`,
and every exponent it stores is below `MAX_INDEX` (`Index.insert_exps`),
so `GPow.new upto` has at most `upto / 64 + 1` strides and `16` slots in its index
(`GPow.new_sizes`), and `GPow.dense upto` at most `4` slots an exponent in its index
(`GPow.dense_sizes`): the baby table's blocks fit in memory.
-/

namespace ProverAsm.Model.Hints

open LeanVM LeanVM.Parameters

public section

/-- **`insert` counts one more key**, and keeps at most `4` slots a key plus `16`: it keeps the
slots, or doubles them when more than half would be full. -/
theorem Index.WF.insert_sizes {t : Index} (hwf : t.WF) (x : K) (k : Nat) :
    (t.insert x k).len = t.len + 1 ∧
      (t.slots.size ≤ 4 * t.len + 16 → (t.insert x k).slots.size ≤ 4 * (t.len + 1) + 16) := by
  have hsz : ∀ u : Index, (u.place x k).slots.size = u.slots.size := fun u ↦ by
    simp only [Index.place, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  have hlen : ∀ u : Index, (u.place x k).len = u.len + 1 := fun _ ↦ rfl
  by_cases hg : t.slots.size < 2 * (t.len + 1)
  · rw [Index.insert_of_grow hg]
    obtain ⟨-, h2, h3, -⟩ := hwf.regrow t.slots.size
    have hc : ((t.slots.toList.take t.slots.size).filter fun e ↦ e.1 != 0).length = t.len := by
      rw [List.take_of_length_le (by simp), ← List.countP_eq_length_filter, Array.countP_toList,
        hwf.len]
    exact ⟨by rw [hlen, h3, hc], fun _ ↦ by rw [hsz, h2]; omega⟩
  · rw [Index.insert_of_room (by omega)]
    exact ⟨hlen t, fun h ↦ by rw [hsz]; omega⟩

private theorem place_exps {B : Nat} {u : Index} (hu : ∀ e ∈ u.slots.toList, e.2 < B) (y : K)
    {j : Nat} (hj : j < B) : ∀ e ∈ (u.place y j).slots.toList, e.2 < B := by
  intro e he
  simp only [Index.place, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at he
  rcases List.mem_or_eq_of_mem_set he with he | rfl
  · exact hu e he
  · exact hj

/-- **`insert` keeps every exponent below `B`**, `k` too. -/
theorem Index.insert_exps {t : Index} {B : Nat} (h : ∀ e ∈ t.slots.toList, e.2 < B) (x : K)
    {k : Nat} (hk : k < B) : ∀ e ∈ (t.insert x k).slots.toList, e.2 < B := by
  have hfold : ∀ (l : List (K × Nat)), (∀ e ∈ l, e.2 < B) → ∀ acc : Index,
      (∀ e ∈ acc.slots.toList, e.2 < B) →
      ∀ e ∈ (l.foldl (fun t e ↦ t.place e.1 e.2) acc).slots.toList, e.2 < B := by
    intro l
    induction l with
    | nil => intro _ acc hacc; exact hacc
    | cons a l ih =>
      intro hl acc hacc
      rw [List.foldl_cons]
      exact ih (fun e he ↦ hl e (List.mem_cons_of_mem _ he)) _
        (place_exps hacc a.1 (hl a List.mem_cons_self))
  by_cases hg : t.slots.size < 2 * (t.len + 1)
  · rw [Index.insert_of_grow hg]
    refine place_exps ?_ x hk
    simp only [Index.regrow, Index.empty]
    refine hfold _ (fun e he ↦ h e (List.mem_of_mem_take (List.mem_filter.mp he).1)) _ ?_
    intro e he
    simp only [Array.toList_replicate, List.mem_replicate] at he
    rw [he.2]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  · rw [Index.insert_of_room (by omega)]
    exact place_exps h x hk

/-- A table's sizes: each index at most `4` slots a key plus `16`, the coarse index at most a key
a stride, and every exponent below `MAX_INDEX`. -/
private def Sized (t : GPow) : Prop :=
  t.index.slots.size ≤ 4 * t.index.len + 16 ∧ t.coarse.slots.size ≤ 4 * t.coarse.len + 16 ∧
    t.coarse.len ≤ t.strides.size ∧ (∀ e ∈ t.index.slots.toList, e.2 < maxIndex) ∧
    ∀ e ∈ t.coarse.slots.toList, e.2 < maxIndex

/-- `extendLoop`'s first step is `growTo` the first multiple of `64` not covered. -/
private theorem extendLoop_one (t : GPow) :
    GPow.extendLoop (g ^ 64) 1 t = t.growTo (64 * t.strides.size) := by
  unfold GPow.growTo GPow.extend
  rw [stride_eq, ite_eq_left (by omega),
    show 64 * t.strides.size / 64 + 1 - t.strides.size = 1 by omega]

private theorem sized_extendLoop :
    ∀ (n : Nat) (t : GPow), t.Inv → t.strides.size + n ≤ 2 ^ 24 → Sized t →
      Sized (GPow.extendLoop (g ^ 64) n t) ∧
        (GPow.extendLoop (g ^ 64) n t).strides.size = t.strides.size + n
  | 0, t, _, _, hs => by rw [GPow.extendLoop]; exact ⟨hs, rfl⟩
  | n + 1, t, ht, hn, hs => by
    have h1 := (ht.growTo (upto := 64 * t.strides.size) (by rw [maxIndex_eq]; omega)).1
    rw [← extendLoop_one, GPow.extendLoop, GPow.extendLoop] at h1
    rw [GPow.extendLoop]
    obtain ⟨hl, hc⟩ := ht.coarse_wf.insert_sizes (t.strides[t.strides.size - 1]! * g ^ 64)
      (t.strides.size * stride)
    obtain ⟨r1, r2⟩ := sized_extendLoop n _ h1 (by simp only [Array.size_push]; omega)
      ⟨hs.1, by dsimp only; rw [hl]; exact hc hs.2.1,
        by dsimp only; rw [hl, Array.size_push]; have := hs.2.2.1; omega, hs.2.2.2.1,
        Index.insert_exps hs.2.2.2.2 _ (by rw [maxIndex_eq, stride_eq]; omega)⟩
    refine ⟨r1, ?_⟩
    rw [r2, Array.size_push]
    omega

private theorem sized_growTo {t : GPow} (ht : t.Inv) {upto : Nat} (hup : upto < maxIndex)
    (hs : Sized t) : Sized (t.growTo upto) ∧
      (t.growTo upto).strides.size ≤ max t.strides.size (upto / 64 + 1) := by
  rw [maxIndex_eq] at hup
  unfold GPow.growTo GPow.extend
  rw [stride_eq]
  split_ifs with h
  · obtain ⟨r1, r2⟩ := sized_extendLoop (upto / 64 + 1 - t.strides.size) t ht (by omega) hs
    exact ⟨r1, by rw [r2]; omega⟩
  · exact ⟨hs, by omega⟩

private theorem sized_note {t : GPow} (ht : t.Inv) {k : Nat} (hk : k < maxIndex) (hs : Sized t) :
    Sized (t.note k) ∧ (t.note k).index.len ≤ t.index.len + 1 ∧
      (t.note k).strides.size ≤ max t.strides.size (k / 64 + 1) := by
  obtain ⟨g1, g2⟩ := sized_growTo ht hk hs
  obtain ⟨i1, -, -, i4⟩ := ht.growTo hk
  rw [GPow.note.eq_1]
  split_ifs
  · obtain ⟨hl, hc⟩ := i1.index_wf.insert_sizes ((t.growTo k).pow k) k
    exact ⟨⟨by dsimp only; rw [hl]; exact hc g1.1, g1.2.1, g1.2.2.1,
        Index.insert_exps g1.2.2.2.1 _ hk, g1.2.2.2.2⟩, by dsimp only; rw [hl, i4], g2⟩
  · exact ⟨g1, by rw [i4]; omega, g2⟩

private theorem sized_foldl {upto : Nat} (hup : upto < maxIndex) :
    ∀ (l : List Nat) (t : GPow), t.Inv → (∀ k ∈ l, k ≤ upto) → Sized t →
      t.strides.size ≤ upto / 64 + 1 →
      Sized (l.foldl GPow.note t) ∧ (l.foldl GPow.note t).index.len ≤ t.index.len + l.length ∧
        (l.foldl GPow.note t).strides.size ≤ upto / 64 + 1
  | [], t, _, _, hs, hst => ⟨hs, by simp, hst⟩
  | k :: l, t, ht, hl, hs, hst => by
    have hk : k < maxIndex := Nat.lt_of_le_of_lt (hl k (by simp)) hup
    have hku : k / 64 ≤ upto / 64 := Nat.div_le_div_right (hl k (by simp))
    obtain ⟨n1, n2, n3⟩ := sized_note ht hk hs
    obtain ⟨r1, r2, r3⟩ := sized_foldl hup l _ (ht.note hk).1 (fun k' hk' ↦ hl k' (by simp [hk']))
      n1 (by omega)
    rw [List.foldl_cons]
    exact ⟨r1, by simp only [List.length_cons]; omega, r3⟩

/-- `GPow::new`'s table before it grows: one stride, the first powers, `1` in the coarse index. -/
private def seed : GPow :=
  ⟨#[1], Array.ofFn (fun i : Fin stride ↦ g ^ i.val), Index.new, Index.new.insert 1 0⟩

private theorem new_eq (upto : Nat) : GPow.new upto = seed.growTo upto := rfl

private theorem new_zero : GPow.new 0 = seed := by
  rw [new_eq]
  unfold GPow.growTo
  rw [ite_eq_right (by simp [seed, stride_eq])]

private theorem sized_seed : Sized seed := by
  obtain ⟨hl, hc⟩ := Index.WF.new.1.insert_sizes 1 0
  have h0 : ∀ e ∈ Index.new.slots.toList, e.2 < maxIndex := fun e he ↦ by
    simp only [Index.new, Array.toList_replicate, List.mem_replicate] at he
    rw [he.2, maxIndex_eq]; decide
  refine ⟨by simp [seed, Index.new], ?_, ?_, h0, Index.insert_exps h0 1 (by rw [maxIndex_eq]; decide)⟩
  · simp only [seed]; rw [hl]; exact hc (by simp [Index.new])
  · simp only [seed]; rw [hl]; simp [Index.new]

private theorem sized_new {upto : Nat} (hup : upto < maxIndex) :
    Sized (GPow.new upto) ∧ (GPow.new upto).strides.size ≤ upto / 64 + 1 ∧
      (GPow.new upto).index = Index.new := by
  have hinv : seed.Inv := by
    have := (GPow.Inv.new (upto := 0) (by rw [maxIndex_eq]; omega)).1
    rwa [new_zero] at this
  obtain ⟨s1, s2⟩ := sized_growTo hinv hup sized_seed
  refine ⟨s1, s2.trans (by simp [seed]), (hinv.growTo hup).2.2.2⟩

/-- **`GPow::new`'s sizes**: at most `upto / 64 + 1` strides, `16` slots in the index, and in the
coarse index `4` a stride plus `16`. -/
theorem GPow.new_sizes {upto : Nat} (hup : upto < maxIndex) :
    (GPow.new upto).strides.size ≤ upto / 64 + 1 ∧ (GPow.new upto).index.slots.size = 16 ∧
      (GPow.new upto).coarse.slots.size ≤ 4 * (upto / 64 + 1) + 16 ∧
      (∀ e ∈ (GPow.new upto).index.slots.toList, e.2 < maxIndex) ∧
      ∀ e ∈ (GPow.new upto).coarse.slots.toList, e.2 < maxIndex := by
  obtain ⟨⟨-, s2, s3, s4, s5⟩, hst, hi⟩ := sized_new hup
  exact ⟨hst, by rw [hi]; simp [Index.new], by omega, s4, s5⟩

/-- **`GPow::dense`'s sizes**: at most `upto / 64 + 1` strides, in the index `4` slots an exponent
plus `16`, and in the coarse index `4` a stride plus `16`. -/
theorem GPow.dense_sizes {upto : Nat} (hup : upto < maxIndex) :
    (GPow.dense upto).strides.size ≤ upto / 64 + 1 ∧
      (GPow.dense upto).index.slots.size ≤ 4 * (upto + 1) + 16 ∧
      (GPow.dense upto).coarse.slots.size ≤ 4 * (upto / 64 + 1) + 16 ∧
      (∀ e ∈ (GPow.dense upto).index.slots.toList, e.2 < maxIndex) ∧
      ∀ e ∈ (GPow.dense upto).coarse.slots.toList, e.2 < maxIndex := by
  obtain ⟨hsn, hst, hi⟩ := sized_new hup
  obtain ⟨r1, r2, r3⟩ := sized_foldl hup (List.range (upto + 1)) _ (GPow.Inv.new hup).1
    (fun k hk ↦ by rw [List.mem_range] at hk; omega) hsn hst
  rw [GPow.dense]
  have h0 : (GPow.new upto).index.len = 0 := by rw [hi]; rfl
  refine ⟨r3, ?_, ?_, r1.2.2.2.1, r1.2.2.2.2⟩
  · have := r1.1; simp only [List.length_range, h0] at r2; omega
  · have := r1.2.1; have := r1.2.2.1; omega

/-- **The baby table's sizes**: `2048` strides at most, at most `2^19 + 16` slots in the index and
`8208` in the coarse index. -/
theorem babyTable_sizes : babyTable.strides.size ≤ 2048 ∧
    babyTable.index.slots.size ≤ 2 ^ 19 + 16 ∧ babyTable.coarse.slots.size ≤ 8208 ∧
    (∀ e ∈ babyTable.index.slots.toList, e.2 < maxIndex) ∧
    ∀ e ∈ babyTable.coarse.slots.toList, e.2 < maxIndex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := GPow.dense_sizes (upto := 2 ^ 17 - 1) (by rw [maxIndex_eq]; omega)
  rw [babyTable_def]
  exact ⟨by omega, by omega, by omega, h4, h5⟩

end

#guard_axioms ProverAsm.Model.Hints.babyTable_sizes

end ProverAsm.Model.Hints
