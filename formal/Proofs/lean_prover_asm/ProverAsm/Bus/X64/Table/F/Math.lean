module

public import ProverAsm.Model.Table.FormEq

/-!
# `Form::new`, as the code computes it

Phase `F` of `table_sumcheck::prove` (`drafts/TableSumcheck-plan.md`) builds each table's `Form` with
loops that the model (`ProverAsm.Model.Table.Summand.new`) states as list functions. This module
gives the model one step at a time, in the form each loop's invariant needs:

- `linOf_take_succ`: `lin`, one coefficient further;
- `edgeFold`, `addEdge_found`, `addEdge_none`: the edges, one product further, the code's search for
  the first edge on the pair;
- `filter_take_succ`: a `retain`, one element further (the zero edges dropped; the edges a group
  takes and those it leaves);
- `foldl_take_succ`: the degrees, one edge further;
- `argmax_scalar`, `argmax_vector`: the column of the greatest degree, last on a tie
  (`argmaxLast`), from the scalar loop (below nine columns, and the vector loop's tail) and from the
  vector loop's eight lanes (`laneBest`) reduced to the greatest degree and the last column of it;
- `groupLoop_step`: one round of the greedy cover, its fuel the edges left;
- `sorted_insertAt`, `eq_mergeSort`: the inlined insertion sort (below 21 columns) keeps a sorted
  permutation, which is the model's merge sort;
- `dedupSorted_take_succ`: `dedup`, one element further;
- `summand_new_eq`: `Summand.new` in these terms.
-/

namespace ProverAsm.Bus.X64.Table.F

open ProverAsm.Model.Table LeanVM.Parameters

@[expose] public section

/-! ## The greatest degree, last on a tie -/

/-- One step of `argmaxLast`: `c` when its degree is at least the best's. -/
def amStep (d : Nat → Nat) (best c : Nat) : Nat := if d best ≤ d c then c else best

/-- `c` is the last element of `S` of the greatest `d`. -/
def LastMax (d : Nat → Nat) (S : Nat → Prop) (c : Nat) : Prop :=
  S c ∧ (∀ x, S x → d x ≤ d c) ∧ ∀ x, S x → c < x → d x < d c

theorem LastMax.unique {d : Nat → Nat} {S : Nat → Prop} {a b : Nat} (ha : LastMax d S a)
    (hb : LastMax d S b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := ha.2.2 b hb.1 h
    have := hb.2.1 a ha.1
    omega
  · exact h
  · have := hb.2.2 a ha.1 h
    have := ha.2.1 b hb.1
    omega

theorem LastMax.congr {d : Nat → Nat} {S S' : Nat → Prop} {c : Nat} (h : LastMax d S c)
    (hS : ∀ x, S x ↔ S' x) : LastMax d S' c :=
  ⟨(hS c).1 h.1, fun x hx => h.2.1 x ((hS x).2 hx), fun x hx => h.2.2 x ((hS x).2 hx)⟩

/-- The fold of `amStep` over `l`, ascending and above every element of `S`, from the last
greatest of `S`. -/
theorem lastMax_foldl (d : Nat → Nat) :
    ∀ (l : List Nat) (S : Nat → Prop) (best : Nat), LastMax d S best → l.Pairwise (· < ·) →
      (∀ x ∈ l, ∀ y, S y → y < x) →
      LastMax d (fun x => S x ∨ x ∈ l) (l.foldl (amStep d) best)
  | [], S, best, h, _, _ => h.congr fun x => by simp
  | x :: l, S, best, h, hp, hl => by
    rw [List.foldl_cons]
    have hp' := List.pairwise_cons.mp hp
    have hx : LastMax d (fun y => S y ∨ y = x) (amStep d best x) := by
      unfold amStep
      split
      · next hle =>
        refine ⟨.inr rfl, fun y hy => ?_, fun y hy hxy => ?_⟩
        · rcases hy with hy | rfl
          · exact (h.2.1 y hy).trans hle
          · exact le_rfl
        · rcases hy with hy | rfl
          · exact absurd (hl x (List.mem_cons_self ..) y hy) (by omega)
          · omega
      · next hle =>
        refine ⟨.inl h.1, fun y hy => ?_, fun y hy hxy => ?_⟩
        · rcases hy with hy | rfl
          · exact h.2.1 y hy
          · omega
        · rcases hy with hy | rfl
          · exact h.2.2 y hy hxy
          · omega
    have := lastMax_foldl d l _ _ hx hp'.2 fun z hz y hy => by
      rcases hy with hy | rfl
      · exact (hl x (List.mem_cons_self ..) y hy).trans (hp'.1 z hz)
      · exact hp'.1 z hz
    exact this.congr fun y => by simp only [List.mem_cons]; tauto

/-- `argmaxLast d n` is the last column below `n` of the greatest degree. -/
theorem lastMax_argmaxLast (d : Nat → Nat) {n : Nat} (hn : 0 < n) :
    LastMax d (· < n) (argmaxLast d n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : LastMax d (· = 0) 0 := ⟨rfl, fun x hx => by subst hx; exact le_rfl,
    fun x hx h => by omega⟩
  have hr : List.range (m + 1) = 0 :: List.range' 1 m := by
    rw [List.range_eq_range', List.range'_succ]
  have := lastMax_foldl d (List.range' 1 m) _ 0 h0
    (List.pairwise_lt_range' (s := 1) (n := m) (step := 1) |>.imp id)
    fun x hx y hy => by rw [List.mem_range'_1] at hx; omega
  unfold argmaxLast
  rw [hr, List.foldl_cons, ite_self]
  exact this.congr fun x => by rw [List.mem_range'_1]; omega

/-- The last greatest of a union, from the last greatest `a j` of each part: `r` one of them, of the
greatest `d`, and the last such. -/
theorem lastMax_union {ι : Type} {d : Nat → Nat} {S : ι → Nat → Prop} {a : ι → Nat}
    (h : ∀ j, LastMax d (S j) (a j)) {r : Nat} (j0 : ι) (hr0 : r = a j0)
    (hmax : ∀ j, d (a j) ≤ d r) (hlast : ∀ j, d (a j) = d r → a j ≤ r) :
    LastMax d (fun x => ∃ j, S j x) r := by
  refine ⟨⟨j0, hr0 ▸ (h j0).1⟩, fun x ⟨j, hx⟩ => ((h j).2.1 x hx).trans (hmax j),
    fun x ⟨j, hx⟩ hrx => ?_⟩
  have h1 := (h j).2.1 x hx
  have h2 := hmax j
  by_cases he : d (a j) = d r
  · have h3 := (h j).2.2 x hx (by have := hlast j he; omega)
    omega
  · omega

/-- Lane `j`'s columns after `t` rounds of the vector loop: `8 i + 1 + j` for `i < t`. -/
def laneCols (t j : Nat) : List Nat := (List.range t).map fun i => 8 * i + 1 + j

/-- Lane `j`'s best after `t` rounds, from column `0`. -/
def laneBest (d : Nat → Nat) (t j : Nat) : Nat := (laneCols t j).foldl (amStep d) 0

theorem laneBest_zero (d : Nat → Nat) (j : Nat) : laneBest d 0 j = 0 := rfl

/-- One more round of the vector loop. -/
theorem laneBest_succ (d : Nat → Nat) (t j : Nat) :
    laneBest d (t + 1) j = amStep d (laneBest d t j) (8 * t + 1 + j) := by
  simp [laneBest, laneCols, List.range_succ, List.foldl_append]

theorem lastMax_lane (d : Nat → Nat) (t j : Nat) :
    LastMax d (fun x => x = 0 ∨ x ∈ laneCols t j) (laneBest d t j) :=
  lastMax_foldl d _ _ 0 ⟨rfl, fun x hx => by subst hx; exact le_rfl, fun x hx h => by omega⟩
    (by
      unfold laneCols
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range (n := t)).imp fun h => by omega)
    fun x hx y hy => by
      unfold laneCols at hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      omega

/-- The eight lanes after `t` rounds cover the columns up to `8 t`. -/
theorem lanes_cover (t x : Nat) : (∃ j : Fin 8, x = 0 ∨ x ∈ laneCols t j.val) ↔ x ≤ 8 * t := by
  simp only [laneCols, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, rfl | ⟨i, hi, rfl⟩⟩
    · omega
    · have := j.isLt
      omega
  · intro hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact ⟨0, .inl rfl⟩
    · exact ⟨⟨(x - 1) % 8, by omega⟩, .inr ⟨(x - 1) / 8, by omega, by simp only; omega⟩⟩

/-- **The vector loop's argmax.** After `t` rounds, the lanes' bests `laneBest d t j`, a value `M` the
greatest of their degrees and `r` the greatest of the lanes' bests of degree `M` (or `0`), then the
scalar loop over the columns from `8 t + 1` to `n`: the result is `argmaxLast d n`. -/
theorem argmax_vector (d : Nat → Nat) {t n : Nat} (hn : 8 * t < n) {M r : Nat}
    (hM : ∀ j : Fin 8, d (laneBest d t j) ≤ M) (hM' : ∃ j : Fin 8, d (laneBest d t j) = M)
    (hr : ∀ j : Fin 8, d (laneBest d t j) = M → laneBest d t j ≤ r)
    (hr' : r = 0 ∨ ∃ j : Fin 8, d (laneBest d t j) = M ∧ r = laneBest d t j) :
    (List.range' (8 * t + 1) (n - (8 * t + 1))).foldl (amStep d) r = argmaxLast d n := by
  obtain ⟨j1, hj1⟩ := hM'
  obtain ⟨j0, hj0, hrj⟩ : ∃ j0 : Fin 8, d (laneBest d t j0) = M ∧ r = laneBest d t j0 := by
    rcases hr' with h0 | h
    · exact ⟨j1, hj1, by have := hr j1 hj1; omega⟩
    · exact h
  have hu := lastMax_union (fun j : Fin 8 => lastMax_lane d t j.val) j0 hrj
    (fun j => hrj ▸ hj0 ▸ hM j) (fun j he => hr j (by rw [he, hrj, hj0]))
  have hf := lastMax_foldl d (List.range' (8 * t + 1) (n - (8 * t + 1))) _ r hu
    (List.pairwise_lt_range' (s := 8 * t + 1) (n := n - (8 * t + 1)) (step := 1) |>.imp id)
    fun x hx y ⟨j, hy⟩ => by
      rw [List.mem_range'_1] at hx
      have := (lanes_cover t y).mp ⟨j, hy⟩
      omega
  refine hf.unique ((lastMax_argmaxLast d (by omega)).congr fun x => ?_)
  rw [List.mem_range'_1]
  have hc := lanes_cover t x
  constructor
  · intro hx
    by_cases h : x ≤ 8 * t
    · exact .inl (hc.mpr h)
    · exact .inr ⟨by omega, by omega⟩
  · rintro (h | h)
    · have := hc.mp h
      omega
    · omega

/-- **The scalar loop's argmax**, from column `1` (`n < 9`, or the loop's tail). -/
theorem argmax_scalar (d : Nat → Nat) {n : Nat} (hn : 0 < n) :
    (List.range' 1 (n - 1)).foldl (amStep d) 0 = argmaxLast d n := by
  have := argmax_vector d (t := 0) (n := n) (M := d 0) (r := 0) (by omega)
    (fun j => by simp [laneBest_zero]) ⟨0, by simp [laneBest_zero]⟩
    (fun j _ => by simp [laneBest_zero]) (.inl rfl)
  simpa using this

/-! ## Lists one element further -/

theorem take_succ_eq {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

/-- A filter one element further. -/
theorem filter_take_succ {α : Type} (l : List α) (p : α → Bool) {k : Nat} (hk : k < l.length) :
    (l.take (k + 1)).filter p = (l.take k).filter p ++ if p l[k] then [l[k]] else [] := by
  rw [take_succ_eq l hk, List.filter_append, List.filter_singleton]
  split <;> simp_all

/-- A fold one element further. -/
theorem foldl_take_succ {α β : Type} (f : β → α → β) (b : β) (l : List α) {k : Nat}
    (hk : k < l.length) : (l.take (k + 1)).foldl f b = f ((l.take k).foldl f b) l[k] := by
  rw [take_succ_eq l hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Insertion -/

/-- A sorted list with `x` inserted where every element before is at most `x` and every element after
at least `x`: sorted, a permutation of the list and `x`. -/
theorem sorted_insertAt {S : List Nat} (hS : S.Pairwise (· ≤ ·)) {x p : Nat}
    (hlo : ∀ y ∈ S.take p, y ≤ x) (hhi : ∀ y ∈ S.drop p, x ≤ y) :
    (S.take p ++ x :: S.drop p).Pairwise (· ≤ ·) ∧ (S.take p ++ x :: S.drop p).Perm (S ++ [x]) := by
  have hS' := S.take_append_drop p ▸ hS
  rw [List.pairwise_append] at hS'
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hS'.1, ⟨hhi, hS'.2.1⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hlo a ha
    · exact hS'.2.2 a ha b hb
  · calc (S.take p ++ x :: S.drop p).Perm (S.take p ++ S.drop p ++ [x]) := by
          rw [List.append_assoc]
          exact List.Perm.append_left _ (List.perm_append_singleton _ _).symm
      _ = S ++ [x] := by rw [List.take_append_drop]

/-- The sorted permutation of `l` is its merge sort. -/
theorem eq_mergeSort {l s : List Nat} (hs : s.Pairwise (· ≤ ·)) (hp : s.Perm l) :
    s = l.mergeSort (fun a b => decide (a ≤ b)) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) hs
    ?_ (hp.trans (List.mergeSort_perm l _).symm)
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact this.imp fun h => by simpa using h

/-! ## `dedup` -/

/-- `dedup` one element further: dropped when it repeats the last. -/
theorem dedupSorted_append_single : ∀ (l : List Nat) (x : Nat),
    dedupSorted (l ++ [x]) = if l.getLast? = some x then dedupSorted l else dedupSorted l ++ [x]
  | [], x => by simp [dedupSorted]
  | [a], x => by
    by_cases h : a = x
    · subst h; simp [dedupSorted]
    · simp [dedupSorted, h]
  | a :: b :: rest, x => by
    have ih := dedupSorted_append_single (b :: rest) x
    rw [List.cons_append, List.cons_append, dedupSorted, ← List.cons_append, ih, dedupSorted,
      List.getLast?_cons_cons]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
    · simp only [hab, ↓reduceIte]
      split <;> simp

/-- The last element is kept. -/
theorem getLast?_dedupSorted : ∀ (l : List Nat), (dedupSorted l).getLast? = l.getLast?
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest => by
    have ih := getLast?_dedupSorted (b :: rest)
    rw [dedupSorted, List.getLast?_cons_cons]
    split
    · exact ih
    · rw [List.getLast?_cons, ih, List.getLast?_cons, Option.getD_some]

/-- `dedup` of a prefix one element further. -/
theorem dedupSorted_take_succ (l : List Nat) {k : Nat} (hk : k < l.length) (hk0 : 0 < k) :
    dedupSorted (l.take (k + 1)) =
      if l[k - 1] = l[k] then dedupSorted (l.take k) else dedupSorted (l.take k) ++ [l[k]] := by
  rw [take_succ_eq l hk, dedupSorted_append_single]
  have : (l.take k).getLast? = some l[k - 1] := by
    rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take]
    simp [show min k l.length = k by omega, show k - 1 < k by omega, List.getElem?_eq_getElem (show k - 1 < l.length by omega)]
  simp only [this, Option.some.injEq]

/-! ## `Form::new` step by step -/

/-- The terms of `lin` from the coefficients. -/
def linOf (coeffs : List E) : Lin := (coeffs.zipIdx.filter (·.1 ≠ 0)).map fun (c, i) ↦ (i, c)

theorem linOf_take_succ (coeffs : List E) {k : Nat} (hk : k < coeffs.length) :
    linOf (coeffs.take (k + 1)) =
      linOf (coeffs.take k) ++ if coeffs[k] ≠ 0 then [(k, coeffs[k])] else [] := by
  unfold linOf
  rw [take_succ_eq coeffs hk, List.zipIdx_append, List.filter_append, List.map_append]
  simp only [List.length_take, show min k coeffs.length = k by omega, List.zipIdx_cons,
    List.zipIdx_nil, List.filter_cons, List.filter_nil]
  by_cases h : coeffs[k] = 0 <;> simp [h]

/-- The products' fold into edges, before the zero edges are dropped. -/
def edgeFold (prods : List (Nat × Nat × E)) : List (Nat × Nat × E) :=
  prods.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) []

theorem edgesOf_eq (prods : List (Nat × Nat × E)) :
    edgesOf prods = (edgeFold prods).filter (·.2.2 ≠ 0) := rfl

/-- `addEdge` onto the first edge on the pair, at `j`. -/
theorem addEdge_found {es : List (Nat × Nat × E)} {a b : Nat} {q : E} {j : Nat} (hj : j < es.length)
    (hbefore : ∀ i (hi : i < j), ¬(es[i].1 = a ∧ es[i].2.1 = b)) (hat : es[j].1 = a ∧ es[j].2.1 = b) :
    addEdge es (a, b, q) = es.set j (a, b, es[j].2.2 + q) := by
  induction es generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hat
      simp [addEdge, hat]
    | succ j =>
      have h0 := hbefore 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      simp only [addEdge, h0, ↓reduceIte, List.set_cons_succ]
      congr 1
      exact ih (by simpa using hj) (fun i hi => by simpa using hbefore (i + 1) (by omega)) (by simpa using hat)

/-- `addEdge` of a new pair: pushed. -/
theorem addEdge_none {es : List (Nat × Nat × E)} {a b : Nat} {q : E}
    (h : ∀ i (hi : i < es.length), ¬(es[i].1 = a ∧ es[i].2.1 = b)) :
    addEdge es (a, b, q) = es ++ [(a, b, q)] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    simp only [addEdge, h0, ↓reduceIte, List.cons_append]
    exact congrArg _ (ih fun i hi => by have := h (i + 1) (by simp; omega); simpa using this)

/-- The column `argmaxLast` picks meets an edge, when every edge is over the columns. -/
theorem countP_meets_pos {n : Nat} {es : List (Nat × Nat × E)} (hne : es ≠ [])
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n) : 0 < es.countP (meets (argmaxLast (degrees es) n)) := by
  obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil es hne
  rw [← degrees_eq]
  have h1 : 0 < degrees es e0.1 := by
    rw [degrees_eq]; exact List.countP_pos_iff.2 ⟨e0, he0, by simp [meets]⟩
  exact lt_of_lt_of_le h1 (le_argmaxLast _ _ _ (hb e0 he0).1)

/-- The cover does not depend on its fuel past the number of edges. -/
theorem groupLoop_fuel (n : Nat) (fuel : Nat) : ∀ (es : List (Nat × Nat × E)), es.length ≤ fuel →
    (∀ e ∈ es, e.1 < n ∧ e.2.1 < n) → groupLoop n fuel es = groupLoop n es.length es := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro es hlen hb
    cases es with
    | nil => cases fuel <;> rfl
    | cons e es' =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp only [List.length_cons] at hlen; omega⟩
      have hshort := length_filter_not_lt (countP_meets_pos (List.cons_ne_nil e es') hb)
      have hb' : ∀ x ∈ (e :: es').filter (fun x ↦ !meets (argmaxLast (degrees (e :: es')) n) x),
          x.1 < n ∧ x.2.1 < n := fun x hx => hb x (List.mem_filter.1 hx).1
      simp only [List.length_cons] at hshort hlen
      simp only [groupLoop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih f (by omega) _ (by omega) hb', ih es'.length (by omega) _ (by omega) hb']

/-- **One round of the cover**: with edges left, the column `left` of the greatest degree (last on a
tie) takes the edges it meets as its right factor; the cover goes on with the others. -/
theorem groupLoop_step {n : Nat} {es : List (Nat × Nat × E)} (hne : es ≠ [])
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n) :
    groupLoop n es.length es =
      (argmaxLast (degrees es) n, (es.filter (meets (argmaxLast (degrees es) n))).map
          fun e ↦ (partner (argmaxLast (degrees es) n) e, e.2.2)) ::
        groupLoop n (es.filter fun e ↦ !meets (argmaxLast (degrees es) n) e).length
          (es.filter fun e ↦ !meets (argmaxLast (degrees es) n) e) := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e es' =>
    have hshort := length_filter_not_lt (countP_meets_pos hne hb)
    simp only [List.length_cons] at hshort
    simp only [groupLoop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [groupLoop_fuel n _ _ (by omega) fun x hx => hb x (List.mem_filter.1 hx).1]

/-- The columns `used` collects, before the sort. -/
def usedCols (lin : Lin) (groups : List (Nat × Lin)) : List Nat :=
  lin.map (·.1) ++ groups.flatMap fun (l, r) ↦ l :: r.map (·.1)

/-- **`Form::new`, as the code computes it**: `lin`, the edges merged and filtered, the cover, then the
columns sorted and deduplicated. -/
theorem summand_new_eq (f : BusForm) :
    Summand.new f = ⟨f.constant, linOf f.coeffs,
      groupLoop f.coeffs.length (edgesOf f.prods).length (edgesOf f.prods),
      dedupSorted ((usedCols (linOf f.coeffs) (groupLoop f.coeffs.length (edgesOf f.prods).length
        (edgesOf f.prods))).mergeSort (fun a b => decide (a ≤ b)))⟩ := rfl

end

end ProverAsm.Bus.X64.Table.F
