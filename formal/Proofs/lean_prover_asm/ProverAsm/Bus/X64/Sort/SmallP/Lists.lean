module

public import ProverAsm.Bus.X64.Sort.SmallP.Model

/-!
# `small_sort_general`'s lists, for any key

What every monomorph of `small_sort_general` whose `is_less` compares keys (`key`) shares on lists: the halves
(`hl`, `srcL`, `srcR`), `sort4_stable`'s choices of indices (`s4`) and its group sorted (`grp`), the insertion's
steps (`Ins`, `ins_step`, from `Model.Sort.holeAt`), and the merge's ends (`od_lists`) and output
(`out_sorted_perm`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open ProverAsm.Model.Sort

@[expose] public section

variable {α : Type} [Inhabited α]

/-- `h`. -/
abbrev hl (xs : List α) : Nat := xs.length / 2

/-- The left half's elements. -/
abbrev srcL (xs : List α) : List α := xs.take (hl xs)

/-- The right half's. -/
abbrev srcR (xs : List α) : List α := xs.drop (hl xs)

/-- The presorted count: `4` from `8` elements, else `1`. -/
def P0 (xs : List α) (p0 : Nat) : Prop := (p0 = 4 ∧ 8 ≤ xs.length) ∨ (p0 = 1 ∧ 2 ≤ xs.length ∧ xs.length < 8)

/-- Insertion step `i` of a half's elements `src`: `L` its elements, the first `i` a sorted permutation of `src`'s
first `i`, the rest `src`'s. -/
def Ins (key : α → Nat) (src L : List α) (i : Nat) : Prop :=
  L.length = src.length ∧ L.drop i = src.drop i ∧ (L.take i).Perm (src.take i) ∧
    (L.take i).Pairwise fun x y => key x ≤ key y

/-! ## `sort4_stable`'s choices -/

/-- `is_less` on `xs`' indices. -/
def ltI (key : α → Nat) (xs : List α) (i j : Nat) : Bool := ltB key (xs.getD i default) (xs.getD j default)

/-- `sort4_stable` of the indices `o` to `o + 3` before its fifth comparison: the minimum, `unknown_left`,
`unknown_right`, the maximum (`sort4M`'s). -/
def s4 (lt : Nat → Nat → Bool) (o : Nat) : Nat × Nat × Nat × Nat :=
  let c1 := lt (o + 1) o
  let c2 := lt (o + 3) (o + 2)
  let a := if c1 then o + 1 else o
  let b := if c1 then o else o + 1
  let c := if c2 then o + 3 else o + 2
  let d := if c2 then o + 2 else o + 3
  let c3 := lt c a
  let c4 := lt d b
  (if c3 then c else a, if c3 then a else if c4 then c else b, if c4 then d else if c3 then b else c,
    if c4 then b else d)

/-- `sort4_stable`'s output from its choices. -/
theorem sort4M_s4 (lt : Nat → Nat → Bool) (o : Nat) :
    sort4M lt o (o + 1) (o + 2) (o + 3) = let s := s4 lt o
      [s.1, if lt s.2.2.1 s.2.1 then s.2.2.1 else s.2.1, if lt s.2.2.1 s.2.1 then s.2.1 else s.2.2.1, s.2.2.2] :=
  rfl

/-- `s4`'s picks are indices of the group. -/
theorem s4_lt (lt : Nat → Nat → Bool) (o : Nat) :
    (s4 lt o).1 < o + 4 ∧ (s4 lt o).2.1 < o + 4 ∧ (s4 lt o).2.2.1 < o + 4 ∧ (s4 lt o).2.2.2 < o + 4 := by
  simp only [s4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

/-- The group from `o`, sorted: `sort4_stable` of `xs[o..o + 4)`. -/
def grp (key : α → Nat) (xs : List α) (o : Nat) : List α :=
  (sort4M (ltI key xs) o (o + 1) (o + 2) (o + 3)).map (xs.getD · default)

/-! ## Lists -/

theorem getD_take {L : List α} {n j : Nat} (h : j < n) : (L.take n).getD j default = L.getD j default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h, ← List.getD_eq_getElem?_getD]

/-- A list's first element. -/
theorem take_one {l : List α} (h : 0 < l.length) : l.take 1 = [l.getD 0 default] := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

omit [Inhabited α] in
/-- A list of at most one element is sorted. -/
theorem pairwise_short {R : α → α → Prop} {L : List α} (h : L.length < 2) : L.Pairwise R := by
  match L, h with
  | [], _ => exact .nil
  | [_], _ => exact List.pairwise_singleton _ _

section
variable {key : α → Nat}

/-- **An insertion step**: `tmp = L[i]` into the hole at `h`, above `L[h - 1]` and below `L[h..i)`. -/
theorem ins_step {src L : List α} {i h : Nat} (hi : i < src.length) (hI : Ins key src L i) (hh : h ≤ i)
    (hlo : 0 < h → key (L.getD (h - 1) default) ≤ key (L.getD i default))
    (hhi : ∀ r, h ≤ r → r < i → key (L.getD i default) < key (L.getD r default)) :
    Ins key src (holeAt L h i (L.getD i default)) (i + 1) := by
  obtain ⟨hl, hd, hp, hs⟩ := hI
  obtain ⟨d', p', l'⟩ := holeAt_next hl (by omega) hd hp hh
  exact ⟨l', d', p', holeAt_sorted (R := fun x y => key x ≤ key y) (fun h1 h2 => Nat.le_trans h1 h2) hh (by omega)
    hs hlo (fun r h1 h2 => Nat.le_of_lt (hhi r h1 h2))⟩

omit [Inhabited α] in
/-- An insertion at its end: a sorted permutation. -/
theorem ins_done {src L : List α} (hI : Ins key src L src.length) :
    L.Perm src ∧ L.Pairwise fun x y => key x ≤ key y := by
  obtain ⟨hl, -, hp, hs⟩ := hI
  rw [List.take_of_length_le (by omega)] at hp hs
  rw [List.take_length] at hp
  exact ⟨hp, hs⟩

omit [Inhabited α] in
/-- An insertion's presorted part past its source's end: all of it, sorted. -/
theorem ins_over {src L : List α} {i : Nat} (hI : Ins key src L i) (hi : src.length ≤ i) :
    L.Perm src ∧ (L.Pairwise fun x y => key x ≤ key y) ∧ L.take i = L := by
  obtain ⟨hl, -, hp, hs⟩ := hI
  rw [List.take_of_length_le (by omega)] at hp hs ⊢
  rw [List.take_of_length_le hi] at hp
  exact ⟨hp, hs, rfl⟩

omit [Inhabited α] in
/-- One element is sorted. -/
theorem ins_one {src : List α} : Ins key src src 1 := ⟨rfl, rfl, .refl _, pairwise_take_one _⟩

/-- Element `i` of the step's list is the source's. -/
theorem ins_get {src L : List α} {i : Nat} (hI : Ins key src L i) (hi : i < src.length) :
    L.getD i default = src.getD i default := by
  rw [getD_of_drop (by rw [hI.1]; exact hi) hi hI.2.1, getD_eq hi]

end

/-- The left half's elements are the slice's. -/
theorem srcL_get {xs : List α} {i : Nat} (hi : i < (srcL xs).length) :
    (srcL xs).getD i default = xs.getD (0 + i) default := by
  simp only [List.length_take] at hi
  rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]

/-- The right half's. -/
theorem srcR_get {xs : List α} {i : Nat} : (srcR xs).getD i default = xs.getD (hl xs + i) default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

section
variable (key : α → Nat)

/-- `sort4_stable` on the elements. -/
theorem grp_eq (xs : List α) (o : Nat) :
    grp key xs o = sort4M (ltB key) (xs.getD o default) (xs.getD (o + 1) default) (xs.getD (o + 2) default)
      (xs.getD (o + 3) default) :=
  (Sort8K.sort4M_map (ltB key) (xs.getD · default) o (o + 1) (o + 2) (o + 3)).symm

theorem grp_length (xs : List α) (o : Nat) : (grp key xs o).length = 4 := by
  rw [grp_eq]; exact Sort8K.sort4M_length _ _ _ _ _

/-- The group sorted, as `s4`'s choices and the fifth comparison give it. -/
theorem grp_s4 (xs : List α) (o : Nat) : grp key xs o =
    let s := s4 (ltI key xs) o
    [xs.getD s.1 default, xs.getD (if ltI key xs s.2.2.1 s.2.1 then s.2.2.1 else s.2.1) default,
      xs.getD (if ltI key xs s.2.2.1 s.2.1 then s.2.1 else s.2.2.1) default, xs.getD s.2.2.2 default] := rfl

end

/-- **A group sorted is the insertion's first `4` steps** of a source whose first four are the group's. -/
theorem ins_grp {key : α → Nat} {xs src : List α} {o : Nat} (h4 : 4 ≤ src.length)
    (hsrc : ∀ j < 4, src.getD j default = xs.getD (o + j) default) :
    Ins key src (grp key xs o ++ src.drop 4) 4 := by
  have hg := grp_length key xs o
  have ht : (grp key xs o ++ src.drop 4).take 4 = grp key xs o := List.take_left' hg
  refine ⟨by simp only [List.length_append, hg, List.length_drop]; omega, List.drop_left' hg, ?_, ?_⟩
  · rw [ht, grp_eq]
    have e : src.take 4 = [xs.getD o default, xs.getD (o + 1) default, xs.getD (o + 2) default,
        xs.getD (o + 3) default] := by
      match src, h4 with
      | a :: b :: c :: d :: rest, _ =>
        have h0 := hsrc 0 (by decide)
        have h1 := hsrc 1 (by decide)
        have h2 := hsrc 2 (by decide)
        have h3 := hsrc 3 (by decide)
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at h0 h1 h2 h3
        simp only [List.take_succ_cons, List.take_zero, h0, h1, h2, h3]
    rw [e]
    unfold sort4M
    exact sort4Sel_perm _ _ _ _ _ _ _ _ _
  · rw [ht, grp_eq]
    exact Sort8K.sort4M_sorted (ltOf key) _ _ _ _

/-- `holeAt`'s first `i + 1` with the hole at `i - 1` holding `L[i - 1]`: the first `i`, then `L[i - 1]`. -/
theorem holeAt_first {L : List α} {i : Nat} (hi1 : 1 ≤ i) (hi : i < L.length) :
    (holeAt L (i - 1) i (L.getD (i - 1) default)).take (i + 1) = L.take i ++ [L.getD (i - 1) default] := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [(holeAt_take_drop (by omega) hi).1, show j + 1 - j = 1 by omega, List.drop_eq_getElem_cons (by omega),
    List.take_succ_cons, List.take_zero, getD_eq (by omega)]
  rw [List.take_succ_eq_append_getElem (show j < L.length by omega), List.append_assoc]
  rfl

omit [Inhabited α] in
/-- A hole's list with an element stored in it. -/
theorem holeAt_take_set {L : List α} {h i : Nat} {y y' : α} (hh : h ≤ i) (hi : i < L.length) :
    ((holeAt L h i y).take (i + 1)).set h y' = (holeAt L h i y').take (i + 1) := by
  rw [← List.take_set, holeAt_set hh hi]

/-- Element `r` of a hole's list below the hole. -/
theorem holeAt_take_get {L : List α} {h i r : Nat} {y : α} (hr : r < h) (hh : h ≤ i) (hi : i < L.length) :
    ((holeAt L h i y).take (i + 1)).getD r default = L.getD r default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD,
    holeAt_get_lt hr hh hi]

omit [Inhabited α] in
theorem holeAt_take_length {L : List α} {h i : Nat} {y : α} (hh : h ≤ i) (hi : i < L.length) :
    ((holeAt L h i y).take (i + 1)).length = i + 1 := by
  rw [List.length_take, holeAt_length hh hi]; omega

/-! ## The merge's output -/

section
variable (key : α → Nat)

/-- **The output is a sorted permutation of the elements**, when the halves are sorted permutations of theirs. -/
theorem out_sorted_perm {xs W : List α} (hWl : W.length = xs.length) (hWlp : (W.take (hl xs)).Perm (srcL xs))
    (hWls : (W.take (hl xs)).Pairwise fun x y => key x ≤ key y) (hWrp : (W.drop (hl xs)).Perm (srcR xs))
    (hWrs : (W.drop (hl xs)).Pairwise fun x y => key x ≤ key y) :
    (out key W (hl xs)).Perm xs ∧ (out key W (hl xs)).Pairwise fun x y => key x ≤ key y := by
  have hh : hl xs ≤ W.length := by rw [hWl]; exact Nat.div_le_self _ _
  refine ⟨(out_perm _ hh).trans ?_, out_sorted _ hh hWls hWrs⟩
  exact (List.Perm.of_eq (List.take_append_drop (hl xs) W).symm).trans
    ((hWlp.append hWrp).trans (List.Perm.of_eq (List.take_append_drop (hl xs) xs)))

/-- **The ends after `h` steps**: for an even length they met; for an odd one, one element is left, the left run's
when it is not spent, and after it they meet. -/
theorem od_lists {xs W V : List α} {a b p q : Nat} (hWl : W.length = xs.length) (h1 : 1 ≤ hl xs)
    (hE : a ≤ hl xs ∧ p ≤ hl xs ∧ b ≤ xs.length - hl xs ∧ q ≤ xs.length - hl xs ∧
      (mT key W (hl xs)).drop (hl xs) =
        ((lT (hl xs)).drop a).merge ((rT (hl xs) xs.length).drop b) (tle key W) ∧
      (mT key W (hl xs)).take (xs.length - hl xs) =
        ((lT (hl xs)).take p).merge ((rT (hl xs) xs.length).take q) (tle key W) ∧
      V.length = xs.length ∧ V.take (hl xs) = (out key W (hl xs)).take (hl xs) ∧
      V.drop (xs.length - hl xs) = (out key W (hl xs)).drop (xs.length - hl xs)) :
    a + b = hl xs ∧ p + q = xs.length - hl xs ∧
      (xs.length % 2 = 0 → p = a ∧ q = b ∧ V = out key W (hl xs)) ∧
      (xs.length % 2 = 1 → (if a < p then p = a + 1 ∧ q = b else p = a ∧ q = b + 1) ∧
        (if a < p then a < hl xs else hl xs + b < xs.length) ∧
        V.set (hl xs) (W.getD (if a < p then a else hl xs + b) default) = out key W (hl xs)) := by
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨ha, hp, hb, hq, hD, hT, hVl, hVt, hVd⟩ := hE
  rw [← hWl] at hD hT hb hq hVd hVl
  have hmL := mT_length key (L := W) (h := hl xs) (by omega)
  have hoL : (out key W (hl xs)).length = W.length := by rw [out, List.length_map, hmL]
  obtain ⟨hab, hpq⟩ := ends_counts _ (by omega) (by omega) ha hb hp hq hD hT
  refine ⟨hab, by omega, fun he => ?_, fun ho => ?_⟩
  · rw [show W.length - hl xs = hl xs by omega] at hT hVd
    have := meet key hD hT ha hp
    exact ⟨this, by omega, eq_of_ends (k := hl xs) hVt (by rw [hVd])⟩
  · rw [show W.length - hl xs = hl xs + 1 by omega] at hT hVd
    have hc := count_between key (i := hl xs) (j := hl xs + 1) (by omega) hD hT ha hp
    have hle : (((mT key W (hl xs)).drop (hl xs)).take (hl xs + 1 - hl xs)).countP
        (fun x => decide (x < hl xs)) ≤ 1 :=
      Nat.le_trans List.countP_le_length (by simp only [List.length_take]; omega)
    obtain ⟨h1', h2'⟩ := odd_next key hD hT ha hp (by omega)
    have hk : hl xs < (mT key W (hl xs)).length := by omega
    have hx : (out key W (hl xs)).getD (hl xs) default =
        W.getD (if a < p then a else hl xs + b) default := by
      rw [out_getD _ hk]
      by_cases hap : a < p
      · rw [(h1' hap).2.1]; simp only [hap, ↓reduceIte]
      · rw [(h2' hap).2.1]; simp only [hap, ↓reduceIte]
    refine ⟨?_, ?_, eq_of_ends (k := hl xs + 1)
      (set_front (by rw [hVl, hoL]) (by omega) hVt hx) ?_⟩
    · by_cases hap : a < p
      · simp only [hap, ↓reduceIte]; omega
      · simp only [hap, ↓reduceIte]; omega
    · by_cases hap : a < p
      · simp only [hap, ↓reduceIte]; exact (h1' hap).1
      · simp only [hap, ↓reduceIte]; have := (h2' hap).1; omega
    · rw [drop_set_lt (by omega), hVd]

end

end

end ProverAsm.Bus.X64.Sort.SmallP
