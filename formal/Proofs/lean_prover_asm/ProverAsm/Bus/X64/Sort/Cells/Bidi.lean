module

public import ProverAsm.Bus.X64.Sort.Cells.Seg
public import ProverAsm.Model.Sort.Merge
import ProverAsm.Heavy

/-!
# The small sorts of pointers, on words

`core`'s `sort4_stable` and `bidirectional_merge`, on words `X : Nat → BitVec 64` compared by their keys `K`, in the form that a walk over cells gives: which word is at which place.
`four`: the places that `sort4_stable` takes for its four results; `four_srt`: the result is sorted, of a stable list. `frR`, `bkR`: how many words of the right run the merge has taken from the front and from the back after `i` steps;
`bidi`: the words that it writes are the merge's, and its two ends meet.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

@[expose] public section

/-- The key of word `i` is below that of word `j`. -/
abbrev KL (K : BitVec 64 → BitVec 64) (X : Nat → BitVec 64) (i j : Nat) : Prop := (K (X i)).toNat < (K (X j)).toNat

section
variable (K : BitVec 64 → BitVec 64) (X : Nat → BitVec 64)

/-- The smaller and the larger of the first two, and of the last two. -/
def i0 : Nat := if KL K X 1 0 then 1 else 0
def i1 : Nat := if KL K X 1 0 then 0 else 1
def i2 : Nat := if KL K X 3 2 then 3 else 2
def i3 : Nat := if KL K X 3 2 then 2 else 3
/-- The two that are neither the least nor the greatest. -/
def iL : Nat := if KL K X (i2 K X) (i0 K X) then i0 K X else if KL K X (i3 K X) (i1 K X) then i2 K X else i1 K X
def iR : Nat := if KL K X (i3 K X) (i1 K X) then i3 K X else if KL K X (i2 K X) (i0 K X) then i1 K X else i2 K X

/-- **`sort4_stable`**: the word that comes to place `j`. -/
def four : Nat → BitVec 64
  | 0 => if KL K X (i2 K X) (i0 K X) then X (i2 K X) else X (i0 K X)
  | 1 => if KL K X (iR K X) (iL K X) then X (iR K X) else X (iL K X)
  | 2 => if KL K X (iR K X) (iL K X) then X (iL K X) else X (iR K X)
  | _ => if KL K X (i3 K X) (i1 K X) then X (i1 K X) else X (i3 K X)

/-- **The merge from the front**: the words of the right run (from `h` on) among the first `i`. -/
def frR (h : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if KL K X (h + frR h i) (i - frR h i) then frR h i + 1 else frR h i

/-- **The merge from the back**: the words of the right run (`h'` from `h` on) among the last `i`. -/
def bkR (h h' : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if KL K X (h + (h' - 1 - bkR h h' i)) (h - 1 - (i - bkR h h' i)) then bkR h h' i else bkR h h' i + 1

end

end

public section

variable {K : BitVec 64 → BitVec 64} {X : Nat → BitVec 64}

theorem i0_lt : i0 K X < 2 := by unfold i0; split <;> decide
theorem i1_lt : i1 K X < 2 := by unfold i1; split <;> decide
theorem i2_lt : 2 ≤ i2 K X ∧ i2 K X < 4 := by unfold i2; split <;> decide
theorem i3_lt : 2 ≤ i3 K X ∧ i3 K X < 4 := by unfold i3; split <;> decide
theorem iL_lt : iL K X < 4 := by have := i0_lt (K := K) (X := X); have := i1_lt (K := K) (X := X); have := i2_lt (K := K) (X := X); unfold iL; split <;> first | omega | (split <;> omega)
theorem iR_lt : iR K X < 4 := by have := i3_lt (K := K) (X := X); have := i1_lt (K := K) (X := X); have := i2_lt (K := K) (X := X); unfold iR; split <;> first | omega | (split <;> omega)

/-- **The four results are sorted**, and they are the four words. -/
theorem four_srt (h : Stb K [X 0, X 1, X 2, X 3]) : Srt K [four K X 0, four K X 1, four K X 2, four K X 3] ∧ [four K X 0, four K X 1, four K X 2, four K X 3].Perm [X 0, X 1, X 2, X 3] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Cells.Ord] at h
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, -⟩ := h
  have pm : ∀ a b c d : Fin 4, [a, b, c, d].Perm [0, 1, 2, 3] → [X a, X b, X c, X d].Perm [X 0, X 1, X 2, X 3] := fun a b c d h ↦ h.map fun i : Fin 4 ↦ X i
  by_cases c1 : KL K X 1 0 <;> by_cases c2 : KL K X 3 2
  all_goals
    simp only [four, iL, iR, i0, i1, i2, i3, c1, c2, ↓reduceIte]
    unfold KL at *
    repeat' split
  all_goals first
    | (exfalso; omega)
    | (refine ⟨?_, ?_⟩
       · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Lt', false_implies, implies_true, List.Pairwise.nil, and_true]
         omega
       · first
         | exact pm 0 1 2 3 (by decide) | exact pm 0 2 1 3 (by decide) | exact pm 0 2 3 1 (by decide) | exact pm 2 0 1 3 (by decide) | exact pm 2 0 3 1 (by decide) | exact pm 2 3 0 1 (by decide)
         | exact pm 1 0 2 3 (by decide) | exact pm 1 2 0 3 (by decide) | exact pm 1 2 3 0 (by decide) | exact pm 2 1 0 3 (by decide) | exact pm 2 1 3 0 (by decide) | exact pm 2 3 1 0 (by decide)
         | exact pm 0 1 3 2 (by decide) | exact pm 0 3 1 2 (by decide) | exact pm 0 3 2 1 (by decide) | exact pm 3 0 1 2 (by decide) | exact pm 3 0 2 1 (by decide) | exact pm 3 2 0 1 (by decide)
         | exact pm 1 0 3 2 (by decide) | exact pm 1 3 0 2 (by decide) | exact pm 1 3 2 0 (by decide) | exact pm 3 1 0 2 (by decide) | exact pm 3 1 2 0 (by decide) | exact pm 3 2 1 0 (by decide))

theorem frR_succ (h i : Nat) : frR K X h (i + 1) = if KL K X (h + frR K X h i) (i - frR K X h i) then frR K X h i + 1 else frR K X h i := rfl

theorem bkR_succ (h h' i : Nat) : bkR K X h h' (i + 1) = if KL K X (h + (h' - 1 - bkR K X h h' i)) (h - 1 - (i - bkR K X h h' i)) then bkR K X h h' i else bkR K X h h' i + 1 := rfl

theorem frR_le (h : Nat) : ∀ i, frR K X h i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by have := frR_le h i; unfold frR; split <;> omega

theorem bkR_le (h h' : Nat) : ∀ i, bkR K X h h' i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by have := bkR_le h h' i; unfold bkR; split <;> omega

/-- **A step from the front**, as the code counts it. -/
theorem frR_flag (h i : Nat) : (if (K (X (h + frR K X h i))).toNat < (K (X (i - frR K X h i))).toNat then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (frR K X h (i + 1) - frR K X h i) ∧
    (if (K (X (h + frR K X h i))).toNat < (K (X (i - frR K X h i))).toNat then BitVec.ofNat 64 0 else BitVec.ofNat 64 1) = BitVec.ofNat 64 (1 - (frR K X h (i + 1) - frR K X h i)) ∧ frR K X h i ≤ frR K X h (i + 1) ∧ frR K X h (i + 1) ≤ frR K X h i + 1 := by
  rw [frR_succ]
  by_cases c : (K (X (h + frR K X h i))).toNat < (K (X (i - frR K X h i))).toNat
  · simp only [KL, c, ↓reduceIte, show frR K X h i + 1 - frR K X h i = 1 by omega, Nat.sub_self, true_and]; omega
  · simp only [KL, c, ↓reduceIte, Nat.sub_self, Nat.sub_zero, true_and]; omega

/-- **A step from the back**, as the code counts it. -/
theorem bkR_flag (h h' i : Nat) : (if (K (X (h + (h' - 1 - bkR K X h h' i)))).toNat < (K (X (h - 1 - (i - bkR K X h h' i)))).toNat then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (1 - (bkR K X h h' (i + 1) - bkR K X h h' i)) ∧
    (if (K (X (h + (h' - 1 - bkR K X h h' i)))).toNat < (K (X (h - 1 - (i - bkR K X h h' i)))).toNat then BitVec.ofNat 64 0 else BitVec.ofNat 64 1) = BitVec.ofNat 64 (bkR K X h h' (i + 1) - bkR K X h h' i) ∧ bkR K X h h' i ≤ bkR K X h h' (i + 1) ∧ bkR K X h h' (i + 1) ≤ bkR K X h h' i + 1 := by
  rw [bkR_succ]
  by_cases c : (K (X (h + (h' - 1 - bkR K X h h' i)))).toNat < (K (X (h - 1 - (i - bkR K X h h' i)))).toNat
  · simp only [KL, c, ↓reduceIte, Nat.sub_self, Nat.sub_zero, true_and]; omega
  · simp only [KL, c, ↓reduceIte, show bkR K X h h' i + 1 - bkR K X h h' i = 1 by omega, Nat.sub_self, true_and]; omega

/-- The order by the keys. -/
@[expose] def leK (K : BitVec 64 → BitVec 64) (x y : BitVec 64) : Bool := decide ((K x).toNat ≤ (K y).toNat)

/-- A stable list has no word twice. -/
theorem Stb.nodup {l : List (BitVec 64)} (h : Stb K l) : l.Nodup := h.imp fun h e ↦ by subst e; exact Nat.lt_irrefl _ (h rfl)

section
variable {h h' : Nat}

/-- The words of a run. -/
@[expose] def run (X : Nat → BitVec 64) (o n : Nat) : List (BitVec 64) := (List.range n).map fun i ↦ X (o + i)

theorem run_length {o n : Nat} : (run X o n).length = n := by simp [run]
theorem run_get {o n i : Nat} (hi : i < (run X o n).length) : (run X o n)[i] = X (o + i) := by simp [run]

private theorem front (hh : h ≤ h') : ∀ i ≤ h, ((run X 0 h).merge (run X h h') (leK K)).drop i = ((run X 0 h).drop (i - frR K X h i)).merge ((run X h h').drop (frR K X h i)) (leK K) ∧
    (i < h → ∃ hi, ((run X 0 h).merge (run X h h') (leK K))[i]'hi = if KL K X (h + frR K X h i) (i - frR K X h i) then X (h + frR K X h i) else X (i - frR K X h i))
  | 0, _ => by
    refine ⟨by simp [frR], fun h0 ↦ ?_⟩
    obtain ⟨g1, g2, -⟩ := ProverAsm.Model.Sort.merge_front (le := leK K) (M := (run X 0 h).merge (run X h h') (leK K)) (i := 0) (l := run X 0 h) (r := run X h h') (a := 0) (b := 0) (by rw [List.drop_zero, List.drop_zero, List.drop_zero]) (by rw [run_length]; omega) (by rw [run_length]; omega)
    refine ⟨g1, g2.trans ?_⟩
    simp only [run_get, leK, decide_eq_true_eq, frR, KL, Nat.add_zero, Nat.sub_self]
    split <;> split <;> first | rfl | omega
  | i + 1, hi => by
    have hf := frR_le (K := K) (X := X) h i
    obtain ⟨ih, -⟩ := front hh i (by omega)
    have st := fun (a b j : Nat) (hM : ((run X 0 h).merge (run X h h') (leK K)).drop j = ((run X 0 h).drop a).merge ((run X h h').drop b) (leK K)) (ha : a < h) (hb : b < h') ↦
      ProverAsm.Model.Sort.merge_front (le := leK K) hM (by rw [run_length]; exact ha) (by rw [run_length]; exact hb)
    obtain ⟨g1, g2, g3⟩ := st _ _ _ ih (by omega) (by omega)
    have key : ((run X 0 h).merge (run X h h') (leK K)).drop (i + 1) = ((run X 0 h).drop (i + 1 - frR K X h (i + 1))).merge ((run X h h').drop (frR K X h (i + 1))) (leK K) := by
      rw [g3]
      simp only [run_get, leK, decide_eq_true_eq, Nat.zero_add]
      rw [frR_succ]
      unfold KL
      by_cases c : (K (X (h + frR K X h i))).toNat < (K (X (i - frR K X h i))).toNat
      · simp only [c, Nat.not_le.mpr c, ↓reduceIte, show i + 1 - (frR K X h i + 1) = i - frR K X h i by omega]
      · simp only [c, Nat.le_of_not_lt c, ↓reduceIte, show i + 1 - frR K X h i = i - frR K X h i + 1 by omega]
    refine ⟨key, fun hi' ↦ ?_⟩
    have hf' := frR_le (K := K) (X := X) h (i + 1)
    obtain ⟨g1, g2, -⟩ := st _ _ _ key (by omega) (by omega)
    refine ⟨g1, g2.trans ?_⟩
    simp only [run_get, leK, decide_eq_true_eq, KL, Nat.zero_add]
    split <;> split <;> first | rfl | omega

private theorem trK : ∀ x y z, leK K x y → leK K y z → leK K x z := fun x y z h1 h2 ↦ by simp only [leK, decide_eq_true_eq] at *; omega
private theorem ttK : ∀ x y, leK K x y || leK K y x := fun x y ↦ by simp only [leK, Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem back (hh : h ≤ h') (sl : Srt K (run X 0 h)) (sr : Srt K (run X h h')) : ∀ i ≤ h,
    ((run X 0 h).merge (run X h h') (leK K)).take (h + h' - i) = ((run X 0 h).take (h - (i - bkR K X h h' i))).merge ((run X h h').take (h' - bkR K X h h' i)) (leK K) ∧
    (i < h → ∃ hi, ((run X 0 h).merge (run X h h') (leK K))[h + h' - 1 - i]'hi =
      if KL K X (h + (h' - 1 - bkR K X h h' i)) (h - 1 - (i - bkR K X h h' i)) then X (h - 1 - (i - bkR K X h h' i)) else X (h + (h' - 1 - bkR K X h h' i))) := by
  have hlen : ((run X 0 h).merge (run X h h') (leK K)).length = h + h' := by rw [List.length_merge, run_length, run_length]
  have st := fun (a b j : Nat) (hj : j ≤ h + h') (hM : ((run X 0 h).merge (run X h h') (leK K)).take j = ((run X 0 h).take a).merge ((run X h h').take b) (leK K)) (ha : 0 < a) (ha' : a ≤ h) (hb : 0 < b) (hb' : b ≤ h') ↦
      ProverAsm.Model.Sort.merge_back (le := leK K) trK ttK (sl.key.imp decide_eq_true) (sr.key.imp decide_eq_true) (by rw [hlen]; exact hj) hM ha (by rw [run_length]; exact ha') hb (by rw [run_length]; exact hb')
  have el : ∀ i, i < h → ((run X 0 h).merge (run X h h') (leK K)).take (h + h' - i) = ((run X 0 h).take (h - (i - bkR K X h h' i))).merge ((run X h h').take (h' - bkR K X h h' i)) (leK K) →
      ∃ hi, ((run X 0 h).merge (run X h h') (leK K))[h + h' - 1 - i]'hi = if KL K X (h + (h' - 1 - bkR K X h h' i)) (h - 1 - (i - bkR K X h h' i)) then X (h - 1 - (i - bkR K X h h' i)) else X (h + (h' - 1 - bkR K X h h' i)) := fun i hi hM ↦ by
    have hf := bkR_le (K := K) (X := X) h h' i
    obtain ⟨g1, g2, -⟩ := st _ _ _ (by omega) hM (by omega) (by omega) (by omega) (by omega)
    refine ⟨by rw [hlen]; omega, ?_⟩
    have e : h + h' - 1 - i = h + h' - i - 1 := by omega
    simp only [e]
    refine g2.trans ?_
    simp only [run_get, leK, decide_eq_true_eq, KL, Nat.zero_add, show h - (i - bkR K X h h' i) - 1 = h - 1 - (i - bkR K X h h' i) by omega, show h' - bkR K X h h' i - 1 = h' - 1 - bkR K X h h' i by omega]
    split <;> split <;> first | rfl | omega
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : ((run X 0 h).merge (run X h h') (leK K)).take (h + h' - 0) = ((run X 0 h).take (h - (0 - bkR K X h h' 0))).merge ((run X h h').take (h' - bkR K X h h' 0)) (leK K) := by
      simp only [bkR, Nat.sub_zero]
      rw [List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _), List.take_of_length_le (by rw [run_length]; exact Nat.le_refl _), List.take_of_length_le (by rw [run_length]; exact Nat.le_refl _)]
    exact ⟨h0, fun hi ↦ el 0 hi h0⟩
  | succ i ih =>
    intro hi
    have hf := bkR_le (K := K) (X := X) h h' i
    obtain ⟨hM, -⟩ := ih (by omega)
    obtain ⟨g1, -, g3⟩ := st _ _ _ (by omega) hM (by omega) (by omega) (by omega) (by omega)
    have key : ((run X 0 h).merge (run X h h') (leK K)).take (h + h' - (i + 1)) = ((run X 0 h).take (h - (i + 1 - bkR K X h h' (i + 1)))).merge ((run X h h').take (h' - bkR K X h h' (i + 1))) (leK K) := by
      rw [show h + h' - (i + 1) = h + h' - i - 1 by omega, g3]
      simp only [run_get, leK, decide_eq_true_eq, Nat.zero_add, show h - (i - bkR K X h h' i) - 1 = h - 1 - (i - bkR K X h h' i) by omega, show h' - bkR K X h h' i - 1 = h' - 1 - bkR K X h h' i by omega]
      rw [bkR_succ]
      unfold KL
      by_cases c : (K (X (h + (h' - 1 - bkR K X h h' i)))).toNat < (K (X (h - 1 - (i - bkR K X h h' i)))).toNat
      · simp only [c, Nat.not_le.mpr c, ↓reduceIte, show h - (i + 1 - bkR K X h h' i) = h - 1 - (i - bkR K X h h' i) by omega]
      · simp only [c, Nat.le_of_not_lt c, ↓reduceIte, show i + 1 - (bkR K X h h' i + 1) = i - bkR K X h h' i by omega, show h' - (bkR K X h h' i + 1) = h' - 1 - bkR K X h h' i by omega]
    exact ⟨key, fun hi' ↦ el _ hi' key⟩

/-- **The merge from both ends** of two sorted runs of `h` and `h'` words, `h'` being `h` or one more: what it writes in `h` steps is the merge, and the two ends meet, or leave the one word in the middle. -/
theorem bidi (hh : h ≤ h') (hh' : h' ≤ h + 1) (hst : Stb K (run X 0 h ++ run X h h')) (sl : Srt K (run X 0 h)) (sr : Srt K (run X h h')) :
    let M := (run X 0 h).merge (run X h h') (leK K)
    Srt K M ∧ M.Perm (run X 0 h ++ run X h h') ∧ M.length = h + h' ∧
    (∀ i < h, M[i]? = some (if KL K X (h + frR K X h i) (i - frR K X h i) then X (h + frR K X h i) else X (i - frR K X h i))) ∧
    (∀ i < h, M[h + h' - 1 - i]? = some (if KL K X (h + (h' - 1 - bkR K X h h' i)) (h - 1 - (i - bkR K X h h' i)) then X (h - 1 - (i - bkR K X h h' i)) else X (h + (h' - 1 - bkR K X h h' i)))) ∧
    h - frR K X h h ≤ bkR K X h h' h ∧ frR K X h h + bkR K X h h' h ≤ h' ∧
    (h' = h + 1 → M[h]? = some (if h - frR K X h h < bkR K X h h' h then X (h - frR K X h h) else X (h + frR K X h h))) := by
  intro M
  obtain ⟨m1, m2⟩ := merge_srt hst sl sr
  have m1 : Srt K M := m1
  have m2 : M.Perm _ := m2
  have hlen : M.length = h + h' := by rw [List.length_merge, run_length, run_length]
  have hfr := frR_le (K := K) (X := X) h h
  have hbk := bkR_le (K := K) (X := X) h h' h
  have f := (front (K := K) (X := X) hh h (Nat.le_refl _)).1
  have b := (back hh sl sr h (Nat.le_refl _)).1
  rw [show h + h' - h = h' by omega, show h - (h - bkR K X h h' h) = bkR K X h h' h by omega] at b
  have nd := hst.nodup
  have inj : ∀ i j, i < h + h' → j < h + h' → X i = X j → i = j := by
    have e : run X 0 h ++ run X h h' = (List.range (h + h')).map X := by simp only [run, List.range_add, List.map_append, List.map_map, Nat.zero_add]; rfl
    rw [e] at nd
    intro i j hi hj he
    exact (List.pairwise_iff_getElem.mp nd |> fun p ↦ by
      rcases Nat.lt_trichotomy i j with h1 | h1 | h1
      · exact absurd he (by have := p i j (by simpa using hi) (by simpa using hj) h1; simpa only [List.getElem_map, List.getElem_range] using this)
      · exact h1
      · exact absurd he.symm (by have := p j i (by simpa using hj) (by simpa using hi) h1; simpa only [List.getElem_map, List.getElem_range] using this))
  have mD : ∀ j < h + h', X j ∈ M.drop h ↔ (h - frR K X h h ≤ j ∧ j < h) ∨ h + frR K X h h ≤ j := fun j hj ↦ by
    rw [f, (List.merge_perm_append _).mem_iff, List.mem_append, List.mem_iff_getElem, List.mem_iff_getElem]
    simp only [List.getElem_drop, run_get, List.length_drop, run_length, Nat.zero_add]
    constructor
    · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩) <;> (have := inj _ _ (by omega) hj e; omega)
    · rintro (h1 | h1)
      · exact .inl ⟨j - (h - frR K X h h), by omega, by congr 1; omega⟩
      · exact .inr ⟨j - (h + frR K X h h), by omega, by congr 1; omega⟩
  have mT : ∀ j < h + h', X j ∈ M.take h' ↔ j < bkR K X h h' h ∨ (h ≤ j ∧ j < h + (h' - bkR K X h h' h)) := fun j hj ↦ by
    rw [b, (List.merge_perm_append _).mem_iff, List.mem_append, List.mem_iff_getElem, List.mem_iff_getElem]
    simp only [List.getElem_take, run_get, List.length_take, run_length, Nat.zero_add]
    constructor
    · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩) <;> (have := inj _ _ (by omega) hj e; omega)
    · rintro (h1 | h1)
      · exact .inl ⟨j, by omega, rfl⟩
      · exact .inr ⟨j - h, by omega, by congr 1; omega⟩
  have hall : ∀ j < h + h', X j ∈ M := fun j hj ↦ m2.symm.subset (by
    rw [List.mem_append]
    rcases Nat.lt_or_ge j h with h1 | h1
    · exact .inl (List.mem_map.mpr ⟨j, List.mem_range.mpr h1, by rw [Nat.zero_add]⟩)
    · exact .inr (List.mem_map.mpr ⟨j - h, List.mem_range.mpr (by omega), by congr 1; omega⟩))
  have cov : ∀ j < h + h', X j ∈ M.take h' ∨ X j ∈ M.drop h := fun j hj ↦ by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (hall j hj)
    rcases Nat.lt_or_ge i h' with h1 | h1
    · exact .inl (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact e⟩)
    · exact .inr (List.mem_iff_getElem.mpr ⟨i - h, by rw [List.length_drop]; omega, by rw [List.getElem_drop, ← e]; congr 1; omega⟩)
  have c1 : h - frR K X h h ≤ bkR K X h h' h := Nat.le_of_not_lt fun hlt ↦ by
    have := cov (bkR K X h h' h) (by omega)
    rw [mT _ (by omega), mD _ (by omega)] at this
    omega
  have c2 : frR K X h h + bkR K X h h' h ≤ h' := Nat.le_of_not_lt fun hlt ↦ by
    have := cov (h + (h' - bkR K X h h' h)) (by omega)
    rw [mT _ (by omega), mD _ (by omega)] at this
    omega
  refine ⟨m1, m2, hlen, fun i hi ↦ ?_, fun i hi ↦ ?_, c1, c2, fun he ↦ ?_⟩
  · obtain ⟨g1, g2⟩ := (front (K := K) (X := X) hh i (by omega)).2 hi
    rw [List.getElem?_eq_getElem g1, g2]
  · obtain ⟨g1, g2⟩ := (back hh sl sr i (by omega)).2 hi
    rw [List.getElem?_eq_getElem g1, g2]
  · have hm : h < M.length := by omega
    rw [List.getElem?_eq_getElem hm]
    obtain ⟨j, hj, e⟩ : ∃ j < h + h', X j = M[h] := by
      have := m2.subset (List.getElem_mem hm)
      rw [List.mem_append] at this
      rcases this with h1 | h1
      · obtain ⟨i, hi, e⟩ := List.mem_map.mp h1; have hi := List.mem_range.mp hi; exact ⟨0 + i, by omega, e⟩
      · obtain ⟨i, hi, e⟩ := List.mem_map.mp h1; have hi := List.mem_range.mp hi; exact ⟨h + i, by omega, e⟩
    have t1 := (mT j hj).mp (by rw [e]; exact List.mem_iff_getElem.mpr ⟨h, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩)
    have t2 := (mD j hj).mp (by rw [e]; exact List.mem_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega, by rw [List.getElem_drop]; rfl⟩)
    rw [← e]
    congr 1
    split
    · congr 1; omega
    · congr 1; omega

end

/-- The orders read the keys of the list's words only. -/
theorem srtK {K' : BitVec 64 → BitVec 64} {l : List (BitVec 64)} (hP : ∀ x ∈ l, K' x = K x) (h : Srt K l) : Srt K' l :=
  List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ by unfold Lt' at h ⊢; rw [hP x hx, hP y hy]; exact h) h
theorem stbK {K' : BitVec 64 → BitVec 64} {l : List (BitVec 64)} (hP : ∀ x ∈ l, K' x = K x) (h : Stb K l) : Stb K' l :=
  List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ by unfold Cells.Ord at h ⊢; rw [hP x hx, hP y hy]; exact h) h

end

#guard_axioms four_srt
#guard_axioms bidi

end ProverAsm.Bus.X64.Sort.Cells
