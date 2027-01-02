module

public import ProverAsm.Bus.X64.Sort.SmallB.Fn
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: a stable partition

`l` words go one by one into the scratch: a word that goes to the left part (`L`) to the next place from the front, any other to the next place from the back. `lp L i`: how many of the first `i` went to the left; `dst`: the place of word `i`.
`PL`: after `i` words. `left_part`, `right_part`: the left part in its order, and the right part from the back in its order, are the two filters of the words.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells

@[expose] public section

/-- How many of the first `i` words go to the left. -/
def lp (L : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => if L i then lp L i + 1 else lp L i

/-- The place in the scratch of word `i` of `l`. -/
def dst (L : Nat → Bool) (l i : Nat) : Nat := if L i then lp L i else l - 1 - (i - lp L i)

/-- **After `i` of the `l` words** from `p`, from the state `B0`. -/
structure PL (L : Nat → Bool) (B0 B : Abs) (p l i : Nat) : Prop where
  pt : ∀ t < i, B.M (.b (dst L l t)) = B0.M (.v (p + t))
  o : ∀ x, (∀ j < l, x ≠ .b j) → B.M x = B0.M x

end

public section

variable {L : Nat → Bool} {B0 B C : Abs} {p l i t : Nat}

theorem lp_succ (i : Nat) : lp L (i + 1) = if L i then lp L i + 1 else lp L i := rfl

theorem lp_step (i : Nat) : lp L i ≤ lp L (i + 1) ∧ lp L (i + 1) ≤ lp L i + 1 := by rw [lp_succ]; split <;> omega

theorem lp_le : ∀ i, lp L i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by have := lp_le i; have := lp_step (L := L) i; omega

theorem lp_mono : ∀ {b a : Nat}, a ≤ b → lp L a ≤ lp L b
  | 0, a, h => by rw [show a = 0 by omega]; exact Nat.le_refl _
  | b + 1, a, h => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · exact Nat.le_trans (lp_mono (by omega)) (lp_step b).1
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

/-- The words to the right, counted the same way. -/
theorem rp_mono : ∀ {b a : Nat}, a ≤ b → a - lp L a ≤ b - lp L b
  | 0, a, h => by rw [show a = 0 by omega]; exact Nat.le_refl _
  | b + 1, a, h => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := rp_mono (b := b) (a := a) (by omega); have := lp_step (L := L) b; have := lp_le (L := L) b; omega
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

theorem dst_lt (h : i < l) : dst L l i < l := by have := lp_le (L := L) i; unfold dst; split <;> omega

theorem dst_ne (h1 : t < i) (h2 : i < l) : dst L l t ≠ dst L l i := by
  have a1 := lp_le (L := L) i
  have a2 := lp_le (L := L) t
  have a3 := lp_mono (L := L) (show t + 1 ≤ i from h1)
  have a4 := rp_mono (L := L) (show t + 1 ≤ i from h1)
  have a5 := lp_le (L := L) (t + 1)
  have a6 := lp_succ (L := L) t
  unfold dst
  by_cases c1 : L t <;> by_cases c2 : L i <;> simp only [c1, c2, ↓reduceIte, Bool.false_eq_true] at a6 ⊢ <;> omega

/-- **One more word.** -/
theorem PL.one (h : PL L B0 B p l i) (hi : i < l) (hM : ∀ x, C.M x = if x = .b (dst L l i) then B0.M (.v (p + i)) else B.M x) : PL L B0 C p l (i + 1) := by
  refine ⟨fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hM]
    by_cases e : t = i
    · subst e; rw [ite_eq_left rfl]
    · rw [ite_eq_right (by simp only [Loc.b.injEq]; exact dst_ne (by omega) hi)]; exact h.pt t (by omega)
  · rw [hM, ite_eq_right (hx _ (dst_lt hi))]; exact h.o x hx

/-- **Four more words.** -/
theorem PL.four (h : PL L B0 B p l i) (hi : i + 3 < l)
    (hM : ∀ x, C.M x = if x = .b (dst L l (i + 3)) then B0.M (.v (p + (i + 3))) else if x = .b (dst L l (i + 2)) then B0.M (.v (p + (i + 2))) else if x = .b (dst L l (i + 1)) then B0.M (.v (p + (i + 1))) else if x = .b (dst L l i) then B0.M (.v (p + i)) else B.M x) :
    PL L B0 C p l (i + 4) := by
  have h1 := h.one (C := { B with M := fun x ↦ if x = .b (dst L l i) then B0.M (.v (p + i)) else B.M x }) (by omega) fun _ ↦ rfl
  have h2 := h1.one (C := { B with M := fun x ↦ if x = .b (dst L l (i + 1)) then B0.M (.v (p + (i + 1))) else if x = .b (dst L l i) then B0.M (.v (p + i)) else B.M x }) (by omega) fun _ ↦ rfl
  have h3 := h2.one (C := { B with M := fun x ↦ if x = .b (dst L l (i + 2)) then B0.M (.v (p + (i + 2))) else if x = .b (dst L l (i + 1)) then B0.M (.v (p + (i + 1))) else if x = .b (dst L l i) then B0.M (.v (p + i)) else B.M x }) (by omega) fun _ ↦ rfl
  exact h3.one (by omega) hM

/-- The left part, in its order. -/
theorem left_part {F X : Nat → BitVec 64} {q : BitVec 64 → Bool} (hL : ∀ i, L i = q (X i)) (h : ∀ t < l, F (dst L l t) = X t) : ∀ i ≤ l, (List.range (lp L i)).map F = ((List.range i).map X).filter q
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := left_part hL h i (by omega)
    have h1 := h i (by omega)
    unfold dst at h1
    rw [List.range_succ, List.map_append, List.filter_append, ← ih, lp_succ, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, ← hL i]
    by_cases c : L i
    · simp only [c, ↓reduceIte] at h1 ⊢
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, h1]
    · simp only [c, ↓reduceIte, Bool.false_eq_true, List.append_nil]

/-- The right part, read from the back, in its order. -/
theorem right_part {F X : Nat → BitVec 64} {q : BitVec 64 → Bool} (hL : ∀ i, L i = q (X i)) (h : ∀ t < l, F (dst L l t) = X t) : ∀ i ≤ l, (List.range (i - lp L i)).map (fun t ↦ F (l - 1 - t)) = ((List.range i).map X).filter fun x ↦ !q x
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := right_part hL h i (by omega)
    have h1 := h i (by omega)
    have h2 := lp_le (L := L) i
    unfold dst at h1
    rw [List.range_succ, List.map_append, List.filter_append, ← ih, lp_succ, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, ← hL i]
    by_cases c : L i
    · simp only [c, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.append_nil]
      rw [show i + 1 - (lp L i + 1) = i - lp L i by omega]
    · simp only [c, ↓reduceIte, Bool.false_eq_true, Bool.not_false] at h1 ⊢
      rw [show i + 1 - lp L i = i - lp L i + 1 by omega, List.range_succ, List.map_append, List.map_cons, List.map_nil, h1]

/-- The parts with the words: a permutation. -/
theorem parts_perm {q : BitVec 64 → Bool} : ∀ l : List (BitVec 64), (l.filter q ++ l.filter fun x ↦ !q x).Perm l
  | [] => List.Perm.refl _
  | x :: l => by
    have ih := parts_perm (q := q) l
    by_cases c : q x
    · simp only [List.filter_cons, c, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]; exact ih.cons x
    · simp only [List.filter_cons, c, ↓reduceIte, Bool.false_eq_true, Bool.not_false]
      exact List.perm_middle.trans (ih.cons x)

section
variable {K : BitVec 64 → BitVec 64} {X : Nat → BitVec 64} {P : BitVec 64}

/-- The flags of the partition by "below the pivot", as numbers. -/
theorem lt_flag (hL : ∀ i, L i = decide ((K (X i)).toNat < P.toNat)) (i : Nat) : (if (K (X i)).toNat < P.toNat then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (lp L (i + 1) - lp L i) ∧ dst L l i = if (K (X i)).toNat < P.toNat then lp L i else l - 1 - (i - lp L i) := by
  have e := lp_succ (L := L) i
  unfold dst
  rw [hL i] at e ⊢
  by_cases c : (K (X i)).toNat < P.toNat
  · simp only [c, decide_true, ↓reduceIte] at e ⊢; rw [e]; exact ⟨by congr 1; omega, trivial⟩
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte] at e ⊢; rw [e]; exact ⟨by congr 1; omega, trivial⟩

/-- The flags of the partition by "not above the pivot". -/
theorem le_flag (hL : ∀ i, L i = !decide (P.toNat < (K (X i)).toNat)) (i : Nat) : (if P.toNat < (K (X i)).toNat then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (1 - (lp L (i + 1) - lp L i)) ∧ dst L l i = if P.toNat < (K (X i)).toNat then l - 1 - (i - lp L i) else lp L i := by
  have e := lp_succ (L := L) i
  unfold dst
  rw [hL i] at e ⊢
  by_cases c : P.toNat < (K (X i)).toNat
  · simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e ⊢; rw [e]; exact ⟨by congr 1; omega, trivial⟩
  · simp only [c, decide_false, Bool.not_false, ↓reduceIte] at e ⊢; rw [e]; exact ⟨by congr 1; omega, trivial⟩

end

/-- The address of a word's new place, as the code computes it: from the front if `c`, else from the back. -/
theorem put_at (c : Prop) [Decidable c] {b : BitVec 64} {l i t n n' : Nat} (hn : n' = n) (h1 : n ≤ i + t) (h2 : i + t < l) :
    (if c then b else b + BitVec.ofNat 64 (8 * (l - i)) - BitVec.ofNat 64 (8 * (t + 1))) + BitVec.ofNat 64 n' * 8#64 = b + BitVec.ofNat 64 (8 * if c then n else l - 1 - (i + t - n)) := by
  subst hn; split <;> adi
theorem put_at' (c : Prop) [Decidable c] {b : BitVec 64} {l i t n n' : Nat} (hn : n' = n) (h1 : n ≤ i + t) (h2 : i + t < l) :
    (if c then b + BitVec.ofNat 64 (8 * (l - i)) - BitVec.ofNat 64 (8 * (t + 1)) else b) + BitVec.ofNat 64 n' * 8#64 = b + BitVec.ofNat 64 (8 * if c then l - 1 - (i + t - n) else n) := by
  subst hn; split <;> adi

/-- The count as the code makes it: one more, minus the flag of a word that goes to the right. -/
theorem cnt_le (a b : Nat) (h1 : a ≤ b) (h2 : b ≤ a + 1) : BitVec.ofNat 64 a - 18446744073709551615#64 - BitVec.ofNat 64 (1 - (b - a)) = BitVec.ofNat 64 b := by
  have e : 18446744073709551615#64 = BitVec.ofInt 64 (-1) := rfl
  rw [e, oN, oN, oN, oI_sub, oI_sub]
  congr 1; omega

/-- A word's address as a number. -/
theorem addr_nat {v : BitVec 64} {N a : Nat} (hv : v.toNat + 8 * N < 2 ^ 64) (ha : a ≤ N) : (v + BitVec.ofNat 64 (8 * a)).toNat = v.toNat + 8 * a := toNat_add_ofNat _ _ (by omega)

end

#guard_axioms PL.four
#guard_axioms left_part
#guard_axioms right_part

end ProverAsm.Bus.X64.Sort.QsB
