module

public import ProverAsm.Model.Merkle.Complete.Groups

/-!
# `rows` of a codeword that keeps nothing: the list facts of `subs.dedup()`

`kept ys i` is the list of the numbers kept among the first `i` of `ys`: `dedupAdjacent`. `bufF ys i` is the block then:
the kept numbers, and `ys` from there on.
-/

namespace ProverAsm.Commit.X64.Rows

open ProverAsm.Model.Merkle (dedupAdjacent)

@[expose] public section

/-- `dedupAdjacent` of two more numbers. -/
theorem dedupAdjacent_snoc (a x : Nat) : ∀ l : List Nat,
    dedupAdjacent (l ++ [a, x]) = dedupAdjacent (l ++ [a]) ++ if a = x then [] else [x]
  | [] => by by_cases h : a = x <;> simp [dedupAdjacent, h]
  | [b] => by
    have ih := dedupAdjacent_snoc a x []
    simp only [List.nil_append] at ih
    show dedupAdjacent (b :: a :: [x]) = dedupAdjacent [b, a] ++ _
    simp only [dedupAdjacent] at ih ⊢
    rw [ih]
    split <;> simp
  | b :: c :: l => by
    have ih := dedupAdjacent_snoc a x (c :: l)
    simp only [List.cons_append] at ih ⊢
    simp only [dedupAdjacent]
    rw [ih]
    split <;> simp

/-- The numbers kept among the first `i`. -/
def kept (ys : List Nat) (i : Nat) : List Nat := dedupAdjacent (ys.take i)

/-- The block, with the first `i` numbers read. -/
def bufF (ys : List Nat) (i t : Nat) : Nat := (kept ys i ++ ys.drop (kept ys i).length).getD t 0

variable {ys : List Nat} {i : Nat}

theorem take_snoc' (h : i < ys.length) : ys.take (i + 1) = ys.take i ++ [ys.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem kept_one (h : 0 < ys.length) : kept ys 1 = [ys.getD 0 0] := by
  rw [kept, take_snoc' h, List.take_zero, List.nil_append]
  rfl

/-- One number more. -/
theorem kept_succ (h1 : 1 ≤ i) (hi : i < ys.length) :
    kept ys (i + 1) = kept ys i ++ if ys.getD (i - 1) 0 = ys.getD i 0 then [] else [ys.getD i 0] := by
  have e : ys.take i = ys.take (i - 1) ++ [ys.getD (i - 1) 0] := by
    have := take_snoc' (ys := ys) (i := i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  rw [kept, take_snoc' hi, e, List.append_assoc, List.singleton_append, dedupAdjacent_snoc, ← e]
  rfl

theorem kept_dup (h1 : 1 ≤ i) (hi : i < ys.length) (h : ys.getD (i - 1) 0 = ys.getD i 0) :
    kept ys (i + 1) = kept ys i := by rw [kept_succ h1 hi, ite_eq_left h, List.append_nil]

theorem kept_new (h1 : 1 ≤ i) (hi : i < ys.length) (h : ys.getD (i - 1) 0 ≠ ys.getD i 0) :
    kept ys (i + 1) = kept ys i ++ [ys.getD i 0] := by rw [kept_succ h1 hi, ite_eq_right h]

/-- The kept numbers are one or more, no more than those read, and the last is the last read. -/
theorem kept_facts : ∀ i, 1 ≤ i → i ≤ ys.length → 1 ≤ (kept ys i).length ∧ (kept ys i).length ≤ i ∧
    (kept ys i).getD ((kept ys i).length - 1) 0 = ys.getD (i - 1) 0
  | 0, h, _ => absurd h (by decide)
  | 1, _, h => by rw [kept_one h]; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  | i + 2, _, h => by
    obtain ⟨h1, h2, h3⟩ := kept_facts (i + 1) (by omega) (by omega)
    by_cases he : ys.getD (i + 1 - 1) 0 = ys.getD (i + 1) 0
    · rw [kept_dup (by omega) (by omega) he]
      exact ⟨h1, by omega, h3.trans he⟩
    · rw [kept_new (by omega) (by omega) he, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl

/-- The block from the kept numbers on: `ys`. -/
theorem bufF_hi {t : Nat} (h : (kept ys i).length ≤ t) : bufF ys i t = ys.getD t 0 := by
  rw [bufF, List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getElem?_drop,
    Nat.add_sub_cancel' h, ← List.getD_eq_getElem?_getD]

theorem bufF_lo {t : Nat} (h : t < (kept ys i).length) : bufF ys i t = (kept ys i).getD t 0 := by
  rw [bufF, List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

/-- The last kept number, in the block. -/
theorem bufF_last (h1 : 1 ≤ i) (hi : i ≤ ys.length) : bufF ys i ((kept ys i).length - 1) = ys.getD (i - 1) 0 := by
  obtain ⟨h2, -, h3⟩ := kept_facts i h1 hi
  rw [bufF_lo (by omega), h3]

theorem bufF_dup (h1 : 1 ≤ i) (hi : i < ys.length) (h : ys.getD (i - 1) 0 = ys.getD i 0) :
    bufF ys (i + 1) = bufF ys i := by
  funext t
  rw [bufF, bufF, kept_dup h1 hi h]

/-- A new number is written after the kept ones. -/
theorem bufF_new (h1 : 1 ≤ i) (hi : i < ys.length) (h : ys.getD (i - 1) 0 ≠ ys.getD i 0) (t : Nat) :
    bufF ys (i + 1) t = if t = (kept ys i).length then ys.getD i 0 else bufF ys i t := by
  have hk := kept_new h1 hi h
  have hl : (kept ys (i + 1)).length = (kept ys i).length + 1 := by rw [hk]; simp
  split
  · next he =>
    subst he
    rw [bufF_lo (by omega), hk, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · next he =>
    rcases Nat.lt_or_ge t (kept ys i).length with h2 | h2
    · rw [bufF_lo (by omega), bufF_lo h2, hk, List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
        ← List.getD_eq_getElem?_getD]
    · rw [bufF_hi (by omega), bufF_hi h2]

/-- While no number is a duplicate, the block is `ys`. -/
theorem bufF_all (h : (kept ys i).length = i) (h1 : kept ys i = ys.take i) (t : Nat) : bufF ys i t = ys.getD t 0 := by
  rcases Nat.lt_or_ge t (kept ys i).length with h2 | h2
  · rw [bufF_lo h2, h1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
  · exact bufF_hi h2

theorem bufF_lt {B : Nat} (hB : 0 < B) (h : ∀ y ∈ ys, y < B) (t : Nat) : bufF ys i t < B := by
  rw [bufF, List.getD_eq_getElem?_getD]
  rcases hq : (kept ys i ++ ys.drop (kept ys i).length)[t]? with _ | y
  · exact hB
  · have hm := List.mem_of_getElem? hq
    rcases List.mem_append.mp hm with hm | hm
    · exact h y (List.mem_of_mem_take (ProverAsm.Model.Merkle.mem_dedupAdjacent.mp hm))
    · exact h y (List.mem_of_mem_drop hm)

end

end ProverAsm.Commit.X64.Rows
