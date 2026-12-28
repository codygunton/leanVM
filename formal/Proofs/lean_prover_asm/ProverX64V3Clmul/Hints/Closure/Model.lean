module

public import ProverX64V3Clmul.Hints.Closure.Blocks

/-!
# `TABLE`'s closure: the model's table along the loop

`tAt k`: `GPow::new(2^17 - 1)` with the exponents below `k` announced; `tAt (2^17)` is `TABLE`'s
`GPow.dense (2^17 - 1)` (`babyTable_eq`). Each is sound and covers `2^17 - 1` (`tAt_inv`), so no
`note` grows the strides (`note_eq`): the loop never calls `extend`.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open ProverAsm.Model.Hints LeanVM.Parameters

@[expose] public section

/-- `TABLE`'s bound, `2^17 - 1`. -/
abbrev upto : Nat := 131071

/-- The table after the exponents below `k` announced. -/
def tAt (k : Nat) : GPow := (List.range k).foldl GPow.note (GPow.new upto)

end

public section

theorem tAt_zero : tAt 0 = GPow.new upto := by
  simp only [tAt, List.range_zero, List.foldl_nil]

/-- A fold over `range (k + 1)`, its last step apart; stated for any start so that the kernel never
meets `GPow.new upto` itself. -/
theorem foldl_range_succ {α : Type} (f : α → Nat → α) (a : α) (k : Nat) :
    (List.range (k + 1)).foldl f a = f ((List.range k).foldl f a) k := by
  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem tAt_succ (k : Nat) : tAt (k + 1) = (tAt k).note k :=
  foldl_range_succ GPow.note (GPow.new upto) k

theorem babyTable_eq : babyTable = tAt 131072 := by
  rw [babyTable_def, GPow.dense, tAt, show (2 : Nat) ^ 17 - 1 = upto from rfl,
    show upto + 1 = 131072 from rfl]

/-- **The table along the loop is sound**, covers `2^17 - 1` and has more than `2047` strides. -/
theorem tAt_inv : ∀ k, k ≤ 131072 → (tAt k).Inv ∧ (tAt k).covers upto = true
  | 0, _ => by
    obtain ⟨h1, h2, -⟩ := GPow.Inv.new (upto := upto)
      (by rw [maxIndex_eq]; show (131071 : Nat) < 2 ^ 30; omega)
    rw [tAt_zero]
    exact ⟨h1, h2⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := tAt_inv k (by omega)
    obtain ⟨r1, r2, -, -⟩ := h1.note (k := k) (by rw [maxIndex_eq]; omega)
    rw [tAt_succ]
    exact ⟨r1, r2 _ h2⟩

theorem strides_gt {t : GPow} (h : t.covers upto = true) : 2047 < t.strides.size := by
  rw [GPow.covers_iff] at h
  omega

/-- A table that covers `k` does not grow. -/
theorem growTo_of_covers {t : GPow} {k : Nat} (h : t.covers k = true) : t.growTo k = t := by
  rw [GPow.covers_iff] at h
  unfold GPow.growTo
  rw [stride_eq]
  simp only [show ¬ t.strides.size ≤ k / 64 by omega, ↓reduceIte]

/-- **`note` on a covered exponent**: `g^k` indexed if new. -/
theorem note_eq {t : GPow} {k : Nat} (h : t.covers k = true) :
    t.note k = if (t.index.find (t.pow k)).isNone then
      { t with index := t.index.insert (t.pow k) k } else t := by
  rw [GPow.note.eq_1]
  simp only [growTo_of_covers h]

/-- `pow k`, the stride times the first power. -/
theorem pow_eq (t : GPow) (k : Nat) : t.pow k = t.strides[k / 64]! * t.first[k % 64]! := by
  rw [GPow.pow, stride_eq]

end

end ProverX64V3Clmul.Hints.ClosureProof
