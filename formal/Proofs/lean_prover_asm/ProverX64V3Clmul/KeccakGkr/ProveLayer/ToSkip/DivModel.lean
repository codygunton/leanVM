module

public import ProverAsm.Model.KeccakGkr.Power.Barrett
public import Mathlib.Tactic.IntervalCases

/-!
# The long division of `PowerField::new` on words

`wOf D k`: word `k` of the number `D`. `wOf_step`: the words of the dividend after a step that subtracts; `wOf_quot`: those of the quotient.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open ProverAsm.Model.KeccakGkr.Power

@[expose] public section

/-- Word `k` of `D`. -/
def wOf (D k : Nat) : BitVec 64 := BitVec.ofNat 64 (D >>> (64 * k))

/-- Word `j` of `m` shifted by `r < 64` bits, `m`'s words `f`. -/
def shW (f : Nat → BitVec 64) (r : Nat) : Nat → BitVec 64
  | 0 => f 0 <<< r
  | j + 1 => f (j + 1) <<< r ^^^ f j >>> (64 - r)

end

public section

theorem wOf_bit (D k : Nat) {i : Nat} (hi : i < 64) : (wOf D k).getLsbD i = D.testBit (64 * k + i) := by
  rw [wOf, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and]

theorem wOf_ext {D k : Nat} {v : BitVec 64} (h : ∀ i < 64, D.testBit (64 * k + i) = v.getLsbD i) : wOf D k = v :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ (wOf_bit D k hi).trans (h i hi)

theorem wOf_xor (x y k : Nat) : wOf (x ^^^ y) k = wOf x k ^^^ wOf y k := wOf_ext fun i hi ↦ by
  rw [Nat.testBit_xor, BitVec.getLsbD_xor, wOf_bit _ _ hi, wOf_bit _ _ hi]

theorem wOf_or (x y k : Nat) : wOf (x ||| y) k = wOf x k ||| wOf y k := wOf_ext fun i hi ↦ by
  rw [Nat.testBit_or, BitVec.getLsbD_or, wOf_bit _ _ hi, wOf_bit _ _ hi]

theorem wOf_one (b k : Nat) : wOf (1 <<< b) k = if k = b / 64 then BitVec.ofNat 64 (2 ^ (b % 64)) else 0 := wOf_ext fun i hi ↦ by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  split
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_true hi, Bool.true_and]
    exact decide_eq_decide.mpr (by omega)
  · refine Eq.trans ?_ BitVec.getLsbD_zero.symm
    exact decide_eq_false (by omega)

/-- The words of a shifted number. -/
theorem wOf_shl (m : Nat) {sh : Nat} (k : Nat) : wOf (m <<< sh) k = if k < sh / 64 then 0 else shW (wOf m) (sh % 64) (k - sh / 64) := wOf_ext fun i hi ↦ by
  rw [Nat.testBit_shiftLeft]
  split
  · refine Eq.trans ?_ BitVec.getLsbD_zero.symm
    rw [decide_eq_false (by omega), Bool.false_and]
  · rename_i h
    obtain ⟨j, hj⟩ : ∃ j, k - sh / 64 = j := ⟨_, rfl⟩
    rw [hj]
    cases j with
    | zero =>
      rw [shW, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
      by_cases hr : i < sh % 64
      · rw [decide_eq_false (by omega), decide_eq_true hr, Bool.false_and, Bool.not_true, Bool.false_and]
      · rw [decide_eq_true (by omega), decide_eq_false hr, Bool.true_and, Bool.not_false, Bool.true_and, wOf_bit _ _ (by omega)]
        exact congrArg _ (by omega)
    | succ j =>
      rw [shW, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and, decide_eq_true (by omega), Bool.true_and]
      by_cases hr : i < sh % 64
      · rw [decide_eq_true hr, Bool.not_true, Bool.false_and, Bool.false_xor, wOf_bit _ _ (by omega)]
        exact congrArg _ (by omega)
      · rw [decide_eq_false hr, Bool.not_false, Bool.true_and, wOf_bit _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega), Bool.xor_false]
        exact congrArg _ (by omega)

/-- The modulus' words. -/
theorem wOf_mod {m : Nat → Nat} (hm : ∀ k < 3, m k < 2 ^ 64) (k : Nat) : wOf (modulusNat m) k = if k < 3 then BitVec.ofNat 64 (m k) else 0 := wOf_ext fun i hi ↦ by
  have big : ∀ q < 3, ∀ n, 64 ≤ n → (m q).testBit n = false := fun q hq n hn ↦ Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hm q hq) (Nat.pow_le_pow_right (by decide) hn))
  rw [modulusNat, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  split
  · rename_i hk
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    interval_cases k
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), Bool.false_and, Bool.false_and, Bool.or_false, Bool.or_false]
      exact congrArg _ (by omega)
    · rw [big 0 (by decide) _ (by omega), decide_eq_true (by omega), decide_eq_false (by omega), Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
      exact congrArg _ (by omega)
    · rw [big 0 (by decide) _ (by omega), big 1 (by decide) _ (by omega), decide_eq_true (p := 64 * 2 + i ≥ 128) (by omega), Bool.and_false, Bool.true_and, Bool.false_or, Bool.false_or]
      exact congrArg _ (by omega)
  · rw [big 0 (by decide) _ (by omega), big 1 (by decide) _ (by omega), big 2 (by decide) _ (by omega), Bool.and_false, Bool.and_false]
    exact BitVec.getLsbD_zero.symm

/-- **The dividend's words after a step that subtracts.** -/
theorem wOf_step (D m : Nat) {b : Nat} (hb : 192 ≤ b) (k : Nat) :
    wOf (D ^^^ 1 <<< b ^^^ m <<< (b - 192)) k = wOf D k ^^^ (if k = b / 64 then BitVec.ofNat 64 (2 ^ (b % 64)) else 0) ^^^ (if k < b / 64 - 3 then 0 else shW (wOf m) (b % 64) (k - (b / 64 - 3))) := by
  rw [wOf_xor, wOf_xor, wOf_one, wOf_shl, show (b - 192) / 64 = b / 64 - 3 by omega, show (b - 192) % 64 = b % 64 by omega]

/-- **The quotient's words after one.** -/
theorem wOf_quot (Q : Nat) {b : Nat} (hb : 192 ≤ b) (k : Nat) : wOf (Q ||| 1 <<< (b - 192)) k = wOf Q k ||| if k = b / 64 - 3 then BitVec.ofNat 64 (2 ^ (b % 64)) else 0 := by
  rw [wOf_or, wOf_one, show (b - 192) / 64 = b / 64 - 3 by omega, show (b - 192) % 64 = b % 64 by omega]

/-- Barrett's constant, by words. -/
theorem barrett_wOf (m : Nat → Nat) (k : Nat) : (PowerField.ofModulus m).barrett k = (wOf (divLoop (modulusNat m) 193 (2 ^ 384, 0)).2 k).toNat := by
  rw [wOf, BitVec.toNat_ofNat]; rfl

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip
