module

public import ProverAsm.Bus.X64.Sort.Cells.Adi
import ProverAsm.Heavy

/-!
# Shifts, masks and counts of small numbers

The values of the code's shifts and masks of a number `n`, as numbers.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem ofN_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this, congrArg _⟩

theorem low64 (x : BitVec 64) : low .W64 x = x := BitVec.setWidth_eq x
theorem ext64 (x : BitVec 64) : ext .W64 x = x := BitVec.setWidth_eq x

private theorem count (j : Nat) (hj : j < 64) : shiftCount .W64 (BitVec.ofNat 64 j) = j := by
  have : ∀ j < 64, shiftCount .W64 (BitVec.ofNat 64 j) = j := by decide
  exact this j hj

theorem oI_z (x : BitVec 64) {a : Int} (h : a = 0) : x = x + BitVec.ofInt 64 a := by subst h; exact (BitVec.add_zero x).symm
/-- `adi`, where one side may be the address itself. -/
macro "adz" : tactic => `(tactic| (simp only [oN, oI_add, oI_sub, oI_mul, oI_neg, BitVec.add_assoc, oI_subx]; first | (refine oI_eq _ ?_; omega) | (refine oI_z _ ?_; omega) | (refine (oI_z _ ?_).symm; omega)))

/-- A shift to the right divides. -/
theorem shr_nat {n j : Nat} (hn : n < 2 ^ 64) (hj : j < 64) : bop .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (n / 2 ^ j) := by
  show ext .W64 ((low .W64 (BitVec.ofNat 64 n)).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 j))) = _
  rw [count j hj, low64, ext64]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 n >>> j).toNat = _
  have := Nat.div_le_self n (2 ^ j)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this hn)).symm

/-- A shift to the left multiplies. -/
theorem shl_mul (x : BitVec 64) {j : Nat} (hj : j < 64) : bop .shl .W64 x (BitVec.ofNat 64 j) = x * BitVec.ofNat 64 (2 ^ j) := by
  show ext .W64 (low .W64 x <<< shiftCount .W64 (BitVec.ofNat 64 j)) = _
  rw [count j hj, low64, ext64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)]

/-- The mask `-2 ^ j`. -/
theorem and_neg (n j : Nat) (hj : j < 64) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ j) = BitVec.ofNat 64 (2 ^ j * (n / 2 ^ j)) := by
  have hp : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have e : BitVec.ofNat 64 (2 ^ 64 - 2 ^ j) = ~~~ (BitVec.ofNat 64 (2 ^ j - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have := Nat.two_pow_pos j
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < j
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

end

#guard_axioms and_neg
#guard_axioms shr_nat

end ProverAsm.Bus.X64.Sort.Cells
