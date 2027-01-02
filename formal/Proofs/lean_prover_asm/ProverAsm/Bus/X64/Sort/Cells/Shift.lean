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

theorem sub_32 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551584 = x - BitVec.ofNat 64 32 := by rw [BitVec.sub_eq_add_neg]; rfl

theorem sub_32' (x : BitVec 64) : BitVec.ofNat 64 18446744073709551584 + x = x - BitVec.ofNat 64 32 := by rw [BitVec.add_comm, sub_32]
theorem sub_24 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551592 = x - BitVec.ofNat 64 24 := by rw [BitVec.sub_eq_add_neg]; rfl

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

private theorem and1 (z : BitVec 8) : z &&& 1#8 = 0#8 ↔ z.getLsbD 0 = false := by revert z; decide +kernel

private theorem bit0 (w : Nat) : (BitVec.ofNat 64 w).getLsbD 0 = false ↔ w % 2 = 0 := by
  rw [BitVec.getLsbD_ofNat]
  simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_zero, decide_eq_false_iff_not]
  omega

/-- The test of a number's lowest bit. -/
theorem even8 (w : Nat) : cop .eq .W8 (bop .and .W8 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (w % 2 = 0) := by
  show decide (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 w) &&& low .W8 (BitVec.ofNat 64 1))) = low .W8 (BitVec.ofNat 64 0)) = _
  refine decide_eq_decide.mpr (Iff.trans ?_ (bit0 w))
  have e : low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 w) &&& low .W8 (BitVec.ofNat 64 1))) = (BitVec.ofNat 64 w).setWidth 8 &&& 1#8 := by
    apply BitVec.eq_of_toNat_eq; simp [low, ext, Width.bits]
  rw [e]
  refine (and1 _).trans ?_
  rw [BitVec.getLsbD_setWidth]
  simp

/-- The test of the lowest bits of two numbers at once. -/
theorem even_or (w c : Nat) : cop .eq .W8 (bop .and .W8 (bop .or .W32 (uop .trunc .W32 (BitVec.ofNat 64 w)) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (w % 2 = 0 ∧ c % 2 = 0) := by
  show decide (low .W8 (ext .W8 (low .W8 (ext .W32 (low .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 w))) ||| low .W32 (BitVec.ofNat 64 c))) &&& low .W8 (BitVec.ofNat 64 1))) = low .W8 (BitVec.ofNat 64 0)) = _
  have e : low .W8 (ext .W8 (low .W8 (ext .W32 (low .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 w))) ||| low .W32 (BitVec.ofNat 64 c))) &&& low .W8 (BitVec.ofNat 64 1))) = ((BitVec.ofNat 64 w ||| BitVec.ofNat 64 c).setWidth 8 &&& 1#8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi : i < 8 := hi
    simp only [low, ext, Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or]
    simp [hi, show i < 32 by omega, show i < 64 by omega]
  refine decide_eq_decide.mpr ?_
  rw [e]
  refine (and1 _).trans ?_
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, ← bit0 w, ← bit0 c]
  simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.or_eq_false_iff]

/-- The limit that a caller computes for `n ≤ 256` words. -/
theorem lim_le {n : Nat} (hn : n ≤ 256) : ∃ e ≤ 16, uop .trunc .W32 (bop .xor .W32 (bop .add .W32 (uop .clz .W64 (BitVec.ofNat 64 n ||| BitVec.ofNat 64 1)) (uop .clz .W64 (BitVec.ofNat 64 n ||| BitVec.ofNat 64 1))) (BitVec.ofNat 64 126)) = BitVec.ofNat 64 e := by
  have h : ∀ n < 257, (uop .trunc .W32 (bop .xor .W32 (bop .add .W32 (uop .clz .W64 (BitVec.ofNat 64 n ||| BitVec.ofNat 64 1)) (uop .clz .W64 (BitVec.ofNat 64 n ||| BitVec.ofNat 64 1))) (BitVec.ofNat 64 126))).toNat ≤ 16 := by decide +kernel
  exact ⟨_, h n (by omega), by simp⟩

end

#guard_axioms and_neg
#guard_axioms lim_le
#guard_axioms shr_nat

end ProverAsm.Bus.X64.Sort.Cells
