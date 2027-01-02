module

public import ProverAsm.Whir.Rec.Zero.JobWalks
public import Elf.X64.Sym.Div
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Heavy

/-!
# Numbers in the layouts of the jobs

Products and quotients of the machine for numbers that fit (`mul8_nat`, `add_nat64`, `div_nat`, `mod_nat`), and the rounding up after a division (`up_nat`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights

public section

theorem mul_nat64 (x y : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_mul x y).symm

theorem add_nat64 (x y : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x + y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_add x y).symm

/-- `x + 2 x`, of eights: the bytes of `n` elements of 24 bytes. -/
theorem bytes24 (n : Nat) : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (24 * n) := by
  rw [mul_nat64, mul_nat64, add_nat64]
  congr 1
  omega

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem eq_nat64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  have h := (is_eq (a := BitVec.ofNat 64 x) (b := BitVec.ofNat 64 y) (c := CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) rfl)
  have e : BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := ⟨fun h ↦ by rw [← nat64 hx, h, nat64 hy], fun h ↦ by rw [h]⟩
  rw [e] at h
  exact Bool.eq_iff_iff.mpr (h.symm.trans decide_eq_true_iff.symm)

theorem ult_nat64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, nat64 hx, nat64 hy]

theorem trunc_nat {x : Nat} (h : x < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- The test of a division's width: both numbers are below `2 ^ 32`. -/
theorem short_nat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true) :
    x < 2 ^ 32 ∧ y < 2 ^ 32 := by
  have h := (is_eq h).mpr rfl
  have h := congrArg BitVec.toNat h
  have e : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, e] at h
  have h : ((BitVec.ofNat 64 x ||| BitVec.ofNat 64 y) >>> 32).toNat = 0 := h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, nat64 hx, nat64 hy, Nat.shiftRight_eq_div_pow] at h
  have h1 : x ||| y < 2 ^ 32 := (Nat.div_eq_zero_iff_lt (by decide)).mp h
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h1, Nat.lt_of_le_of_lt Nat.right_le_or h1⟩

theorem short_true {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := by
  refine (is_eq rfl).mp (BitVec.eq_of_toNat_eq ?_)
  have e : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, e]
  show ((BitVec.ofNat 64 x ||| BitVec.ofNat 64 y) >>> 32).toNat = 0
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, nat64 (by omega), nat64 (by omega), Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.or_lt_two_pow hx hy)

/-- `8 x + 4 (8 x)`: the bytes of `n` elements of 40 bytes. -/
theorem bytes40 (n : Nat) : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) =
    BitVec.ofNat 64 (40 * n) := by
  rw [mul_nat64, mul_nat64, add_nat64]
  congr 1
  omega

theorem low_nat {w : Width} {x : Nat} (hx : x < 2 ^ w.bits) (hw : w = .W32 ∨ w = .W64) : (low w (BitVec.ofNat 64 x)).toNat = x := by
  rcases hw with rfl | rfl <;> simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hx ⊢ <;> omega

/-- **A quotient and its remainder.** -/
theorem div_nat {w : Width} {x y : Nat} (hw : w = .W32 ∨ w = .W64) (hx : x < 2 ^ w.bits) (hy : y < 2 ^ w.bits) :
    udivW w (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x / y) ∧ umodW w (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x % y) := by
  have hw' : 2 ^ w.bits ≤ 2 ^ 64 := by rcases hw with rfl | rfl <;> decide
  have h1 : x / y < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have h2 : x % y < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [nat64 (by omega)]
    simp only [udivW, low_nat hx hw, low_nat hy hw]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [nat64 (by omega)]
    simp only [umodW, low_nat hx hw, low_nat hy hw]
    exact Nat.mod_eq_of_lt (by omega)

/-- **The rounding up**: one more unless the remainder is 0. -/
theorem up_nat {q r : Nat} (hr : r < 2 ^ 64) : BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
    BitVec.ofNat 64 (if r = 0 then q else q + 1) := by
  rw [ult_nat64 hr (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64, decide_eq_true_eq]
  by_cases h : r = 0
  · rw [ite_eq_left (by omega), ite_eq_left h]
    apply BitVec.eq_of_toNat_eq
    have e : (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 := by decide
    simp only [BitVec.toNat_sub, e, BitVec.toNat_ofNat, Width.bits]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right h]
    apply BitVec.eq_of_toNat_eq
    have e : (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 := by decide
    simp only [BitVec.toNat_sub, e, BitVec.toNat_ofNat, Width.bits]
    omega

end

end ProverAsm.Whir.Rec.Zero
