module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.KitP
public import ProverAsm.Commit.X64.Arith
public import Mathlib.Data.BitVec

/-!
# `quicksort`'s partitions: the code's arithmetic

Addresses are a base plus a byte offset below `2^64`; the code adds and subtracts multiples of `32`, the
subtractions as sums with a literal near `2^64` or, in the reversed copies, from the index by `not` or by
an `xor` with `2^59 - 2`, then a shift by 5 (`shNot`, `shXor`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)

set_option Elab.async false

@[expose] public section

/-- A word is its value's. -/
theorem ofN {x : BitVec 64} {i : Nat} (h : x.toNat = i) : x = BitVec.ofNat 64 i := by
  rw [← h]; simp

theorem toN {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ad (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem sb (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable {v : BitVec 64} {a b c : Nat}

/-- `c` bytes further, the constant on either side. -/
theorem addR (h : a + c = b) :
    BinOp.apply .add .W64 (v + BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = v + BitVec.ofNat 64 b := by
  rw [ad, addr_add, h]

theorem addL (h : a + c = b) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 c) (v + BitVec.ofNat 64 a) = v + BitVec.ofNat 64 b := by
  rw [ad, BitVec.add_comm (BitVec.ofNat 64 c), addr_add, h]

theorem add0 : BinOp.apply .add .W64 v (BitVec.ofNat 64 c) = v + BitVec.ofNat 64 c := ad _ _

/-- `c` bytes back. -/
theorem back (h : a = b + c) : v + BitVec.ofNat 64 a + -BitVec.ofNat 64 c = v + BitVec.ofNat 64 b := by
  rw [h, BitVec.ofNat_add]; ring

theorem lit32 : BitVec.ofNat 64 18446744073709551584 = -BitVec.ofNat 64 32 := by decide
theorem lit64 : BitVec.ofNat 64 18446744073709551552 = -BitVec.ofNat 64 64 := by decide

theorem subR (h : a = b + 32) : BinOp.apply .add .W64 (v + BitVec.ofNat 64 a)
    (BitVec.ofNat 64 18446744073709551584) = v + BitVec.ofNat 64 b := by
  rw [ad, lit32, back h]

theorem subL (h : a = b + 32) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
    (v + BitVec.ofNat 64 a) = v + BitVec.ofNat 64 b := by
  rw [ad, BitVec.add_comm, lit32, back h]

theorem subL2 (h : a = b + 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552)
    (v + BitVec.ofNat 64 a) = v + BitVec.ofNat 64 b := by
  rw [ad, BitVec.add_comm, lit64, back h]

/-- `(v - 32) + c`, as the code computes the scratch's last entry. -/
theorem last_ev (h : c = b + 32) : BinOp.apply .add .W64 (BinOp.apply .add .W64 v
    (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 c) = v + BitVec.ofNat 64 b := by
  rw [ad, ad, lit32, h, BitVec.ofNat_add]; ring

/-- The distance of two addresses. -/
theorem dist (h : b = a + c) : BinOp.apply .sub .W64 (v + BitVec.ofNat 64 b) (v + BitVec.ofNat 64 a) =
    BitVec.ofNat 64 c := by
  rw [sb, h, BitVec.ofNat_add]; ring

end

/-! ## Shifts -/

section
variable {x : BitVec 64} {i : Nat}

theorem shM (a : BitVec 64) : BinOp.apply .shl .W64 a (BitVec.ofNat 64 5) = a * BitVec.ofNat 64 32 := by
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq]
  rw [show (BitVec.setWidth 8 (BitVec.ofNat 64 5)).toNat &&& 63 = 5 by decide, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- `32 i`. -/
theorem shN (h : x.toNat = i) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * i) := by
  rw [shM, ofN h, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- `32 (not i)` is `-32 (i + 1)`. -/
theorem shNot (h : x.toNat = i) : BinOp.apply .shl .W64 (UnOp.apply .not .W64 x) (BitVec.ofNat 64 5) =
    -BitVec.ofNat 64 (32 * (i + 1)) := by
  have hn : UnOp.apply .not .W64 x = -x - BitVec.ofNat 64 1 := by
    have : UnOp.apply .not .W64 x = ~~~x := by simp only [UnOp.apply, low_W64, ext_W64]
    rw [this, BitVec.neg_eq_not_add]
    exact (BitVec.add_sub_cancel _ _).symm
  rw [shM, hn, ofN h, Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_add]
  ring

theorem xor_dec : ∀ a < 128, ∀ b < 64, BinOp.apply .xor .W64 (BitVec.ofNat 64 (128 * a + 2 * b))
    (BitVec.ofNat 64 576460752303423486) =
      BitVec.ofNat 64 576460752303423486 - BitVec.ofNat 64 (128 * a + 2 * b) := by
  decide +kernel

/-- `32 (i xor (2^59 - 2))` is `-32 (i + 2)` for an even `i`. -/
theorem shXor (h : x.toNat = i) (h2 : i % 2 = 0) (hi : i < 2 ^ 14) :
    BinOp.apply .shl .W64 (BinOp.apply .xor .W64 x (BitVec.ofNat 64 576460752303423486)) (BitVec.ofNat 64 5) =
      -BitVec.ofNat 64 (32 * (i + 2)) := by
  have hx := xor_dec (i / 128) (by omega) (i % 128 / 2) (by omega)
  rw [show 128 * (i / 128) + 2 * (i % 128 / 2) = i by omega] at hx
  have h1 : BitVec.ofNat 64 576460752303423486 * BitVec.ofNat 64 32 = -BitVec.ofNat 64 64 := by decide
  have h3 : BitVec.ofNat 64 2 * BitVec.ofNat 64 32 = BitVec.ofNat 64 64 := by decide
  rw [shM, ofN h, hx, Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_add, sub_mul, add_mul, h1, h3]
  ring

theorem and_dec : ∀ a < 129, ∀ b < 128, BinOp.apply .and .W64 (BitVec.ofNat 64 (128 * a + b))
    (BitVec.ofNat 64 18446744073709551614) = BitVec.ofNat 64 (128 * a + b - b % 2) := by
  decide +kernel

/-- `i` with its low bit cleared. -/
theorem andE (h : x.toNat = i) (hi : i ≤ 2 ^ 14) :
    BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551614) = BitVec.ofNat 64 (i - i % 2) := by
  have := and_dec (i / 128) (by omega) (i % 128) (by omega)
  rw [show 128 * (i / 128) + i % 128 = i by omega, show i % 128 % 2 = i % 2 by omega] at this
  rw [ofN h, this]

/-- The low bit's test. -/
theorem bit0 (h : x.toNat = i) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (i % 2 = 0) := by
  subst h
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp

/-! ## The limit -/

/-- The limit's low 32 bits. -/
theorem lim_trunc : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

theorem lim_zero (h : x.toNat < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lim_dec (h : x.toNat < 2 ^ 32) (h1 : x.toNat ≠ 0) :
    (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1)).toNat = x.toNat - 1 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The limit read back from its four bytes. -/
theorem lim_back (h : x.toNat < 2 ^ 32) : UnOp.apply (.bytes 0 4) .W64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
  norm_num
  omega

/-! ## Counts -/

/-- The carry added to a count. -/
theorem cnt_cf {c : Bool} (h : x.toNat = i) (hi : i < 2 ^ 20) :
    (BinOp.apply .add .W64 x (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat =
      i + if c = true then 1 else 0 := by
  rw [ad, ofN h]
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [← BitVec.ofNat_add, toN (by omega)]

/-- One more, less the carry. -/
theorem cnt_nc {c : Bool} (h : x.toNat = i) (hi : i < 2 ^ 20) :
    (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 18446744073709551615))
      (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat = i + if c = true then 0 else 1 := by
  rw [sb, sb, ofN h, show BitVec.ofNat 64 18446744073709551615 = -BitVec.ofNat 64 1 by decide, sub_neg_eq_add]
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show BitVec.ofNat 64 0 = 0 from rfl, sub_zero, ← BitVec.ofNat_add, toN (by omega)]
  · rw [BitVec.add_sub_cancel, toN (by omega), Nat.add_zero]

theorem cnt_sub {y : BitVec 64} {j : Nat} (h : x.toNat = i) (hy : y.toNat = j) (hj : j ≤ i) :
    (BinOp.apply .sub .W64 x y).toNat = i - j := by
  rw [sb, ofN hy, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h]

theorem and_self0 (h : x.toNat = i) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (i = 0) := by
  rw [show BinOp.apply .and .W64 x x = x by simp [BinOp.apply, low_W64, ext_W64], eq_toNat, h]
  simp

theorem ultN {y : BitVec 64} {j : Nat} (h : x.toNat = i) (hy : y.toNat = j) :
    CmpOp.apply .ult .W64 x y = decide (i < j) := by rw [ult_toNat, h, hy]

theorem eqN {y : BitVec 64} {j : Nat} (h : x.toNat = i) (hy : y.toNat = j) :
    CmpOp.apply .eq .W64 x y = decide (i = j) := by rw [eq_toNat, h, hy]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
