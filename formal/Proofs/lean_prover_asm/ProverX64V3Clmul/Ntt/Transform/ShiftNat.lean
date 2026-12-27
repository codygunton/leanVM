module

public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# 64-bit shifts and masks of small values

The passes' setup (`GaVals`, `GaWords`) and the transpose's (`TransposeArith`) share these.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

@[expose] public section

/-- A 64-bit shift count below `64` is kept. -/
theorem shiftCount_table : ∀ x < 64, shiftCount .W64 (BitVec.ofNat 64 x) = x := by
  decide +kernel

/-- `x & 63` below `64`, as the code computes it on 32 bits. -/
theorem and63_table : ∀ x < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 x := by
  decide +kernel

/-- `a << m` of a value that does not overflow. -/
theorem shl_nat {a m : Nat} (hm : m < 64) (h : a * 2 ^ m < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (a * 2 ^ m) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table m hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 from Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos m)) h)]

end

end ProverX64V3Clmul.Ntt.Transform
