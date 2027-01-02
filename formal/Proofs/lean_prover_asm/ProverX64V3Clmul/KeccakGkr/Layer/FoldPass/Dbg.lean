module
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Weight
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
public section
variable [Kraken.Labels]
/-- A number below `2 ^ 64` rounded down to a multiple of `64`. -/
theorem nat_and64 {n : Nat} (hn : n < 2 ^ 64) : n &&& 2 ^ 6 * (2 ^ 58 - 1) = n - n % 64 := by
  rw [show n - n % 64 = 2 ^ 6 * (n / 2 ^ 6) by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h6 : 6 ≤ i
  · rw [Nat.sub_add_cancel h6]
    by_cases hk : i - 6 < 58
    · simp [h6, hk]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h6]

theorem and64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551552).toNat = x.toNat - x.toNat % 64 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551552).toNat = 2 ^ 6 * (2 ^ 58 - 1) from rfl]
  exact nat_and64 x.isLt

theorem tn_and64 {E : Env} {y : Sym} : ((Sym.bin .and .W64 y (.lit 18446744073709551552)).eval E).toNat = (y.eval E).toNat - (y.eval E).toNat % 64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; exact and64 _

theorem tn_and56 {E : Env} {y : Sym} (h : (y.eval E).toNat % 8 = 0) : ((Sym.bin .and .W32 y (.lit 56)).eval E).toNat = (y.eval E).toNat % 64 := by
  simp only [Sym.eval, BinOp.apply]
  generalize y.eval E = z at h
  have hz := z.isLt
  have small : ∀ r < 64, r % 8 = 0 → r &&& 56 = r := by decide
  show ((z.setWidth 32 &&& (BitVec.ofNat 64 56).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, show ((BitVec.ofNat 64 56).setWidth 32).toNat = (2 ^ 6 - 1) &&& 56 from rfl, ← Nat.and_assoc,
    Nat.and_two_pow_sub_one_eq_mod, show z.toNat % 2 ^ 32 % 2 ^ 6 = z.toNat % 64 by omega, small _ (Nat.mod_lt _ (by decide)) (by omega)]
  omega

