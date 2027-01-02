module

public import Elf.X64.Sym.Cfg.Cut2
import ProverAsm.Heavy

/-!
# What a comparison of two words says of their numbers
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- Whether two words are equal, as the code tests it. -/
theorem cmp_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {t : Bool} (h : CmpOp.eq.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = t) : t = decide (a = b) := by
  rw [← h]
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Whether a word is less than another, as the code tests it. -/
theorem cmp_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {t : Bool} (h : CmpOp.ult.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = t) : t = decide (a < b) := by
  rw [← h]
  show BitVec.ult (BitVec.setWidth 64 _) (BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end

end ProverAsm.Bus.X64.Products.Kit
