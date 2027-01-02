module

public import Elf.X64.Sym.Basic
public import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# The operations of a template at width 64, as operations of words
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem add64 (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x + BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem sub64 (x y : BitVec 64) : BinOp.sub.apply .W64 x y = x - y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x - BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem mul64 (x y : BitVec 64) : BinOp.mul.apply .W64 x y = x * y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x * BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem and64 (x y : BitVec 64) : BinOp.and.apply .W64 x y = x &&& y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x &&& BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem xor64 (x y : BitVec 64) : BinOp.xor.apply .W64 x y = x ^^^ y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x ^^^ BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem eq64 (x y : BitVec 64) : CmpOp.eq.apply .W64 x y = decide (x = y) := by
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

theorem ult64 (x y : BitVec 64) : CmpOp.ult.apply .W64 x y = decide (x.toNat < y.toNat) := by
  show (BitVec.setWidth 64 _).ult (BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ult_eq_decide]

/-- The test of a word with itself. -/
theorem zero64 (x : BitVec 64) : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  rw [and64, BitVec.and_self, eq64]
  rfl

theorem shr64 (x : BitVec 64) {n : Nat} (hn : n < 64) : BinOp.shr.apply .W64 x (BitVec.ofNat 64 n) = x >>> n := by
  show BitVec.setWidth 64 ((BitVec.setWidth 64 x).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 n))) = _
  rw [show shiftCount .W64 (BitVec.ofNat 64 n) = n from (by decide +kernel : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n) n hn]
  simp only [BitVec.setWidth_eq]
  rfl

theorem shl64 (x : BitVec 64) {n : Nat} (hn : n < 64) : BinOp.shl.apply .W64 x (BitVec.ofNat 64 n) = x <<< n := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x <<< shiftCount .W64 (BitVec.ofNat 64 n)) = _
  rw [show shiftCount .W64 (BitVec.ofNat 64 n) = n from (by decide +kernel : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n) n hn]
  simp only [BitVec.setWidth_eq]

theorem ofNat_word {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end ProverAsm.Bus.X64.BodyKit
