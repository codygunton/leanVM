module

public import ProverX64V3Clmul.Hints.Find.Exec
public import ProverX64V3Clmul.Hints.Find.Facts
import Mathlib.Tactic.IntervalCases

/-!
# `GPow::find`'s symbolic values, evaluated

The values `Exec.lean`'s parts leave, in an environment whose registers are the loop's: the mix
(`mixS_eval`), the home slot (`idxS_eval`), the tag test (`tagC_eval`), `y / g` (`divS_eval`),
`log2_ceil_usize` (`nbitsS_eval`) and the result's flag (`flagS_eval`).
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Hints

public section

variable [Kraken.Labels] {env : Env}

theorem mixS_eval (hc : env.regs .rcx = mixMul) : mixS.eval env = mixB (env.regs .r15) := by
  simp [mixS, Sym.eval, BinOp.apply, low, ext, shiftCount, shiftMask, hc, mixB]

theorem idxS_eval (hc : env.regs .rcx = mixMul) {e : Nat} (he : e < 64)
    (h11 : env.regs .r11 = BitVec.ofNat 64 (2 ^ e - 1)) :
    (idxS.eval env).toNat = (mixB (env.regs .r15)).toNat &&& (2 ^ e - 1) := by
  rw [← idx_eq _ e he]
  simp [idxS, Sym.eval, BinOp.apply, UnOp.apply, low, ext, mixS_eval hc, h11]

theorem idxS_lt : (idxS.eval env).toNat < 2 ^ 32 := by
  simp only [idxS, Sym.eval, BinOp.apply, low, ext, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

/-- The tag test: bit `(mix >> e) & 7` of the byte at region 0. -/
theorem tagC_eval {e : Nat} (he : e < 64) (h9 : env.regs .r9 = BitVec.ofNat 64 e) (b : UInt8)
    (hb : env.load 0 0 1 = BitVec.ofNat 64 b.toNat) :
    tagC.eval env = (b.toBitVec.setWidth 32).getLsbD
      ((((env.regs .r12) >>> e) &&& 7#64).toNat % 32) := by
  simp only [tagC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, hb, h9,
    shiftCount, shiftMask]
  have he' : ((BitVec.ofNat 64 e).setWidth 8).toNat &&& 63 = e := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show 63 = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [Width.bits, BitVec.setWidth_eq, he', ← BitVec.ushiftRight_eq]
  congr 1
  · rw [show b.toNat = b.toBitVec.toNat from rfl, BitVec.ofNat_toNat]
    generalize b.toBitVec = bb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  · generalize (env.regs .r12).ushiftRight e = z
    have h : (((z.setWidth 32 &&& (7#64).setWidth 32).setWidth 64).setWidth 32).setWidth 64 =
        z &&& 7#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
    rw [← h]
    generalize z.setWidth 32 &&& (7#64).setWidth 32 = A
    have := A.isLt
    simp only [BitVec.toNat_setWidth]
    omega

theorem divS_eval (h8 : env.regs .r8 = 0x800000000000000D#64) :
    divS.eval env = divB (env.regs .r15) := by
  simp only [divS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, h8, divB,
    shiftCount, shiftMask]
  simp only [Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq]
  generalize env.regs .r15 = y
  simp

theorem nbitsS_eval :
    ((nbitsS.eval env).setWidth 32).toNat = log2CeilUsize (env.regs .rbx).toNat := by
  rw [log2CeilUsize_eq]
  simp only [nbitsS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low, ext]
  simp only [Width.bits, BitVec.setWidth_eq]
  generalize env.regs .rbx = b
  by_cases hb : 2 ≤ b.toNat
  · have h1 : (!b.ult 2#64) = true := by simp [BitVec.ult, hb]
    have h2 : b + 18446744073709551615#64 = b - 1#64 := by rw [BitVec.sub_eq_add_neg]; rfl
    simp only [h1, ↓reduceIte, hb, h2]
    have hc : (b - 1#64).clz.toNat ≤ 64 := by
      have := (b - 1#64).clz.isLt
      have hne : b - 1#64 ≠ 0 := by
        intro he; have := congrArg BitVec.toNat he
        rw [BitVec.toNat_sub] at this; simp at this; omega
      have := clz_log2 _ hne
      omega
    generalize (b - 1#64).clz = c at hc ⊢
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    have := c.isLt
    simp
    omega
  · have h1 : (!b.ult 2#64) = false := by simp [BitVec.ult]; omega
    simp [h1, hb]

theorem flagS_eval :
    (flagS.eval env).setWidth 32 =
      if (env.regs .rdx).ult (env.regs .rbx) && (env.regs .rax).getLsbD 0 then 1#32 else 0#32 := by
  simp only [flagS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low, ext]
  simp only [Width.bits, BitVec.setWidth_eq]
  generalize env.regs .rdx = a, env.regs .rbx = b, env.regs .rcx = c, env.regs .rax = r
  by_cases h : a.ult b <;> by_cases hr : r.getLsbD 0 <;>
    simp only [h, hr, ↓reduceIte, BitVec.replaceLow, BitVec.drop, Bool.true_and, Bool.false_and,
      Bool.false_eq_true] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append,
      BitVec.getLsbD_and] <;>
    interval_cases i <;> simp_all

end

end ProverX64V3Clmul.Hints.FindProof
