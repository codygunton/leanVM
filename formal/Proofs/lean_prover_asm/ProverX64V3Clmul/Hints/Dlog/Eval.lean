module

public import ProverX64V3Clmul.Hints.Dlog.Exec
public import ProverX64V3Clmul.Hints.Find.Eval
public import ProverX64V3Clmul.Pool.GPowers.Seed
import Mathlib.Tactic.IntervalCases

/-!
# `bounded_dlog`'s symbolic values, evaluated

The values `Exec.lean`'s parts leave, in an environment whose registers are the loop's: the mix
(`mixD_eval`), the home slot (`idxD_eval`), the giant steps' count (`countS_eval`, `maxGiant`), the
product (`mulV_eval`, `mul64`), and the result's two words (`wordAt16_of`, `lo_eq`, `hi_eq`).
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Hints ProverX64V3Clmul.Hints.FindProof
open ProverAsm.Runtime (WordAt wordOf)
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Pool.GPowers (mulAsm mulAsm_eq mulHi mulHi_tailHigh_lt wordOf_add wordOf_lt)

public section

variable [Kraken.Labels] {env : Env}

theorem mixD_eval (h8 : env.regs .r8 = mixMul) : mixD.eval env = mixB (env.regs .rsi) := by
  simp [mixD, Sym.eval, BinOp.apply, low, ext, shiftCount, shiftMask, h8, mixB]

theorem idxD_eval (h8 : env.regs .r8 = mixMul) {e : Nat} (he : e < 64)
    (hbx : env.regs .rbx = BitVec.ofNat 64 (2 ^ e - 1)) :
    (idxD.eval env).toNat = (mixB (env.regs .rsi)).toNat &&& (2 ^ e - 1) := by
  rw [← idx_eq _ e he]
  simp only [idxD, Sym.eval, BinOp.apply, UnOp.apply, low, ext, mixD_eval h8, hbx, Width.bits]
  rw [BitVec.and_comm, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 32 by decide)]

/-- The giant steps' count as the machine computes it, from the low 32 bits of RDX. -/
theorem countS_eval : (countS.eval env).toNat = maxGiant ((env.regs .rdx).setWidth 32).toNat := by
  unfold maxGiant
  simp only [countS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low, ext,
    Width.bits, BitVec.setWidth_eq, shiftCount, shiftMask]
  generalize env.regs .rdx = x
  have hxn : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth 32 x
  rw [hxn]
  by_cases h : x.toNat % 2 ^ 32 < 18
  · have h1 : (x.setWidth 32).ult ((18#64).setWidth 32) = true := by
      simp only [BitVec.ult, hxn, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp; omega
    simp only [h1, ↓reduceIte, show ¬ 17 < x.toNat % 2 ^ 32 by omega]
    rfl
  · have h1 : (x.setWidth 32).ult ((18#64).setWidth 32) = false := by
      simp only [BitVec.ult, hxn, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp; omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show 17 < x.toNat % 2 ^ 32 by omega]
    -- Both shifts are by `(nbits - 17) mod 64`.
    have hc : ((((x + 47#64).setWidth 32).setWidth 64).setWidth 8).toNat &&& 63 =
        (x.toNat % 2 ^ 32 - 17) % 64 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hk : (x.toNat % 2 ^ 32 - 17).toUInt64.toNat = x.toNat % 2 ^ 32 - 17 := by
      rw [Nat.toUInt64_eq]
      show (x.toNat % 2 ^ 32 - 17) % 2 ^ 64 = _
      omega
    rw [hc, BitVec.toNat_shiftLeft, UInt64.toNat_shiftLeft, hk]
    rfl

/-- The lookup's 16 bytes in XMM2's low lanes. -/
theorem vecOk_spill (h0 : lane64 (env.zmms .mm2) 0 = BitVec.ofNat 64 Field.Inv.spillLo)
    (h1 : lane64 (env.zmms .mm2) 1 = BitVec.ofNat 64 Field.Inv.spillHi) :
    VecOk env (atoms .mm2) (n := 128) Field.Inv.spillVec := by
  intro j hj
  match j, hj with
  | 0, _ =>
    show _ = lane64 (env.zmms .mm2) 0
    rw [h0]; decide
  | 1, _ =>
    show _ = lane64 (env.zmms .mm2) 1
    rw [h1]; decide
  | j + 2, hj => omega

/-- **The product's value** is `mul64`, with `27` in XMM1's low lane and the lookup in XMM2's. -/
theorem mulV_eval (h27 : lane64 (env.zmms .mm1) 0 = 27#64)
    (hsp : VecOk env (atoms .mm2) (n := 128) Field.Inv.spillVec) (a b : Sym) :
    (mulV a b).eval env = mul64 (a.eval env) (b.eval env) := by
  have hi : (idxV a b).eval env =
      (BitVec.clmul (mulHi (a.eval env) (b.eval env)) 27#64 >>> 64).setWidth 64 := by
    simp [idxV, Sym.eval, BinOp.apply, ext_W64, mulHi, h27]
  rw [← mulAsm_eq, mulAsm]
  simp only [mulV, Sym.eval, BinOp.apply, low_W64, ext_W64, h27]
  rw [Field.Inv.eval_shufLookup env hsp _ (by rw [hi]; exact mulHi_tailHigh_lt _ _), hi]
  rfl

end

/-! ## The result -/

public section

/-- Two qwords at `a` and `a + 8` are the 16-byte word they make. -/
theorem wordAt16_of {d : DataMem} {a : BitVec 64} {lo hi : Nat} (hl : WordAt d a 8 lo)
    (hh : WordAt d (a + 8#64) 8 hi) : WordAt d a 16 (lo + 2 ^ 64 * hi) := by
  refine ⟨fun i hi' ↦ ?_, ?_⟩
  · rcases Nat.lt_or_ge i 8 with h | h
    · exact hl.1 i h
    · have := hh.1 (i - 8) (by omega)
      rwa [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  · rw [show 16 = 8 + 8 from rfl, wordOf_add, hl.2, show BitVec.ofNat 64 8 = 8#64 from rfl, hh.2]
    norm_num

/-- The low qword of `(a << 17) | j`, for `j` below `2 ^ 64`. -/
theorem lo_eq (a j : Nat) (hj : j < 2 ^ 64) :
    ((BitVec.ofNat 64 a <<< 17) ||| BitVec.ofNat 64 j).toNat = ((a <<< 17) ||| j) % 2 ^ 64 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hj]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  by_cases hi : i < 64
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h17 : 17 ≤ i
    · simp [h17, show i - 17 < 64 by omega]
    · simp [h17]
  · have hj' : j.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hj']

/-- The high qword of `(a << 17) | j`, for `a` below `2 ^ 64` and `j` below `2 ^ 64`. -/
theorem hi_eq (a j : Nat) (ha : a < 2 ^ 64) (hj : j < 2 ^ 64) :
    (BitVec.ofNat 64 a >>> 47).toNat = ((a <<< 17) ||| j) / 2 ^ 64 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  have : j.testBit (64 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [this, Bool.or_false, show 17 ≤ 64 + i by omega, decide_true, Bool.true_and,
    show 64 + i - 17 = 47 + i by omega]

/-- **The `u128` `(a << 17) | j`** as the machine writes it, its two qwords. -/
theorem result_eq (a j : Nat) (ha : a < 2 ^ 64) (hj : j < 2 ^ 64) :
    ((BitVec.ofNat 64 a <<< 17) ||| BitVec.ofNat 64 j).toNat +
      2 ^ 64 * (BitVec.ofNat 64 a >>> 47).toNat = (a <<< 17) ||| j := by
  rw [lo_eq a j hj, hi_eq a j ha hj]
  omega

end

end ProverX64V3Clmul.Hints.DlogProof
