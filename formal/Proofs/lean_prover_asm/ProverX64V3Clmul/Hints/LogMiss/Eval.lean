module

public import ProverX64V3Clmul.Hints.LogMiss.Exec
public import ProverX64V3Clmul.Hints.Dlog.Eval
public import ProverX64V3Clmul.Hints.Dlog.Ends
import Mathlib.Tactic.IntervalCases

/-!
# `GPow::log_miss`'s symbolic values, evaluated

- `trunc_eval`, `kHi_eval`: `k` and `k / 64` from EDX.
- `powV_eval`: `GPow::pow(k)`, the product `mul64` of the stride and the first power, the lookup
  in region 3.
- `mixL_eval`, `idxL_eval`: the mix and the home slot of `g^k` in an index of `2 ^ e` slots.
- `tagL_eval`: the tag test at the home slot.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Hints ProverX64V3Clmul.Hints.FindProof
open ProverAsm.Runtime (WordAt)
open ProverAsm.FieldE (mul64)
open ProverX64V3Clmul.Pool.GPowers (mulAsm mulAsm_eq mulHi mulHi_tailHigh_lt)

public section

variable [Kraken.Labels] {env : Env}

/-- `k` from EDX. -/
theorem trunc_eval {k : Nat} (hk : k < 2 ^ 32)
    (hdx : (env.regs .rdx).setWidth 32 = BitVec.ofNat 32 k) :
    (Sym.un .trunc .W32 (.reg .rdx)).eval env = BitVec.ofNat 64 k := by
  simp only [Sym.eval, UnOp.apply, low, ext, Width.bits]
  rw [hdx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `k / 64` from EDX. -/
theorem kHi_eval {k : Nat} (hk : k < 2 ^ 32)
    (hdx : (env.regs .rdx).setWidth 32 = BitVec.ofNat 32 k) :
    kHi.eval env = BitVec.ofNat 64 (k / 64) := by
  have h6 : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [kHi, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, h6]
  rw [hdx]
  have e1 : ((BitVec.ofNat 32 k).setWidth 64).setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The lookup's 16 bytes in region 3's two words. -/
theorem vecOk_loads (h0 : env.load 3 0 8 = BitVec.ofNat 64 Field.Inv.spillLo)
    (h1 : env.load 3 8 8 = BitVec.ofNat 64 Field.Inv.spillHi) :
    VecOk env [.load 3 0 8, .load 3 8 8] (n := 128) Field.Inv.spillVec := by
  intro j hj
  match j, hj with
  | 0, _ =>
    show _ = env.load 3 0 8
    rw [h0]; decide
  | 1, _ =>
    show _ = env.load 3 8 8
    rw [h1]; decide
  | j + 2, hj => omega

/-- **`GPow::pow(k)`'s value** is `mul64` of the stride and the first power. -/
theorem powV_eval (hsp : VecOk env [.load 3 0 8, .load 3 8 8] (n := 128) Field.Inv.spillVec) :
    powV.eval env = mul64 (env.load 1 0 8) (env.load 2 0 8) := by
  have hi : (Field.Inv.idxT (.load 1 0 8) (.load 2 0 8)).eval env =
      (BitVec.clmul (mulHi (env.load 1 0 8) (env.load 2 0 8)) 27#64 >>> 64).setWidth 64 := by
    simp [Field.Inv.idxT, Sym.eval, BinOp.apply, ext_W64, mulHi]
  rw [← mulAsm_eq, mulAsm]
  simp only [powV, mulL, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [Field.Inv.eval_shufLookup env hsp _ (by rw [hi]; exact mulHi_tailHigh_lt _ _), hi]
  rfl

/-- The mix of the product. -/
theorem mixL_eval : mixL.eval env = mixB (powV.eval env) := by
  simp only [mixL, mixB, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.mul_comm]
  rfl

/-- The index's mask `n - 1`, its count `2 ^ e` at `40` in region 0. -/
theorem maskL_eval {e : Nat} (hn : env.load 0 40 8 = BitVec.ofNat 64 (2 ^ e)) :
    maskL.eval env = BitVec.ofNat 64 (2 ^ e - 1) := by
  simp only [maskL, Sym.eval, BinOp.apply, low_W64, ext_W64, hn]
  have h2 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : 2 ^ e + 18446744073709551615 = (2 ^ e - 1) + 2 ^ 64 := by
    generalize 2 ^ e = N at *
    omega
  rw [← BitVec.ofNat_add, e1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]

/-- **The home slot** in an index of `2 ^ e` slots, its count at `40` in region 0. -/
theorem idxL_eval {e : Nat} (he64 : e < 64)
    (hn : env.load 0 40 8 = BitVec.ofNat 64 (2 ^ e)) :
    (idxL.eval env).toNat = (mixB (powV.eval env)).toNat &&& (2 ^ e - 1) := by
  rw [← idx_eq _ e he64]
  have hm := maskL_eval hn
  rw [show idxL.eval env = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (maskL.eval env))
    (mixL.eval env) from rfl, hm, mixL_eval]
  generalize mixB (powV.eval env) = M
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [BitVec.and_comm, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_eq]

/-- **The tag test** at the home slot: bit `(mix >> e) & 7` of the tag byte, in region 1. -/
theorem tagL_eval {e : Nat} (he : e < 64) (h8 : env.regs .r8 = BitVec.ofNat 64 (2 ^ e))
    (b : UInt8) (hb : env.load 1 0 1 = BitVec.ofNat 64 b.toNat) :
    tagL.eval env = (b.toBitVec.setWidth 32).getLsbD
      ((((env.regs .r9) >>> e) &&& 7#64).toNat % 32) := by
  have hctz : (Sym.un .ctz .W64 (.reg .r8)).eval env = BitVec.ofNat 64 e := by
    simp only [Sym.eval, UnOp.apply, low_W64, ext_W64, h8]
    exact ctz_pow e he
  have he' : shiftCount .W64 (BitVec.ofNat 64 e) = e := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 0x3f = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [tagL, SBool.eval, CmpOp.apply]
  rw [show (Sym.bin .and .W32 (.bin .shr .W64 (.reg .r9) (.un .ctz .W64 (.reg .r8))) (.lit 7)).eval env
    = BinOp.apply .and .W32 (BinOp.apply .shr .W64 (env.regs .r9)
      ((Sym.un .ctz .W64 (.reg .r8)).eval env)) (BitVec.ofNat 64 7) from rfl, hctz]
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, hb, he', Width.bits, BitVec.setWidth_eq,
    ← BitVec.ushiftRight_eq]
  congr 1
  · rw [show b.toNat = b.toBitVec.toNat from rfl, BitVec.ofNat_toNat]
    generalize b.toBitVec = bb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  · generalize (env.regs .r9).ushiftRight e = z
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

end

end ProverX64V3Clmul.Hints.LogMissProof
