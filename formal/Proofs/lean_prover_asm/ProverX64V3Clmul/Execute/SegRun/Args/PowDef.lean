module

public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import Elf.X64.Sym.WalkCmd

/-!
# Part of `Pow` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Args.Pow`:
`kOf_mul_eval`, `eval_half`, `loS`, `hiS`, `kOf_sq_eval`, `kOf_pow_turn`, `eval_bitC`, `eval_doneC`, `bitC`, `doneC`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Field.Inv (sqT mulT eval_sqT eval_mulT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (shrd_zero bit0_apply)

@[expose] public section

/-- The exponent's low bit is clear. -/
def bitC : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 32) (.lit 1)) (.lit 0)

/-- The halved exponent's low word, `shrd $1, %rdi, %rsi`. -/
def loS : Sym := .tern .shrd .W64 (.var 32) (.var 33) (.lit 1)

/-- The halved exponent's high word, `shr %rdi`. -/
def hiS : Sym := .bin .shr .W64 (.var 33) (.lit 1)

/-- The halved exponent is `0`. -/
def doneC : SBool := .cmp .eq .W64 (.bin .or .W64 loS hiS) (.lit 0)

end

set_option Elab.async false

public section

variable [Kraken.Labels] (env : Env)

/-- **The low-bit test** of an exponent `e` (ghost 32). -/
theorem eval_bitC {e : Nat} (he : env.vars 32 = BitVec.ofNat 64 e) :
    bitC.eval env = decide (e % 2 = 0) := by
  simp only [bitC, SBool.eval, Sym.eval, he]
  exact bit0_apply e

/-- **The halving** of an exponent `e < 2 ^ 64` (ghost 32, the high word ghost 33 zero). -/
theorem eval_half {e : Nat} (he : env.vars 32 = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : env.vars 33 = 0#64) :
    loS.eval env = BitVec.ofNat 64 (e / 2) ∧ hiS.eval env = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  refine ⟨?_, ?_⟩
  · simp only [loS, Sym.eval, he, h0]
    rw [shrd_zero, ProverX64V3Clmul.Pool.GPowers.half_apply e hlt]
  · simp only [hiS, Sym.eval, BinOp.apply, h0, hs, low_W64, ext_W64]
    rfl

/-- **The end test** after halving an exponent `e < 2 ^ 64` (high word zero). -/
theorem eval_doneC {e : Nat} (he : env.vars 32 = BitVec.ofNat 64 e) (hlt : e < 2 ^ 64)
    (h0 : env.vars 33 = 0#64) : doneC.eval env = decide (e / 2 = 0) := by
  obtain ⟨hl, hh⟩ := eval_half env he hlt h0
  simp only [doneC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hl, hh, low_W64, ext_W64,
    BitVec.or_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The product's value**: `F64`'s product of the result and the base. -/
theorem kOf_mul_eval : kOf ((mulT (.var 30) (.var 31)).eval env) =
    kOf (env.vars 30) * kOf (env.vars 31) := by
  rw [eval_mulT, kOf_mul64]
  rfl

/-- **The square's value**: `F64`'s square of the base. -/
theorem kOf_sq_eval : kOf ((sqT (.var 31)).eval env) = kOf (env.vars 31) ^ 2 := by
  rw [eval_sqT, sqP_eq, kOf_square64]
  rfl

end

public section

/-- **One turn keeps `r · b ^ e`**: the product at a set low bit, the square, the halving. -/
theorem kOf_pow_turn (r b : BitVec 64) (e : Nat) :
    kOf (if e % 2 = 1 then mul64 r b else r) * (kOf b ^ 2) ^ (e / 2) = kOf r * kOf b ^ e := by
  rw [← pow_mul]
  split
  · obtain ⟨m, hm⟩ : ∃ m, e = 2 * m + 1 := ⟨e / 2, by omega⟩
    rw [kOf_mul64, hm, show (2 * m + 1) / 2 = m by omega, pow_succ]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    rw [hm, show 2 * m / 2 = m by omega]

end

end ProverX64V3Clmul.Execute.SegRun.Args
