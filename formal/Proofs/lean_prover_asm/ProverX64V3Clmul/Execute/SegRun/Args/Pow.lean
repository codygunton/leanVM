module

public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public meta import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `Prediction::args`' inlined `F64::pow` (x86-64)

`Prediction::args` computes each argument's `ratio ^ (k - 2)` by `F64::pow` inlined
(`.LPredictionArgs_6` and `.LPredictionArgs_8`): square-and-multiply on the exponent, low bit
first, the exponent a `u128` in RSI (low word) and RDI (high word, `0`), the result in RCX from `1`,
the base in R8:

- `.LPredictionArgs_6` (directive 154): if the exponent's low bit is set (`bitC`), RCX becomes
  RCX times R8, `F64::inv`'s inlined product (`Field.Inv.mulT`, its lookup `.LCPI502_0`);
- `.LPredictionArgs_8` (directive 131): R8 becomes its square (`Field.Inv.sqT`), the exponent is
  halved (`shrd`, `shr`), and the loop ends when it is `0` (`doneC`).

`ok_pow` checks on the code that the two walks write exactly these terms, from the loop's state
`powS` (RCX ghost 30, R8 ghost 31, RSI ghost 32, RDI ghost 33, RDX the `pdep` mask, the product's
`27` at frame offset 144 and the lookup in region 1). Their values are `F64`'s product and square
(`eval_mulT`, `eval_sqT`, `sqP_eq`), so one turn keeps `r · b ^ e` in `K` (`kOf_pow_turn`), the
invariant `ProverX64V3Clmul.Pool.GPowers.powAcc` states for the whole loop (`kOf_powAcc`): the loop
from `r = 1` ends with `ratio ^ (k - 2)`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverX64V3Clmul.Field.Inv (sqT mulT spillLo spillHi eval_sqT eval_mulT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (powAcc kOf_powAcc shrd_zero bit0_apply)

@[expose] public section

/-- `.LCPI502_0`'s label: the product's lookup, `F64::inv`'s `.LCPI747_0`'s 16 bytes. -/
def powLookup : Label := ".LCPI502_0"

/-- The loop's state at either cut: RCX the result (ghost 30), R8 the base (ghost 31), RSI and RDI
the exponent's words (ghosts 32, 33), RDX the `pdep` mask; region 0 the frame from RSP, `27` at
144; region 1 the lookup (16-aligned). -/
def powS : SState :=
  { init [168, 16] [(.rsp, .ptr 0 0), (.rcx, .var 30), (.r8, .var 31), (.rsi, .var 32),
      (.rdi, .var 33), (.rdx, .lit 6148914691236517205)] [(powLookup, 1)] [alignFact 1 16] with
    known := [⟨0, 144, 8, .lit 27⟩, ⟨0, 152, 8, .lit 0⟩, ⟨1, 0, 8, .lit spillLo⟩,
      ⟨1, 8, 8, .lit spillHi⟩] }

/-- The cuts of the loop's walks. -/
def powCuts : List Nat := [131, 154, 168]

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

sym_walk wMul := run code (jumpTable code) powCuts 154 powS
sym_walk wSq := run code (jumpTable code) powCuts 131 powS

public section

/-- **The loop's walks** write `F64::inv`'s product and square. From 154 (`wMul`: the low bit
clear, `bitC`, leaf `S0`; set, `S1`) RCX unchanged or `mulT`, both on to 131; from 131 (`wSq`, one
state `S0`, to 168 when the halved exponent is `0`, `doneC`, else back to 154), R8 squared, the
exponent halved. -/
theorem ok_pow :
    wMul.S0.reg .rcx = some (.var 30) ∧ wMul.S1.reg .rcx = some (mulT (.var 30) (.var 31)) ∧
    wMul.S0.reg .r8 = some (.var 31) ∧ wMul.S1.reg .r8 = some (.var 31) ∧
    wMul.S0.reg .rsi = some (.var 32) ∧ wMul.S1.reg .rsi = some (.var 32) ∧
    wMul.S0.reg .rdi = some (.var 33) ∧ wMul.S1.reg .rdi = some (.var 33) ∧
    wSq.S0.reg .rcx = some (.var 30) ∧ wSq.S0.reg .r8 = some (sqT (.var 31)) ∧
    wSq.S0.reg .rsi = some loS ∧ wSq.S0.reg .rdi = some hiS := by
  heavy_decide

/-- The walks' conditions are `bitC` and `doneC`. -/
theorem ok_conds :
    run code (jumpTable code) powCuts 154 powS =
      some [⟨[(bitC, true)], wMul.S0, .at 131⟩, ⟨[(bitC, false)], wMul.S1, .at 131⟩] ∧
    run code (jumpTable code) powCuts 131 powS =
      some [⟨[(doneC, true)], wSq.S0, .at 168⟩, ⟨[(doneC, false)], wSq.S0, .at 154⟩] :=
  ⟨wMul, wSq⟩

end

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

/-- **The loop from `1`** ends with the base to the exponent: `F64::pow(b, e)`. -/
theorem kOf_pow (b : BitVec 64) (e : Nat) : kOf (powAcc 1#64 b e) = kOf b ^ e := by
  rw [kOf_powAcc]
  have : kOf 1#64 = 1 := rfl
  rw [this, one_mul]

end

end ProverX64V3Clmul.Execute.SegRun.Args
