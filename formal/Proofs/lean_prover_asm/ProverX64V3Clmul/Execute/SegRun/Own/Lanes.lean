module

public import ProverX64V3Clmul.Execute.SegRun.Own.Cuts

/-!
# `Prediction::own` (x86-64): the result's lanes

The executor's terms for the result's two words (`resLo`, `resHi`, `Own.Cuts`) evaluate to the
four `u32` the code computes: `lo32` and `hi32` are a word's halves, `pack` puts two halves together,
`mxLow` is `max(x, LOW)` in 32 bits. `eval_resLo`: the low word is `max(Y₀ (a - 2) + X₀, LOW)` and
`max(Y₀ (b - 2) + X₀, LOW)`, where `X` is the prediction's `fp`/`next_free` word (ghost 25) and `Y`
its `stride`/`dnf` word (ghost 26); `eval_resHi` the same of the high halves.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A word's low half. -/
def lo32 (z : BitVec 64) : BitVec 32 := z.setWidth 32
/-- A word's high half. -/
def hi32 (z : BitVec 64) : BitVec 32 := (z >>> 32).setWidth 32
/-- `max(x, LOW)`. -/
def mxLow (x : BitVec 32) : BitVec 32 := if x < 65536#32 then 65536#32 else x
/-- The word of halves `x` (low) and `y` (high). -/
def pack (x y : BitVec 32) : BitVec 64 := x.setWidth 64 ||| (y.setWidth 64 <<< 32)

end

public section

theorem sc32 : shiftCount Width.W64 (BitVec.ofNat 64 32) = 32 := rfl

theorem lo32_pack (x y : BitVec 32) : lo32 (pack x y) = x := by
  ext i hi
  simp [lo32, pack]

theorem hi32_pack (x y : BitVec 32) : hi32 (pack x y) = y := by
  ext i hi
  simp [hi32, pack, show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega, show i < 64 by omega,
    BitVec.getLsbD_eq_getElem hi]

theorem eq_pack (z : BitVec 64) : z = pack (lo32 z) (hi32 z) := by
  ext i hi
  simp [lo32, hi32, pack]
  by_cases h : i < 32
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [h, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]


theorem lo32_ext (a : BitVec 32) : lo32 (a.setWidth 64) = a := by
  ext i hi; simp [lo32]

theorem hi32_ext (a : BitVec 32) : hi32 (a.setWidth 64) = 0#32 := by
  ext i hi; simp [hi32]

theorem lo32_shr (z : BitVec 64) : lo32 (z >>> 32) = hi32 z := rfl

theorem hi32_shr (z : BitVec 64) : hi32 (z >>> 32) = 0#32 := by
  ext i hi; simp [hi32]

theorem pack_ext (a : BitVec 32) : a.setWidth 64 = pack a 0#32 := by
  rw [eq_pack (a.setWidth 64), lo32_ext, hi32_ext]

variable [Kraken.Labels] (env : Env)

theorem eval_tr (x : Sym) : (tr x).eval env = pack (lo32 (x.eval env)) 0#32 := by
  rw [← pack_ext]; rfl

theorem eval_hi (x : Sym) : (hi x).eval env = x.eval env >>> 32 := by
  simp only [hi, Sym.eval, BinOp.apply, sc32, low, ext, Width.bits, BitVec.setWidth_eq]
  rfl

theorem eval_mul32 (a b : Sym) :
    (Sym.bin .mul .W32 a b).eval env = pack (lo32 (a.eval env) * lo32 (b.eval env)) 0#32 := by
  rw [← pack_ext]; rfl

theorem eval_add32 (a b : Sym) :
    (Sym.bin .add .W32 a b).eval env = pack (lo32 (a.eval env) + lo32 (b.eval env)) 0#32 := by
  rw [← pack_ext]; rfl

theorem eval_orShl (a b : Sym) (ha : hi32 (a.eval env) = 0#32) :
    (Sym.bin .or .W64 a (.bin .shl .W64 b (.lit 32))).eval env =
      pack (lo32 (a.eval env)) (lo32 (b.eval env)) := by
  have h1 : Sym.eval env (.bin .or .W64 a (.bin .shl .W64 b (.lit 32))) =
      a.eval env ||| (b.eval env <<< 32) := by
    simp only [Sym.eval, BinOp.apply, sc32, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [h1, eq_pack (a.eval env), ha]
  ext i hi
  simp [pack, lo32]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show i - 32 < 32 by omega, BitVec.getLsbD_eq_getElem (show i - 32 < 64 by omega)]

theorem eval_maxS (x : Sym) (hx : hi32 (x.eval env) = 0#32) :
    (maxS x).eval env = pack (mxLow (lo32 (x.eval env))) 0#32 := by
  have hx' := eq_pack (x.eval env)
  rw [hx] at hx'
  have hc : (SBool.cmp .ult .W32 x (.lit 65536)).eval env = decide (lo32 (x.eval env) < 65536#32) := by
    show BitVec.ult (lo32 (x.eval env)) 65536#32 = _
    simp [BitVec.ult, BitVec.lt_def]
  show (if (SBool.cmp .ult .W32 x (.lit 65536)).eval env then _ else _) = _
  rw [hc, mxLow]
  by_cases h : lo32 (x.eval env) < 65536#32
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]; exact hx'

theorem eval_lane (u v : Sym) :
    (lane u v).eval env = pack (lo32 (u.eval env)) (lo32 (v.eval env)) := by
  rw [lane, eval_orShl _ _ _ (by rw [eval_tr, hi32_pack]), eval_tr, lo32_pack]

theorem eval_prodS (s : Sym) : (prodS s).eval env =
    pack (lo32 (s.eval env) * lo32 (a2S.eval env)) (hi32 (s.eval env) * lo32 (b2S.eval env)) := by
  rw [prodS, eval_orShl _ _ _ (by rw [eval_mul32, hi32_pack]), eval_mul32, eval_mul32, lo32_pack,
    lo32_pack, eval_tr, eval_tr, lo32_pack, lo32_pack, eval_hi, eval_hi, lo32_shr, lo32_shr, abS,
    eval_lane, lo32_pack, hi32_pack]

theorem eval_sumS (s f : Sym) : (sumS s f).eval env =
    pack (lo32 (s.eval env) * lo32 (a2S.eval env) + lo32 (f.eval env))
      (hi32 (s.eval env) * lo32 (b2S.eval env) + hi32 (f.eval env)) := by
  rw [sumS, eval_orShl _ _ _ (by rw [eval_add32, hi32_pack]), eval_add32, eval_add32, lo32_pack,
    lo32_pack, eval_tr, eval_tr, lo32_pack, lo32_pack, eval_hi, eval_hi, lo32_shr, lo32_shr,
    eval_prodS, lo32_pack, hi32_pack]

theorem eval_resS (s f : Sym) : (resS s f).eval env =
    pack (mxLow (lo32 (s.eval env) * lo32 (a2S.eval env) + lo32 (f.eval env)))
      (mxLow (hi32 (s.eval env) * lo32 (b2S.eval env) + hi32 (f.eval env))) := by
  rw [resS, eval_orShl _ _ _ (by rw [eval_tr, hi32_pack]), eval_tr, lo32_pack,
    eval_maxS _ _ (by rw [eval_tr, hi32_pack]), eval_maxS _ _ (by rw [eval_hi, hi32_shr]), lo32_pack,
    lo32_pack, eval_tr, lo32_pack, eval_hi, lo32_shr, eval_sumS, lo32_pack, hi32_pack]

theorem eval_resLo : resLo.eval env =
    pack (mxLow (lo32 (env.vars 26) * lo32 (a2S.eval env) + lo32 (env.vars 25)))
      (mxLow (lo32 (env.vars 26) * lo32 (b2S.eval env) + lo32 (env.vars 25))) := by
  rw [resLo, eval_resS, eval_lane, eval_lane, eval_tr, eval_tr, lo32_pack, lo32_pack, lo32_pack,
    hi32_pack, lo32_pack, hi32_pack]
  rfl

theorem eval_resHi : resHi.eval env =
    pack (mxLow (hi32 (env.vars 26) * lo32 (a2S.eval env) + hi32 (env.vars 25)))
      (mxLow (hi32 (env.vars 26) * lo32 (b2S.eval env) + hi32 (env.vars 25))) := by
  rw [resHi, eval_resS, eval_lane, eval_lane, eval_hi, eval_hi, lo32_shr, lo32_shr, lo32_pack,
    hi32_pack, lo32_pack, hi32_pack]
  rfl

end

end ProverX64V3Clmul.Execute.SegRun.Own
