module

public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.PolySym
public import ProverX64V3Clmul.Field.Powers.Mul

/-!
# `bind`'s `poly_eval`: the parts' values

The terms of `PolySym` evaluated: with `r`'s limbs and their sums in XMM1, XMM4, XMM2, XMM0
(`RIn`) and the accumulator `a` in XMM5 and RDX (`AccIn`), the products of `q3` and `q5` are the
words of `mulUnreduced a r` (`prod3`, `prod5`); with the unreduced coefficients in a part's
registers, the reductions of `q4` and `q6` plus the coefficient are `gf2_64::reduce`'s
(`red4_eval`, `red6_eval`, `red2_eval`), so the accumulator becomes `a * r + c`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr
  reduce_asm vecOk_table lane64_pair_zero lane64_pair_one toNat_shr60_lt mul8_eq tableLanes zS xr cl
  eval_zS)

@[expose] public section

/-- `r`'s limbs and their sums in XMM1, XMM4, XMM2 and XMM0, as `q1` leaves them. -/
def RIn [Kraken.Labels] (env : Env) (r : F192) : Prop :=
  (vr .mm1 0).eval env = r.c0 ∧ (vr .mm1 1).eval env = r.c1 ∧
    (vr .mm4 0).eval env = r.c2 ^^^ r.c0 ∧ (vr .mm4 1).eval env = r.c2 ^^^ r.c1 ∧
    (vr .mm2 0).eval env = r.c2 ∧ (vr .mm0 1).eval env = r.c1 ^^^ r.c0

/-- The accumulator `a` in XMM5 (limbs 0, 1) and RDX (limb 2). -/
def AccIn [Kraken.Labels] (env : Env) (a : F192) : Prop :=
  (vr .mm5 0).eval env = a.c0 ∧ (vr .mm5 1).eval env = a.c1 ∧ (Sym.reg .rdx).eval env = a.c2

/-- The unreduced coefficient `d` in vector register `v`'s two lanes. -/
def DIn [Kraken.Labels] (env : Env) (v : RegMm) (d : BitVec 128) : Prop :=
  (vr v 0).eval env = lo64 d ∧ (vr v 1).eval env = hi64 d

/-- The coefficient `c`'s limbs at offset `o` of region 1. -/
def CIn [Kraken.Labels] (env : Env) (o : Nat) (c : F192) : Prop :=
  (cL o).eval env = c.c0 ∧ (cL (o + 8)).eval env = c.c1 ∧ (cL (o + 16)).eval env = c.c2

end

public section

variable [Kraken.Labels] {env : Env}

/-! ## The products -/

/-- **`q3`'s products** are the words of `mulUnreduced a r`. -/
theorem prod3 {a r : F192} (hr : RIn env r) (ha : AccIn env a) :
    (d0S .clmul).eval env = lo64 (mulUnreduced a r).d0 ∧ (d0S .clmulhi).eval env = hi64 (mulUnreduced a r).d0 ∧
    (d1S .clmul).eval env = lo64 (mulUnreduced a r).d1 ∧ (d1S .clmulhi).eval env = hi64 (mulUnreduced a r).d1 ∧
    (d2S .clmul).eval env = lo64 (mulUnreduced a r).d2 ∧ (d2S .clmulhi).eval env = hi64 (mulUnreduced a r).d2 := by
  obtain ⟨r0, r1, r40, r41, r20, r01⟩ := hr
  obtain ⟨a0, a1, a2⟩ := ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [d0S, d1S, d2S, eval_xr, eval_cl_lo, eval_cl_hi, mulUnreduced_eq, lo64_xor, hi64_xor,
    r0, r1, r40, r41, r20, r01, a0, a1, a2] <;> ac_rfl

/-- **`q5`'s products** are the words of `mulUnreduced a r`. -/
theorem prod5 {a r : F192} (hr : RIn env r) (ha : AccIn env a) :
    (e0S .clmul).eval env = lo64 (mulUnreduced a r).d0 ∧ (e0S .clmulhi).eval env = hi64 (mulUnreduced a r).d0 ∧
    (e1S .clmul).eval env = lo64 (mulUnreduced a r).d1 ∧ (e1S .clmulhi).eval env = hi64 (mulUnreduced a r).d1 ∧
    (e2S .clmul).eval env = lo64 (mulUnreduced a r).d2 ∧ (e2S .clmulhi).eval env = hi64 (mulUnreduced a r).d2 := by
  obtain ⟨r0, r1, r40, r41, r20, r01⟩ := hr
  obtain ⟨a0, a1, a2⟩ := ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [e0S, e1S, e2S, eval_xr, eval_cl_lo, eval_cl_hi, mulUnreduced_eq, lo64_xor, hi64_xor,
    r0, r1, r40, r41, r20, r01, a0, a1, a2] <;> ac_rfl

/-! ## The reductions -/

theorem eval_shr60' (s : Sym) :
    (Sym.bin .shr .W64 s (.lit 60)).eval env = s.eval env >>> 60 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

/-- **The lookup of two top nibbles.** -/
theorem eval_spS (h0 h1 : Sym) {j : Nat} (hj : j < 2) :
    (spS h0 h1 j).eval env = gSpillOf ((if j = 0 then h0 else h1).eval env >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)]
      (n := 128) (pair (h0.eval env >>> 60) (h1.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr60' h0).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr60' h1).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at h
  rw [spS, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

theorem eval_maskS (h : Sym) : (maskS h).eval env = h.eval env >>> 60 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [maskS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h' : i < 32
  · simp [h', hi]
  · simp only [h', hi]
    simp [show 92 + (i - 32) = 60 + i by omega]

/-- **The lookup of one top nibble.** -/
theorem eval_tqS (h : Sym) : (tqS h).eval env = gSpillOf (h.eval env >>> 60) := by
  have hM : VecOk env [maskS h, maskS h] (n := 128) (pair (h.eval env >>> 60) (h.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_maskS h).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_maskS h).symm
    | k + 2, hk => omega
  have h' := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at h'
  rw [tqS, ← h', shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

theorem shl3_eval (s : Sym) :
    (Sym.bin .shl .W64 s (.lit 3)).eval env = s.eval env <<< 3 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]

theorem mul8_eval (s : Sym) :
    (Sym.bin .mul .W64 s (.lit 8)).eval env = s.eval env <<< 3 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact mul8_eq _

/-- **`q4`'s reduction**: `lo`, `hi` a coefficient's words, `s` the lookup of `hi`'s nibble. -/
theorem red4_eval {lo hi s c : Sym} (hs : s.eval env = gSpillOf (hi.eval env >>> 60)) :
    (red4 lo hi s c).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) ^^^ c.eval env := by
  rw [← reduce_asm]
  simp only [red4, eval_xr, shl3_eval, eval_zS, hs]
  ac_rfl

/-- **`q6`'s reduction.** -/
theorem red6_eval {lo hi s c : Sym} (hs : s.eval env = gSpillOf (hi.eval env >>> 60)) :
    (red6 lo hi s c).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) ^^^ c.eval env := by
  rw [← reduce_asm]
  simp only [red6, eval_xr, shl3_eval, eval_zS, hs]
  ac_rfl

/-- **`d2`'s reduction.** -/
theorem red2_eval (lo hi c : Sym) :
    (red2 lo hi c).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) ^^^ c.eval env := by
  rw [← reduce_asm]
  simp only [red2, eval_xr, mul8_eval, eval_zS, eval_tqS]
  ac_rfl

/-! ## A step -/

omit [Kraken.Labels] in
/-- `Field.reduce` on a coefficient's words. -/
theorem reduce_words (d : BitVec 128) :
    ProverAsm.Field.reduceHalves (lo64 d) (hi64 d) = ProverAsm.Field.reduce d := rfl

omit [Kraken.Labels] in
/-- **One step**, `a * r + c`, limb by limb: the reductions of `mulUnreduced a r` plus `c`. -/
theorem step_limbs (a r c : F192) :
    (F192.add (mul a r) c) = ⟨ProverAsm.Field.reduce (mulUnreduced a r).d0 ^^^ c.c0,
      ProverAsm.Field.reduce (mulUnreduced a r).d1 ^^^ c.c1,
      ProverAsm.Field.reduce (mulUnreduced a r).d2 ^^^ c.c2⟩ := by
  simp only [F192.add, mul, F192Unreduced.reduce_eq]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
