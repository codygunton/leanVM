module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Walks
public import ProverX64V3Clmul.Field.Powers.Mul

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the value

`MUL`'s product (`M`, `A`, `B` to `X`) is `F192`'s `mul` of `a`'s lanes (ghosts 25, 26, 27) and
`b`'s (22, 23, 24), as `Field.Powers`' loop body: the unreduced coefficients (`eval_d0R_lo`, ...),
reduced (`Field.Powers.eval_cT`, `eval_c2T`): `prod_lanes`. `XOR`'s sum is their `add`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers

public section

variable [Kraken.Labels] (env : Env)

theorem eval_d0R_lo : (d0R .clmul).eval env = lo64 (mulUnreduced (pOf env) (xOf env)).d0 := by
  simp only [d0R, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d0R_hi : (d0R .clmulhi).eval env = hi64 (mulUnreduced (pOf env) (xOf env)).d0 := by
  simp only [d0R, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d1R_lo : (d1R .clmul).eval env = lo64 (mulUnreduced (pOf env) (xOf env)).d1 := by
  simp only [d1R, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f192Of]
  ac_rfl

theorem eval_d1R_hi : (d1R .clmulhi).eval env = hi64 (mulUnreduced (pOf env) (xOf env)).d1 := by
  simp only [d1R, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f192Of]
  ac_rfl

omit [Kraken.Labels] in
/-- `reduce` of a 128-bit coefficient, by its qwords. -/
theorem reduce_halves (p : BitVec 128) :
    ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by
  rw [ProverAsm.FieldE.reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]

/-- **`MUL`'s product**: from `M`'s environment through `A`'s and `B`'s (the edges' ghosts `σM`,
`σA`), `X`'s lanes (`σB`) are `mul` of `a`'s lanes and `b`'s. -/
theorem prod_lanes (eM eA eB : Env) (hA : ∀ j, eA.vars j = (sv σM j).eval eM)
    (hB : ∀ j, eB.vars j = (sv σA j).eval eA) :
    (⟨(sv σB 50).eval eB, (sv σB 51).eval eB, (sv σB 52).eval eB⟩ : F192) =
      mul (pOf eM) (xOf eM) := by
  have e50 : (sv σB 50).eval eB = ProverAsm.Field.reduceHalves (eA.vars 31) (eA.vars 33) := by
    show eB.vars 37 = _
    rw [hB 37]
    exact eval_cT eA (j := 0) (by decide)
  have e51 : (sv σB 51).eval eB = ProverAsm.Field.reduceHalves (eA.vars 32) (eA.vars 34) := by
    show eB.vars 38 = _
    rw [hB 38]
    exact eval_cT eA (j := 1) (by decide)
  have e52 : (sv σB 52).eval eB = ProverAsm.Field.reduceHalves (eB.vars 35) (eB.vars 36) :=
    eval_c2T eB
  have h31 : eA.vars 31 = lo64 (mulUnreduced (pOf eM) (xOf eM)).d0 := (hA 31).trans (eval_d0R_lo eM)
  have h32 : eA.vars 32 = lo64 (mulUnreduced (pOf eM) (xOf eM)).d1 := (hA 32).trans (eval_d1R_lo eM)
  have h33 : eA.vars 33 = hi64 (mulUnreduced (pOf eM) (xOf eM)).d0 := (hA 33).trans (eval_d0R_hi eM)
  have h34 : eA.vars 34 = hi64 (mulUnreduced (pOf eM) (xOf eM)).d1 := (hA 34).trans (eval_d1R_hi eM)
  have h35 : eB.vars 35 = lo64 (mulUnreduced (pOf eM) (xOf eM)).d2 :=
    (hB 35).trans ((hA 35).trans (eval_d2T_lo eM))
  have h36 : eB.vars 36 = hi64 (mulUnreduced (pOf eM) (xOf eM)).d2 :=
    (hB 36).trans ((hA 36).trans (eval_d2T_hi eM))
  rw [e50, e51, e52, h31, h32, h33, h34, h35, h36, mul, F192Unreduced.reduce_eq, reduce_halves,
    reduce_halves, reduce_halves]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
