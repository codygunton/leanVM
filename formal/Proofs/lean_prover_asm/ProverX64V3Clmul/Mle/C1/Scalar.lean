module

public import ProverX64V3Clmul.Mle.C1.ScalarStatement
public import ProverX64V3Clmul.Mle.EqEval.Exec
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Mle.MleEval.Exec
public import ProverX64V3Clmul.Block

/-!
# C1.02, the scalar products of the prover

- `c102Scalar`: `C102Scalar`, `eq_eval`'s product (directives 20 to 68 of `MultilinearEqEval.code`),
  from `EqEval.mul_spec` on the placed body;
- `c102BaseScale`: `C102BaseScale`, `mle_eval`'s `mul_base` (directives 199 to 223 of
  `MultilinearMleEval.code`), from `MleEval.k_spec` on the placed body.

Neither depends on a premise: the statements give the live operands and the table in the machine's registers, and `eventually_of_directives` runs Kraken's semantics of the block placed at `k`.
-/

namespace ProverX64V3Clmul.Mle.C1

open NativeRustcX64 LeanVM.Parameters ProverAsm.FieldE Deployment.C1
open ProverX64V3Clmul.Mle.EqEval (get_xmm lane_get_xmm regs_get_low)

public section

/-- An XMM register is the low `128`-bit lane of its ZMM register. -/
theorem xmm_eq_lane128 (z : RegZmms) (q : RegMm) :
    z.get (AvxReg.xmm q) = (z.get512 q).lane 128 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [RegZmms.get, AvxReg.base, AvxWidth.bits, BitVec.lane, BitVec.getLsbD_extractLsb'] at hi ⊢
  simp [BitVec.take, hi]

/-- An XMM register from its two low lanes. -/
theorem xmm_eq_pair (z : RegZmms) (q : RegMm) {x y : BitVec 64}
    (h0 : (z.get512 q).lane 64 0 = x) (h1 : (z.get512 q).lane 64 1 = y) :
    z.get (AvxReg.xmm q) = pair x y := by
  rw [get_xmm]
  exact congrArg₂ pair h0 h1

/-- **`eq_eval`'s product**, on the placed body. -/
theorem c102Scalar [Host] : C102Scalar := by
  intro k m a b hp h1a h1b h8 h9 h10 h11 h0
  have hk20 : ProverX64V3Clmul.Mle.EqEval.mulProg.IsInfixAt Host.prog (k + 20) :=
    ProverX64V3Clmul.Mle.EqEval.mulProg_eq ▸
      hp.1.slice' 20 49 (by rw [ProverX64V3Clmul.Mle.EqEval.code_len]; decide)
  refine eventually_of_directives hk20 ?_
  rw [ProverX64V3Clmul.Mle.EqEval.mulProg_length, sizesFrom_eq_ofFn]
  have hfold := foldl_sizesFrom hk20
  rw [ProverX64V3Clmul.Mle.EqEval.mulProg_length, show k + 20 + 49 = k + 69 by omega,
    sizesFrom_eq_ofFn] at hfold
  refine ProverX64V3Clmul.Mle.EqEval.mul_spec _ m _ _ _ a b (xmm_eq_pair _ _ h1a h1b)
    ((regs_get_low _ _).trans h8) ((regs_get_low _ _).trans h9) ((regs_get_low _ _).trans h10)
    ((regs_get_low _ _).trans h11) ((xmm_eq_lane128 _ _).trans h0) fun regs z sf _ _ hval => ?_
  simp only [Kraken.Effects.All]
  rw [hfold]
  refine ⟨rfl, trivial, ?_⟩
  simp only [lane_get_xmm _ _ 0 (by decide), lane_get_xmm _ _ 1 (by decide), regs_get_low] at hval
  exact hval

/-- **`mle_eval`'s `mul_base`**, on the placed body. -/
theorem c102BaseScale [Host] : C102BaseScale := by
  intro k m a b hp h6a h6b h0a h0b h2a h2b h1
  have hk199 : ProverX64V3Clmul.Mle.MleEval.kProg.IsInfixAt Host.prog (k + 199) := by
    have := hp.1.slice' 199 25 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)
    rwa [ProverX64V3Clmul.Mle.MleEval.k_eq] at this
  have hlK : ProverX64V3Clmul.Mle.MleEval.kProg.length = 25 := by decide
  refine eventually_of_directives hk199 ?_
  rw [hlK, sizesFrom_eq_ofFn]
  have hfold := foldl_sizesFrom hk199
  rw [hlK, show k + 199 + 25 = k + 224 by omega, sizesFrom_eq_ofFn] at hfold
  refine ProverX64V3Clmul.Mle.MleEval.k_spec _ m _ _ _ a b (xmm_eq_pair _ _ h6a h6b)
    (xmm_eq_pair _ _ h0a h0b) (xmm_eq_pair _ _ h2a h2b) ((xmm_eq_lane128 _ _).trans h1)
    fun regs z sf _ _ hval => ?_
  simp only [Kraken.Effects.All]
  rw [hfold]
  refine ⟨rfl, trivial, ?_⟩
  simp only [lane_get_xmm _ _ 1 (by decide), regs_get_low] at hval
  exact hval

end

#guard_axioms c102Scalar
#guard_axioms c102BaseScale

end ProverX64V3Clmul.Mle.C1
