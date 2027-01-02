module

public import ProverX64V3Clmul.Mle.C1.SitesStatement
public import ProverX64V3Clmul.Mle.C1.Scalar
public import ProverX64V3Clmul.Mle.C1.Packed
public import ProverX64V3Clmul.Mle.EqEval.Exec
public import ProverX64V3Clmul.Mle.MleEval.Exec

/-!
# C1.08: the field sites of four placed bodies

`c108FieldSites`: `C108FieldSites`, for any four placements. Each site is a slice of its body (`List.IsInfixAt.slice'`) placed with the
body. The product and the two `mle_eval` sites are equal to their programs by `mulProg_eq`, `k_eq` and `rowTail_eq`; the other two are
slices as stated. The covering theorems: `c102Scalar`, `c102BaseScale` and `c102_packed` at the placement, `rowTail_site` here from
`MleEval.rowTail_spec` on the placed body, and `Powers.edgeA`.
-/

namespace Deployment.C1

open NativeRustcX64 ProverX64V3Clmul.Field ProverX64V3Clmul.Mle.C1
open ProverX64V3Clmul.Mle.EqEval (regs_get_low)
open ProverX64V3Clmul (eventually_of_directives foldl_sizesFrom sizesFrom_eq_ofFn)
open ProverAsm.FieldE

public section

/-- **`mle_eval`'s reductions of a row's sums**, on the placed body. -/
theorem rowTail_site [Host] {k : Nat} (hp : Placed MultilinearMleEval.code k) : RowTailSite k := by
  intro m l0 l1 h0 h1 e0 e1 hg h2a h2b h3a h3b h1a h1b h4a h4b
  have hk : ProverX64V3Clmul.Mle.MleEval.rowTailProg.IsInfixAt Host.prog (k + 139) := by
    have := hp.1.slice' 139 18 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)
    rwa [ProverX64V3Clmul.Mle.MleEval.rowTail_eq] at this
  have hl : ProverX64V3Clmul.Mle.MleEval.rowTailProg.length = 18 := by decide
  refine eventually_of_directives hk ?_
  rw [hl, sizesFrom_eq_ofFn]
  have hfold := foldl_sizesFrom hk
  rw [hl, show k + 139 + 18 = k + 157 by omega, sizesFrom_eq_ofFn] at hfold
  refine ProverX64V3Clmul.Mle.MleEval.rowTail_spec _ m _ _ _ l0 l1 h0 h1 e0 e1 ((xmm_eq_lane128 _ _).trans hg)
    (xmm_eq_pair _ _ h2a h2b) (xmm_eq_pair _ _ h3a h3b) (xmm_eq_pair _ _ h1a h1b) (xmm_eq_pair _ _ h4a h4b)
    fun regs z sf _ _ h2 h11 => ?_
  simp only [Kraken.Effects.All]
  rw [hfold]
  rw [ProverX64V3Clmul.Mle.EqEval.get_xmm] at h2
  refine ⟨rfl, trivial, ?_, ?_, ?_⟩
  · have h := congrArg (BitVec.lane 64 0) h2
    simp only [lane_pair_zero] at h
    exact h
  · have h := congrArg (BitVec.lane 64 1) h2
    simp only [lane_pair_one] at h
    exact h
  · simp only [regs_get_low] at h11
    exact h11

theorem c108FieldSites [Host] (ke kd km kp : Nat) : C108FieldSites ke kd km kp := by
  intro he hd hm hp
  refine ⟨⟨?_, fun m a b ↦ c102Scalar ke m a b he⟩, ⟨?_, fun m a b ↦ c102BaseScale km m a b hm⟩, ⟨?_, rowTail_site hm⟩,
    ⟨hd.1.slice' 64 96 (by decide +kernel), fun old rk O half B q d0 st ↦ c102_packed kd old rk O half B q d0 st hd⟩,
    ⟨hp.1.slice' 85 10 (by decide +kernel), fun _ _ _ _ _ _ _ hpre hA ↦ ProverX64V3Clmul.Field.Powers.edgeA hpre hp hA⟩⟩
  · have := he.1.slice' 20 49 (by rw [ProverX64V3Clmul.Mle.EqEval.code_len]; decide)
    rwa [ProverX64V3Clmul.Mle.EqEval.mulProg_eq] at this
  · have := hm.1.slice' 199 25 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)
    rwa [ProverX64V3Clmul.Mle.MleEval.k_eq] at this
  · have := hm.1.slice' 139 18 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)
    rwa [ProverX64V3Clmul.Mle.MleEval.rowTail_eq] at this

end

#guard_axioms rowTail_site
#guard_axioms c108FieldSites

end Deployment.C1
