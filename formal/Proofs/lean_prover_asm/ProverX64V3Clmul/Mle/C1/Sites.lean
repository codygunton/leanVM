module

public import ProverX64V3Clmul.Mle.C1.SitesStatement
public import ProverX64V3Clmul.Mle.EqEval.Exec
public import ProverX64V3Clmul.Mle.MleEval.Exec

/-!
# C1.08: the field sites of four placed bodies

`c108FieldSites`: `C108FieldSites`, for any four placements. Each site is a slice of its body (`List.IsInfixAt.slice'`) placed with the body. The product and the two `mle_eval` sites are equal to their programs by `mulProg_eq`, `k_eq` and `rowTail_eq`; the other two are slices as stated.
-/

namespace Deployment.C1

open NativeRustcX64 ProverX64V3Clmul.Field

public section

theorem c108FieldSites [Host] (ke kd km kp : Nat) : C108FieldSites ke kd km kp := by
  intro he hd hm hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := he.1.slice' 20 49 (by rw [ProverX64V3Clmul.Mle.EqEval.code_len]; decide)
    rwa [ProverX64V3Clmul.Mle.EqEval.mulProg_eq] at this
  · have := hm.1.slice' 199 25 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)
    rwa [ProverX64V3Clmul.Mle.MleEval.k_eq] at this
  · have := hm.1.slice' 139 18 (by have := ProverX64V3Clmul.Mle.MleEval.code_len; omega)
    rwa [ProverX64V3Clmul.Mle.MleEval.rowTail_eq] at this
  · exact hd.1.slice' 64 96 (by decide +kernel)
  · exact hp.1.slice' 85 10 (by decide +kernel)

end

#guard_axioms c108FieldSites

end Deployment.C1
