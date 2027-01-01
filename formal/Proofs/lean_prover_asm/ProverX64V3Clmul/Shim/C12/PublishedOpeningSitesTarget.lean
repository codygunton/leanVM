import ProverX64V3Clmul.Shim.C12.PublishedOpeningSites
import ProverAsm.Heavy

/-!
# C12.11: the statement and the theorem that proves it

`Deployment.C12.Target.publishedDispatchOpening` is the statement that `publishedDispatchOpeningSites_holds` proves; it is `Deployment.C12.publishedDispatchOpeningSites` by definition (`publishedDispatchOpening_eq`).
-/

namespace Deployment.C12.Target

/-- C12.11 · The opening of each real pooled dispatch site: one clause for each, the statement of that site's own opening theorem, at the site's checked window (and, for the pooled tables, the wait and the job's words as well).

**It speaks of the listed real sites only**, not of every `DispCode`: no field of `DispSite`, `DispCode` or `AtHeadK` constrains the `openCut`, the place of the code where the opening is checked, and one that is not the site's checked window gives no `JobAt` or `QuietOpen`. -/
def publishedDispatchOpening : Prop :=
  (type_of% @ProverX64V3Clmul.Ntt.RowsDisp.Opened.drainEntry) ∧
  (type_of% @ProverX64V3Clmul.Ntt.Transform.Opened.drainEntry) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.AtSOpen.quietOpen) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.AtDOpen.quietOpen) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.PSite.At.quietOpen) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.AtXOpen.quietOpen) ∧
  (type_of% @ProverX64V3Clmul.Ntt.ReplicateFn.pool_dispatch) ∧
  (type_of% @ProverX64V3Clmul.Mle.FillTab.pool_path) ∧
  (type_of% @ProverX64V3Clmul.Mle.EvalPar.pool_path) ∧
  (type_of% @ProverX64V3Clmul.Pool.FinishCall.SiteG.pool_run) ∧
  (type_of% @ProverAsm.Layout.FnSite.disp_run) ∧
  (type_of% @ProverAsm.Layout.X64.Build.D1.d1_core) ∧
  (type_of% @ProverAsm.Transcript.X64Tier.Grind.dispatch_spec_ns) ∧
  (type_of% @ProverAsm.Runtime.X64.DispSite.disp_run) ∧
  (type_of% @ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.AtOpen.dispatchAt) ∧
  (type_of% @ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve.AtOpen.dispatchAt) ∧
  (type_of% @ProverX64V3Clmul.KeccakGkr.OpenSite.AtOpen.dispatchAt) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.drow_opening) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.set_opening) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.PSite.At.opening) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.xor_opening) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.kec_opening) ∧
  (type_of% @ProverX64V3Clmul.Trace.Append.Body.AtMOpen.openJob)

theorem publishedDispatchOpening_eq : Deployment.C12.Target.publishedDispatchOpening = Deployment.C12.publishedDispatchOpeningSites :=
  rfl

theorem publishedDispatchOpening_holds : Deployment.C12.Target.publishedDispatchOpening :=
  Deployment.C12.publishedDispatchOpeningSites_holds

#guard_axioms publishedDispatchOpening_eq
#guard_axioms publishedDispatchOpening_holds

end Deployment.C12.Target
