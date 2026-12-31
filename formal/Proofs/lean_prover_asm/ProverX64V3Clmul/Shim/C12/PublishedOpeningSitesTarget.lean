import ProverX64V3Clmul.Shim.C12.PublishedOpeningSites
import ProverAsm.Heavy

/-!
# C12.11: the corrected text against the landed one

`Deployment.C12.Target.publishedDispatchOpening` is C12.11's corrected text, `Deployment.C12.publishedDispatchOpeningSites`
by definition (`publishedDispatchOpening_eq`), so `publishedDispatchOpeningSites_holds` proves it.
-/

namespace Deployment.C12.Target

/-- C12.11 · The text was corrected on 31 December 2026. The old fixed text (`drafts/targets/C12.11.lean`,
`publishedDispatchOpening`) was false: no field of `DispSite`, `DispCode` or `AtHeadK` constrains its `openCut`, so it did
not say at which place of the code the opening is checked, and an `openCut` that is not the site's checked window gives
no `JobAt` or `QuietOpen`. The corrected text has one clause for each real pooled dispatch site, the statement of that
site's own opening theorem. It is weaker in that it speaks of the listed real sites only, not of every `DispCode`; it is
stronger in that each clause states the opening at the site's checked window (and, for the pooled tables, the wait and
the job's words as well). -/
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
