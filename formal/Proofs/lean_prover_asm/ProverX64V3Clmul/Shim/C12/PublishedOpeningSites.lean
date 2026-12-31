module

public import ProverX64V3Clmul.Ntt.RowsDisp.Open
public import ProverX64V3Clmul.Ntt.Transform.PoOpen
public import ProverX64V3Clmul.Ntt.Replicate.FnDispatch
public import ProverX64V3Clmul.Trace.Append.Body.SetOpen
public import ProverX64V3Clmul.Trace.Append.Body.DrowSite
public import ProverX64V3Clmul.Trace.Append.Body.XSite
public import ProverX64V3Clmul.Trace.Append.Body.XOpenOk
public import ProverX64V3Clmul.Mle.FillTab.PoolJoin
public import ProverX64V3Clmul.Mle.EvalPar.PoolJoin
public import ProverX64V3Clmul.Pool.FinishCall.PassPool
public import ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen
public import ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SiteKit
public import ProverX64V3Clmul.Trace.Append.Body.DrowOpening
public import ProverX64V3Clmul.Trace.Append.Body.SetOpening
public import ProverX64V3Clmul.Trace.Append.Body.XSiteView
public import ProverX64V3Clmul.Trace.Append.Body.XDispatch
public import ProverX64V3Clmul.Trace.Append.Body.KecPooled
public import ProverX64V3Clmul.Trace.Append.Body.MulPooled
public import ProverAsm.Layout.FnSite.Run
public import ProverAsm.Layout.X64.Build.D1Site
public import ProverAsm.Transcript.X64Tier.Grind.DispatchProof
public import ProverAsm.Runtime.X64.DispSite.Site

/-!
# C12.11: the opening of each real pooled dispatch site

The text of `publishedDispatchOpening` (`drafts/targets/C12.11.lean:18`) quantifies over an arbitrary dispatch site,
and over an `openCut` that no field of `DispSite`, `DispCode` or `AtHeadK` constrains. It cannot be proved: the run
reaches the state `o` at `k + openCut` is no information when `openCut` is not the site's checked window (the head
itself is such a state), and `JobAt`, `QuietOpen` need the window's check, `quietOpen_of`'s `check ... = true`.

`publishedDispatchOpeningSites` has one clause for each real site that proves its opening, each the statement of the
site's own theorem (`type_of%`, so the text is the theorem's), proved by that theorem:

- the sites of `Ntt/RowsDisp` and `Ntt/Transform`: `Opened.drainEntry`, whose `DrainEntry` holds `QuietOpen` of the
  site's window for every slot set (`opened`) and `drain`'s entry;
- the four sites of `Trace/Append/Body` that state `QuietOpen` at their opening: `SET`, the `DROW` site, the `PSite`s
  and `XOR`;
- the pooled tables of `Trace/Append/Body`, each its `Opening` (`QuietOpen`, `QuietWait`, the job's words in the `Pool`):
  `drow_opening`, `set_opening`, `PSite.At.opening`, `xor_opening`, `kec_opening`, `AtMOpen.openJob`;
- the three `KeccakGkr` sums sites, each `AtOpen.dispatchAt` (`DispatchAt`, with `opened : ∃ μ, QuietOpen …`);
- the sites whose dispatch theorem proves the opening as a step: `ReplicateFn.pool_dispatch`, `FillTab.pool_path`,
  `EvalPar.pool_path`, `SiteG.pool_run`, `FnSite.disp_run`, `D1.d1_core`, `Grind.dispatch_spec_ns` and
  `DispSite.disp_run`.
-/

namespace Deployment.C12

@[expose] public section

/-- C12.11, per real site. -/
def publishedDispatchOpeningSites : Prop :=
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

theorem publishedDispatchOpeningSites_holds : publishedDispatchOpeningSites :=
  ⟨@ProverX64V3Clmul.Ntt.RowsDisp.Opened.drainEntry,
   @ProverX64V3Clmul.Ntt.Transform.Opened.drainEntry,
   @ProverX64V3Clmul.Trace.Append.Body.AtSOpen.quietOpen,
   @ProverX64V3Clmul.Trace.Append.Body.AtDOpen.quietOpen,
   @ProverX64V3Clmul.Trace.Append.Body.PSite.At.quietOpen,
   @ProverX64V3Clmul.Trace.Append.Body.AtXOpen.quietOpen,
   @ProverX64V3Clmul.Ntt.ReplicateFn.pool_dispatch,
   @ProverX64V3Clmul.Mle.FillTab.pool_path,
   @ProverX64V3Clmul.Mle.EvalPar.pool_path,
   @ProverX64V3Clmul.Pool.FinishCall.SiteG.pool_run,
   @ProverAsm.Layout.FnSite.disp_run,
   @ProverAsm.Layout.X64.Build.D1.d1_core,
   @ProverAsm.Transcript.X64Tier.Grind.dispatch_spec_ns,
   @ProverAsm.Runtime.X64.DispSite.disp_run,
   @ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.AtOpen.dispatchAt,
   @ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve.AtOpen.dispatchAt,
   @ProverX64V3Clmul.KeccakGkr.OpenSite.AtOpen.dispatchAt,
   @ProverX64V3Clmul.Trace.Append.Body.drow_opening,
   @ProverX64V3Clmul.Trace.Append.Body.set_opening,
   @ProverX64V3Clmul.Trace.Append.Body.PSite.At.opening,
   @ProverX64V3Clmul.Trace.Append.Body.xor_opening,
   @ProverX64V3Clmul.Trace.Append.Body.kec_opening,
   @ProverX64V3Clmul.Trace.Append.Body.AtMOpen.openJob⟩

end

end Deployment.C12
