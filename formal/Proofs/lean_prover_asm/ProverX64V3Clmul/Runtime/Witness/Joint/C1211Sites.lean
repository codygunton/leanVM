import ProverX64V3Clmul.Runtime.Witness.Joint.C1211Outer

/-!
# C12.11's clauses on the joint host: one in full, the others' missing states

`Deployment.C12.Target.publishedDispatchOpening` (`Shim/C12/PublishedOpeningSitesTarget.lean`) has 23 clauses. Their
outer premises hold together on `hostS` (`c1211_outer`). Here:

- **`Grind.dispatch_spec_ns`** (clause 13): its premises are all outer (three placements, `DrainSpecMachine`,
  `grindClaimStack ≤ S`, the budget, `StaticsGot`, `IN_TASK` outside `ThreadRo`); its site state (`DispatchPre`) is inside
  its conclusion. So the clause holds on `hostS` with every premise met (`grind_clause`): `grind`'s window dispatch meets
  `DispatchSpecNS` for the runtime `wrt 64`, a claim's stack of `144 + grindClaimStack`, the dispatcher's cell, `IN_TASK`
  and `SCRATCH`.
- The other 22 clauses each take a premise on their site's state at the opening (or just before the publication) that no
  host on main produces. For each, the premise that is missing, with its definition, and whether it was checked not to be
  false. "Not checked" means that nobody showed a state meeting it, nor that none can.

| # | Clause | Missing site state (definition) | False? |
|---|---|---|---|
| 1 | `Ntt.RowsDisp.Opened.drainEntry` | `RowsDisp.Opened` (`Ntt/RowsDisp/Lock.lean:35`), `Pre` (`Ntt/RowsDisp/Site.lean:150`), `PoolSite` (`:163`) | not checked |
| 2 | `Ntt.Transform.Opened.drainEntry` | `Transform.Opened` (`Ntt/Transform/PoLock.lean:33`), `Pre` (`Ntt/Transform/Facts.lean:69`), `PubShared`, `VtOff`, `PoolSite` (`Ntt/Transform/PoSite.lean:145`) | not checked |
| 3 | `Trace.Append.Body.AtSOpen.quietOpen` | `AppendCallSite` (`Trace/Append/CallPre.lean:224`), `AtSOpen` (`Trace/Append/Body/SetOpen.lean:48`) | not checked |
| 4 | `Trace.Append.Body.AtDOpen.quietOpen` | `AppendCallSite`, `AtDOpen` (`Trace/Append/Body/DrowSite.lean:32`), `P.Ok` of the site's `DrowPool` | not checked |
| 5 | `Trace.Append.Body.PSite.At.quietOpen` | `AppendCallSite`, `PSite.At` (`Trace/Append/Body/XSite.lean:113`) | not checked |
| 6 | `Trace.Append.Body.AtXOpen.quietOpen` | `AppendCallSite`, `AtXOpen` (`Trace/Append/Body/XOpen.lean:106`), `XHead` (`Trace/Append/Body/XHead.lean:76`), `XOpenSt` (`XOpen.lean:93`) | not checked |
| 7 | `Ntt.ReplicateFn.pool_dispatch` | `RX.Pre` (`Ntt/Replicate/FnBasic.lean:130`), `ReplicateFn.AtOpen` (`Ntt/Replicate/FnLock.lean:59`), `2 ≤ X.T`, `2 ≤ ntask X.cap` and the bound against `X.S` | not checked |
| 8 | `Mle.FillTab.pool_path` | `FillTabPre` (`Mle/FillTab/Contract.lean:232`), `AtDisp` (`Mle/FillTab/Task.lean:28`) | not checked |
| 9 | `Mle.EvalPar.pool_path` | `Base` (`Mle/EvalPar/Mid.lean:67`), `Ent` (`Mle/EvalPar/Ent.lean:31`), `EntJ` (`Mle/EvalPar/Layout.lean:52`), `EntryOk` at the entry, `AtGo` (`Mle/EvalPar/TaskRun.lean:40`) | not checked |
| 10 | `Pool.FinishCall.SiteG.pool_run` | `PassCtx` (`Pool/FinishCall/PassCtx.lean:53`), `JobPreWide` (`Pool/FinishCall/PassPool.lean:77`), `Pub` (`:92`), `JobRunsIn` (`:145`), the registers at the opening | not checked |
| 11 | `Layout.FnSite.disp_run` | `Caller` (`Layout/FnSite/Open.lean:41`), `Way` (`:56`), `FnSite.AtOpen` (`:81`), `FnSite.JobAt` (`Layout/FnSite/Run.lean:34`) | not checked |
| 12 | `Layout.X64.Build.D1.d1_core` | `EntryOk` at the build's entry, the frame's numbers, the vtable and constant facts, `D1.AtOpen` (`Layout/X64/Build/D1Site.lean:54`) | not checked |
| 14 | `Runtime.X64.DispSite.disp_run` | `Pt` (`Runtime/X64/DispSite/Open.lean:40`), `DispSite.AtOpen` (`:61`), `JobTo` (`Runtime/X64/DispSite/Site.lean:60`) | not checked |
| 15 | `KeccakGkr.StepSums.SiteOpen.AtOpen.dispatchAt` | `SiteOpen.AtOpen` (`KeccakGkr/StepSums/SiteOpen.lean:75`) | not checked |
| 16 | `KeccakGkr.StepSums.SiteProve.AtOpen.dispatchAt` | `SiteProve.AtOpen` (`KeccakGkr/StepSums/SiteProve.lean:75`) | not checked |
| 17 | `KeccakGkr.OpenSite.AtOpen.dispatchAt` | `OpenSite.AtOpen` (`KeccakGkr/RowsSums/SiteKit.lean:80`), `P.Ok` (`:111`) | not checked |
| 18 | `Trace.Append.Body.drow_opening` | `AppendCallSite`, `TLoopEndAt` (`Trace/Append/Body/TabDrop.lean:71`), `DPool` (`Trace/Append/Body/DrowPool.lean:153`), `OpenG` (`XOpen.lean:78`), `AState` (`Trace/Append/Body/Resize.lean:75`) | not checked |
| 19 | `Trace.Append.Body.set_opening` | `AppendCallSite`, `SLoopEndAt` (`Trace/Append/Body/SetClear.lean:41`), `SPool` (`Trace/Append/Body/SetPub.lean:67`), `PoolWayFreeNew` (`Trace/Append/Body/PoolFree.lean:59`), `OpenG` | not checked |
| 20 | `Trace.Append.Body.PSite.At.opening` | `AppendCallSite`, `PSite.At` (`XSite.lean:113`), `CounterRoom` | not checked |
| 21 | `Trace.Append.Body.xor_opening` | `AppendCallSite`, `AtXOpen`, `XHead`, `XOpenSt` | not checked |
| 22 | `Trace.Append.Body.kec_opening` | `AppendCallSite`, `kecSite.At` (`PSite.At` at `Trace/Append/Body/KecPool.lean:94`), `CounterRoom` | not checked |
| 23 | `Trace.Append.Body.AtMOpen.openJob` | `AppendCallSite`, `AtMOpen` (`Trace/Append/Body/MulPooled.lean:56`) | not checked |

Clause 14, the generic kit: `Pt` and `DispSite.AtOpen` can be produced for `Plan::new`'s site in `execute_once`
(`ExecOnce.PlanJob.site`, checked by `site_ok`) from a state like `Joint/ReadyHead.lean`'s, `AtOpen` from `Pt` by `at_open`.
The only producer of `JobTo` on main is `PlanJob.PlanAt.jobTo` (`Execute/ExecOnce/PlanJob/SiteJob.lean:142`), which takes
`PlanAt` (the plan's hint lists in memory) and the closure's contract `ClosFn` for each worker; no host on main has either.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.TranscriptTier

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C12.11's clause 13 on `hostS`, every premise met**: `grind`, its closure and `first_nonce` are placed, `drain` meets
its contract at `144 + grindClaimStack` bytes, and the image's two facts hold, so `grind`'s window dispatch meets
`DispatchSpecNS`. -/
theorem grind_clause : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k ∧
    ProverAsm.Transcript.X64Tier.Grind.DispatchSpecNS k (wrt 64) (144 + grindClaimStack) WarmProve.cellW
      (EntryProve.tbP + addrOf inTaskDtpoffLabel) (startOf cellsAt scratchDtpoffLabel) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨k, hg⟩, ⟨_, hc⟩, ⟨_, hn⟩, -, -, -, -, -, -,
    ⟨hd, hcl, hb, hA, hB⟩, -⟩ := c1211_outer
  exact ⟨k, hg, (Deployment.C12.Target.publishedDispatchOpening_holds).2.2.2.2.2.2.2.2.2.2.2.2.1 hg hc hn hd hcl hb hA hB⟩

#guard_axioms grind_clause

end ProverX64V3Clmul.Runtime.Witness.Joint
