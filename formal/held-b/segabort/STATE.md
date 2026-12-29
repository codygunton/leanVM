# E53 = E26: state at the pause

**Label: DEV runs only (kernel type checking off, heavy_decide native). No kernel run, no credit yet.** Base tip 131, `0db5b7944638877b3d9ca395a83f76ef33591748`. Rules file read at sha256 311310e9744f90ac097396465b10c1b9eb5e3c29360df41e030b29cda384495c.
No sorry, no axiom, no raised limit in the patches. No landing, no commit.

## Files
- `patch/1-runtime.patch` (16 files), `2-leaves.patch` (58), `3-chain.patch` (14); apply in this order with `patch -p1` on tip 131. Together they give `t/` byte for byte (checked). `SHA256SUMS`. `run.sh NAME [--kernel] MODULES` sends `t/` to the lane.
- `PAGE.md`: the operator's questions (inequality, bounds, host). Its sections 4 and 5 are older than this note: see "Decisions" below.

## What the patches do
1. **Runtime.** `RunCfg.Ok.stop` asks only for `AtAllocFailure st ∧ AbortStop st`; a claim's `Stp` is exactly that. The pilot route `ghost_alloc` is removed.
2. **Leaves.** `grow_one` with a local bound (`GrowOneS`: old block < 2^62 bytes). `handle_error` after a null pointer: RDI is a nonzero literal, from the walks. The worker's stream copy: the size check is dead. Names in error texts: `Short`, `NoLong` (`SegWalk/ShortNames.lean`), one new field in each record of the walk.
3. **Chain.** `JoinStop st := AtAllocFailure st ∧ AbortStop st`: no `resume_unwind`. Two constants go up in `LaunchLib` (`SmallLive c.rt`, `NoLong c.K.reads`). At the top both come from one scaffold premise `ShortRuns rt` (no 2^56 consecutive bytes in live blocks).

## Checks
|Run|Tree|END|Result|
|---|---|---|---|
|segcallees2-85, `sab-7.txt`|58af3d2270|05:49:05: 1149 compiled, 11 failed, 9 of 16 targets green|green: `SegWalk.HandlerCallees`, `SegRun.Worker.Claim` (`seg_claims`), `FormatRun`, `PopFail.Spec`, `ErrNew.Spec`, `Closure20`, `ShuntNext.Spec`, `GrowOne.Run`, `SegRunOnce`|
|segcallees2-86, `sab-8.txt`|5e705a18f4|06:01:19: 1678 compiled, 14 failed, 0 of 16 green (all are above `ClaimOnce`)|errors of their own only in the 5 files below|

- **Green (dev), as of run 85:** layers 1 and 2 complete, with all of `walk::<Segment>`, the worker and the claims. After it only `ClaimOnce` and `ShortNames` changed (`ShortRuns`, `run_add`, `noLong_reads`).
- **Red in run 86, corrected in the text, NOT RUN:** `ClaimOnce` (one name), `ExecOnce/OnceReal` (one side of an `or`), `Top/Prep/JoinRan` (two arguments), `ExecOnce/OnceSeed` (`subst`).
- **Red, NOT corrected: `ExecOnce/OnceClosed`** (lines 120, 128), see the first missing fact.
- In run 86 the other chain files (`SegJobOk`, `SegDispatch`, `Join`, `JoinCold`, `Joins`, `CallLibOf`, `OnceRuns`, `OnceCallees`, `OnceEnd`, `OnceAll`) had no error of their own. That is not green.

## First missing fact
`OnceStops.tied` takes `Cs := JoinStop` as the stops of the PLAN's claims (`once_claim`, `PlanJob.closureFn`). These still stop at any `AtAllocFailure`, also at a capacity overflow, and `StopsOk` holds for them only by `resume_unwind`. So the end theorem keeps `resume_unwind` until the plan's claims have the strong stop too. This is a second dispatch, not in the first order of E53. The same method applies: `closureFn` under `AbortStop`.

## Then, in this order
1. Run the 5 corrected files and the chain (dev). Rebase on SrcPcs' SegRunCalls and the DfKept removal: `OnceCallees`, `OnceRuns`, `OnceClosed` change there.
2. **Names: `ShortRuns` must go.** `NoLong (eoReadsOf …)` does NOT follow from P.08's premises: its blocks are `Vec`s by capacity, and a capacity is known only below 2^63. Contents instead of capacities do not help: each hint owns a copy of its name, so 2^28 hints with one name of 2^32 bytes are permitted.
   The true source is `OnceFits.names` (< 2^32), carried beside the frozen states through `walk::<Mem>` and Top's loops. The interface at the launch is `Prep.LaunchNames c d` (SegJobOk.lean); only `launchNames_of` has to be replaced. Function names: `shimRepr` has none, so that part is easy.
3. **The five bounded vectors off `SmallLive`** (pending, fixups, row chunks with KECCAK's, lanes, link lists and spread's stack): each site takes `GrowOneS` and gives the bound from the step count (PAGE.md, section 3).
4. **The worker's copy of the streams:** use `StartProgram.streams` or `SegRunPre.streamsLen` for `SegJob.Ok.small`.
5. **Events:** try the reachable bound first. If it fails: one premise at that one `grow_one` call ("this realloc's old block < 2^62 bytes", or "the runtime refuses a request of 2^62 bytes or more"). `SmallLive` then goes away.
6. Clean up: delete `SegWalk/{Arith,Deref,Jump,Set}/Claim.lean` (no importers, pilot route); remove `Stands` and `Sim.others` in `Runtime/Ghost/Lift.lean` and correct its module text. Then the kernel run.

## Decisions (Main, operator)
`SmallLive` and `ShortRuns` are scaffolds only, not final premises. No change of frozen definitions (rule 12: `SitesAt`, `StreamNameIn`, `eoReadsOf`). No wider stop.

Proof: none in kernel mode. Reviewed: no. Statement/trust: no trusted file changed; open premise `ShortRuns rt` in `once_closed_in`.
