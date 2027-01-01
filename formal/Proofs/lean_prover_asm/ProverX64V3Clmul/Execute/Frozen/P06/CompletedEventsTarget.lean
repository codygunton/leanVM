import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
import ProverAsm.Heavy

/-!
# P.06: the corrected text of `completedEvents`, written out

The `def` has the words of `Frozen.P06.P06EventsFixed`. It is that text by definition (`completedEvents_eq`), so `Frozen.P06.p06_eventsFixed` proves it (`completedEvents_holds`).
-/

namespace Deployment.P06.Target

open Frozen.P06
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage (Image)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError walk Stop)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver reach prep Walk SizesBy WalkRoom segInit segmentCount eventsFit)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (NamedSetupStop SetupConditions eventually_tied namedSetupStop_of setupStops_ends)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy CallLib LaunchLib)

/-- **P.06: the completed events.** The text was corrected on 31 December 2026. The old text is `Frozen.P06.completedEvents`.

**Reason.** The old text lacks facts that the machine code needs, and its environment lets a dispatch write `TOPOLOGY`, which the code also reads. The prover's run does not have such an environment, so the old clauses on the dispatch do not speak of it.
`Frozen.P06.frozen_completedEvents_of` has each missing fact as a named hypothesis.

**Weaker than the old text.**
- More premises: more bodies in the placed code, alignments and the offset of `SCRATCH`; 160 bytes more stack for a claim; the bounds of the walk (`WalkIn`) and of the loop (`LoopBy`); the pool's state at the entry; room for each segment's events and no text of `2 ^ 59` bytes;
  `IN_TASK` clear at the launch; that the call may write what its dispatch writes.
- With no pool it also takes `SetupConditions`, which no theorem gives for a process.

**Stronger than the old text.**
- `LibDf` in the place of `DfKept`: only `bcmp` and the two setups are asked to return with the direction flag clear. `DfKept`, that no step of the process sets it, is false for a C library that copies backwards. Changed on 31 December 2026.
- Any environment that reads only `TOPOLOGY` will do, and any `Held` of the kit.
- It covers a pass after a setup of the pool in the same call.
- The launch comes with the pool's state.
- From the launch to the join a dispatch stops only at a failed allocation (`JoinedOrAbort`): no claim panics. The old text also allows `resume_unwind`.
- With no pool the stops inside the setup have names; the old text allows the ends of the setups' contracts (`TopologyInitEnd`, with any stop entry; `PoolInitEnd`). One of these ends, a refused thread, is where the code sees the refusal, before it aborts, so it is not a stop entry itself.

So neither text gives the other. `Frozen.P06.events_at_prove`: at the prover's own calls the premises of each clause hold, at each pass, under the premises of that theorem. -/
def completedEvents [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off → EventsLinked fns off → ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off →
  -- The serial walk returns with the model's walk.
  (∀ (K : WalkMem.MemWalkKit) (S k : Nat), libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
      walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) → WalkMem.WalkIn stop x →
      ∀ entry, WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry →
        Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧ WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data) ⟨entry, Host.addrOf k⟩) ∧
  -- A pass that dispatches comes to the launch, from the entry or from the loop's head.
  (∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k → CallFacts c → LoopBy s →
    (Leave.StartPre c ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl σ tb, Head c s es bl σ tb entry) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) → prep (execDriver c.plan) c.threads t (.ready p n v) →
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) entry) ∧
  -- From the launch the dispatch comes to the join, where each slot has the model's segment.
  (∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut),
    c.rt = rt → c.σ0.tls 0 = tls → Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw → CallFacts c → (∃ W, c.E = ExecOnce.topoEnv W) →
    ShortTexts c → EventsRoom c.plan →
    LaunchSeed c s t yp p n es bl own σ tb ob st → RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (∀ P l, WarmLaunch c P σ l tb (bl ++ own) st.data.dmem libcStack workerStack tls cell off → Eventually (step1 Host.exe) (JoinedOrAbort s t yp p n es ob gs c) st) ∧
    -- With no pool, under the conditions of the two setups: first the setup of the pool, or a stop inside it at an end with a name.
    ∀ I line Sd kl, ColdLaunch c I line Sd σ tb (bl ++ own) st.data.dmem libcStack workerStack tls off → SetupConditions rt tls off kl StartRefused st →
      Eventually (step1 Host.exe) (fun warm ↦ (AllocationAbort warm ∨ NamedSetupStop rt tls off kl StartRefused st warm) ∨
        ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧ Eventually (step1 Host.exe) (JoinedOrAbort s t yp p n es ob gs (c.rebase σ1 pn)) warm) st)

theorem completedEvents_eq [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.completedEvents fns rt libcStack workerStack tls cell off = Frozen.P06.P06EventsFixed fns rt libcStack workerStack tls cell off := rfl

theorem completedEvents_holds [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.completedEvents fns rt libcStack workerStack tls cell off := Frozen.P06.p06_eventsFixed

#guard_axioms completedEvents_eq
#guard_axioms completedEvents_holds

end Deployment.P06.Target
