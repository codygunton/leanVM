import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
import ProverAsm.Heavy

/-!
# P.06: the statement of `completedEvents`, written out

The `def` has the words of `Frozen.P06.P06EventsFixed`. It is that statement by definition (`completedEvents_eq`), so `Frozen.P06.p06_eventsFixed` proves it (`completedEvents_holds`).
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
open ProverX64V3Clmul.DispKit (FirstAt cutHost LibraryAnswers RuntimeCode InBody PoolCodeAt Trace)
open ProverX64V3Clmul.Execute.WalkMem (walkMemCode)
open ProverX64V3Clmul.DispKit (NamedSetupStop SetupConditions eventually_tied namedSetupStop_of setupStops_ends)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy CallLib LaunchLib)

/-- **P.06: the completed events.** Three clauses: the serial walk, the way to the launch of a dispatch, and the dispatch up to the join. They cover also a pass after a setup of the pool in the same call.

**Premises**, each a fact that the machine code needs:
- the linked file (`EventsLinked`): the placed bodies, alignments and the offset of `SCRATCH`; and the stack of a claim;
- the bounds of the walk (`WalkIn`) and of the loop (`LoopBy`); the pool's state at the entry; room for each segment's events and no text of `2 ^ 59` bytes;
- at the launch: `IN_TASK` is clear, and the call may write what its dispatch writes;
- an environment that reads only `TOPOLOGY`. The code reads it, so a dispatch must not write it;
- `LibDf`: only `bcmp` and the two setups are asked to return with the direction flag clear. That no step of the process sets it (`DfKept`) is not asked: it is false for a C library that copies backwards;
- with no pool, `SetupConditions`, which no theorem gives for a process.

**Premises for "no state before is at this address"**, each on the addresses that code passes:
- `LibraryAnswers`: a call of the C library is one step to its return, as its contract says; `WakeAnswers`: a futex wake also with the model's own budget of stack, where `libcStack` is more;
- clause 1: the walk's return address is in none of the functions that it runs; clause 2: the linkage table's entry of `__tls_get_addr` does not pass the launch;
- clause 3, with no pool: `PoolCodeAt`. The code and the library of `POOL`'s setup have their contracts also where the join is data, so the setup, the library and a new thread's start do not pass the join. That is an assumption on the library and on a new thread's start.

**The ends.** The launch comes with the pool's state. With no pool the stops inside the setup have names. One of them, a refused thread, is where the code sees the refusal, before it aborts, so it is not a stop entry itself.

From the launch to the join a dispatch stops only at a failed allocation (`JoinedOrAbort`): no claim panics.

**The first arrival.** In clauses 1 and 2 no state before the end is at the end's address. Clause 3 speaks of one execution `r` from the launch. A place of `r` before the join, and at the join's address, is inside a dispatch to the pool that `r` has made (`InDispatch`): `drain` was called, and the end that `drain`'s contract
names is still to come. Nothing is said of the addresses that a dispatch passes before this end. With no pool, no place before the lock after the setup is at the join's address.

`Frozen.P06.events_at_prove`: at the prover's own calls the premises of each clause hold, at each pass, under the premises of that theorem.

`Frozen.P06.completedEvents` is another text, kept as a record. It lacks facts of this list, and neither text gives the other. `Frozen.P06.frozen_completedEvents_of` has each fact that it lacks as a named hypothesis. -/
def completedEvents [H : Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  LibraryAnswers rt libcStack tls → RuntimeCode rt libcStack workerStack tls cell off → EventsLinked fns off →
  -- The serial walk returns with the model's walk. No state before is at its return address, which is in none of the functions that the walk runs.
  (∀ (K : WalkMem.MemWalkKit) (S k : Nat), libcStack + 3344 ≤ S → Placed ExecuteMem.code k →
    ∀ σ plan prog (x : WalkState GPow) es stop bl tb b m r ks,
      walk plan stop x.2.2 x.1 x.2.1 = (.ok (b, m, r, ks) : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) → WalkMem.WalkIn stop x →
      ∀ entry, entry.fsBase = Host.tp → (∀ F ∈ Isa.OnceCall.code :: walkMemCode, ∀ j, Placed F j → ¬ InBody j F.length (retOf entry)) → ¬ Host.library.entry (retOf entry) →
        WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb entry →
        FirstAt (· = retOf entry) (fun st ↦ AllocationAbort st ∨
          st.pc = retOf entry ∧ rspOf st.data = rspOf entry + 8#64 ∧ WalkMem.WalkMemPost K rt S σ plan prog x es stop bl entry st.data) ⟨entry, Host.addrOf k⟩) ∧
  -- A pass that dispatches comes to the launch, from the entry or from the loop's head. No state before is at the launch's address.
  (∀ (c : SegRun.Top.Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (entry : MachineState),
    @PltJmp (cutHost H (c.k + 2006)) "__tls_get_addr" → entry.data.fsBase = Host.tp → c.rt = rt → c.σ0.tls 0 = tls → libcStack + 3344 ≤ c.S → Placed SegmentsRun.code c.k → CallFacts c → LoopBy s →
    (Leave.StartPre c ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ s = c.x0 ∧ entry.data = c.m0 ∧ entry.pc = Host.addrOf c.k ∨
      ∃ es bl σ tb, Head c s es bl σ tb entry) →
    Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) → prep (execDriver c.plan) c.threads t (.ready p n v) →
    FirstAt (· = Host.addrOf (c.k + 2006)) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) entry) ∧
  -- From the launch the dispatch comes to the join, where each slot has the model's segment. In the execution `r` no place before is at the join's address, but inside the dispatch to the pool.
  (∀ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (r : Nat → MachineState),
    WakeAnswers rt → Trace r → r 0 = st → st.data.fsBase = Host.tp → c.rt = rt → c.σ0.tls 0 = tls → Placed SegmentsRun.code c.k → Placed ExecuteRunClosure0.code kw → CallFacts c → (∃ W, c.E = ExecOnce.topoEnv W) →
    ShortTexts c → EventsRoom c.plan →
    LaunchSeed c s t yp p n es bl own σ tb ob st → RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    (∀ P l, WarmLaunch c P σ l tb (bl ++ own) st.data.dmem libcStack workerStack tls cell off → JoinsFirst libcStack workerStack cell off s t yp p n es ob gs c r 0) ∧
    -- With no pool, under the conditions of the two setups: first the setup of the pool, or a stop inside it at an end with a name. No place before is at the join's address.
    ∀ I line Sd kl, ColdLaunch c I line Sd σ tb (bl ++ own) st.data.dmem libcStack workerStack tls off → SetupConditions rt tls off kl StartRefused st → PoolCodeAt (c.k + 2131) rt tls off kl →
      ∃ i, (NamedSetupStop rt tls off kl StartRefused st (r i) ∨ ∃ σ1 pn, ColdSetupAt c σ σ1 pn st (r i) ∧ JoinsFirst libcStack workerStack cell off s t yp p n es ob gs (c.rebase σ1 pn) r i) ∧
        ∀ l < i, (r l).pc ≠ Host.addrOf (c.k + 2131))

theorem completedEvents_eq [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.completedEvents fns rt libcStack workerStack tls cell off = Frozen.P06.P06EventsFixed fns rt libcStack workerStack tls cell off := rfl

theorem completedEvents_holds [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.completedEvents fns rt libcStack workerStack tls cell off := Frozen.P06.p06_eventsFixed

#guard_axioms completedEvents_eq
#guard_axioms completedEvents_holds

end Deployment.P06.Target
