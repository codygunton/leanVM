import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverAsm.Heavy

/-!
# P.06: the corrected text of `executionSeed`, written out

The `def` has the words of `Frozen.P06.P06SeedFixed`. It is that text by definition (`executionSeed_eq`), so `Frozen.P06.p06_seedFixed` proves it (`executionSeed_holds`).
-/

namespace Deployment.P06.Target

open Frozen.P06
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul
open ProverAsm.Runtime.Hrk (EntropyAt EntropyBlocked EntropyEndless HrkCallsOn PathMaskAt Seen)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (Later NamedSetupStop OrUnmet PoolSetupEnd Runs SetupConditions SetupStopOf SetupsEnd Trace eventually_tied later_of_eventually namedSetupStop_of setupStops_ends)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites)

/-- **P.06: the start and the seed of the execution.** The text was corrected on 31 December 2026. The old text is `Frozen.P06.executionSeed`.

**Reason.** The old text lacks facts that the machine code needs, and it asks that the function for random bytes returns, which a real system does not promise. `Frozen.P06.frozen_executionSeed_of` has each missing fact as a named hypothesis.

**Weaker than the old text.**
- More premises: 28 more bodies in the placed code; `TABLES` not at the address 0; more stack; `start`'s data and statics in the form of its proof; a valid input; a call of `execute_once` that a run of `cpu::prove` makes, where the witness's elements own their
  blocks; `DBG_PROF` not set (the old text said it of `std::env::var` at the call).
- More ends of `start`: the system refuses the random bytes, a request is asked again for ever, or a request has no answer.
- More ends of `execute_once`, only for a run that starts with no pool: a stop inside a setup of the pool, at an end with a name. This takes `SetupConditions`, which no theorem gives for a process.

**Stronger than the old text.**
- `LibDf` in the place of `DfKept`: only `bcmp` and the two setups are asked to return with the direction flag clear. `DfKept`, that no step of the process sets it, is false for a C library that copies backwards. Changed on 31 December 2026.
- It does not ask that the function for random bytes returns, only what each of the five library functions does if it returns.
- It drops the separate facts of the call of `execute_once`. The run that makes the call gives them.

So neither text gives the other. `Frozen.P06.seed_at_prove`: at the prover's own calls the premises of both clauses hold, under the premises of that theorem. -/
def executionSeed [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  -- `DBG_PROF` is not set: an approved limit of the statement.
  ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack →
  SeedLinked fns → ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off → SeedStacks startStack libcStack workerStack →
  -- In each execution `r`, `start` returns with the program and with `TABLES` built, or an allocation fails, or a request for random bytes does not give them.
  (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    ∀ (r : Nat → MachineState) (i : Nat) (V : Seen) (e : BitVec 64), Trace r → HrkCallsOn r rt libcStack e V →
    ∀ σ x R buf cap m, r i = ⟨m, Host.addrOf k⟩ → σ.tls 0 = tls → StartPreK rt startStack (StartWrites tls) tls σ x R buf cap m → PathMaskAt m.dmem →
      ∃ j, i ≤ j ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostTables rt startStack σ x m (r j).data ∨
        AllocationAbort (r j) ∨ RandomBytesEnd r V e i j)) ∧
  -- `execute_once` comes from its entry to the interpreter's call.
  ∃ H : WalkMem.HeldLaws, H.Held = EventsAt ∧
  ∀ (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (k ke ks : Nat) (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt) (w : RunStart) (kl : Nat),
    c.rt = rt → c.σ.tls 0 = tls → OnceRoom libcStack c →
    Placed ExecuteExecuteOnce.code k → Placed ExecuteMem.code ke → Placed SegmentsRun.code ks →
    Shim.StartProgram x p → WordAt c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 →
    c.mf = p.decoded.mainFrame → c.mf < maxCells → c.names = p.decoded.witness.map Prod.fst →
    pool.At c.σ (c.σ.tls 0) cell off c.m0.dmem → SeedCallFacts tls off x p c seg w →
    -- Only for a run with no pool: the conditions of the two setups.
    (PoolUninit w.m0.dmem → SetupConditions rt tls off kl StartRefused ⟨c.m0, Host.addrOf k⟩) →
    let plan := planOf p
    let seed := seedOf p
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      -- Only for a run with no pool: a stop inside a setup of the pool, at an end with a name.
      (PoolUninit w.m0.dmem ∧ NamedSetupStop rt tls off kl StartRefused ⟨c.m0, Host.addrOf k⟩ st) ∨
      SeedCall c st.data ∧ NoWrap (reg st.data .rsi) 48 ∧ WalkMem.InsMatch plan x.prog ∧
      ∃ planBuffers,
        let K := WalkMem.fixedKit (ExecOnce.eoReads c planBuffers) H
        if seg then
          st.pc = Host.addrOf ks ∧ retOf st.data = Host.addrOf (k + 1230) ∧
          ∃ σ S T bl tb, S + ExecOnce.segRunFrame = c.S ∧
            IsaTablesKept σ c.m0.dmem st.data.dmem ∧
            (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
            ExecOnce.SegRunPre K (ExecOnce.topoEnv (DispatchWrites c pool T))
              rt S σ plan x.prog T seed [] bl tb st.data
        else
          st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧
          reg st.data .r9 = c.fr.base + 88#64 ∧ ∃ σ S bl tb,
            S + WalkMem.walkFrame = c.S ∧ IsaTablesKept σ c.m0.dmem st.data.dmem ∧
            (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
            WalkMem.WalkMemPre K rt S σ plan x.prog seed [] .never bl tb st.data)
      ⟨c.m0, Host.addrOf k⟩

theorem executionSeed_eq [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.executionSeed fns rt startStack libcStack workerStack tls cell off = Frozen.P06.P06SeedFixed fns rt startStack libcStack workerStack tls cell off := rfl

theorem executionSeed_holds [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.executionSeed fns rt startStack libcStack workerStack tls cell off := Frozen.P06.p06_seedFixed

#guard_axioms executionSeed_eq
#guard_axioms executionSeed_holds

end Deployment.P06.Target
