import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverX64V3Clmul.Shim.ExecuteJoin.StartFirst
import ProverAsm.Heavy

/-!
# P.06: the statement of `executionSeed`, written out

The first clause says more than that of `Frozen.P06.P06SeedFixed`: the run comes to the return address of `start` for the first time (`Frozen.P06.start_first`). The second clause has the words of `P06SeedFixed`, whose proof gives it.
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
open ProverX64V3Clmul.DispKit (LibraryAnswers RuntimeCode Later NamedSetupStop OrUnmet PoolSetupEnd Runs SetupConditions SetupStopOf SetupsEnd Trace eventually_tied later_of_eventually namedSetupStop_of setupStops_ends)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites)

/-- **P.06: the start and the seed of the execution.** Two clauses: `start`, and `execute_once` up to the interpreter's call.

**Premises**, each a fact that the machine code needs:
- the placed bodies; `TABLES` not at the address 0; the stacks; `start`'s data and statics in the form of its proof; a valid input;
- a call of `execute_once` that a run of `cpu::prove` makes, where the witness's elements own their blocks. That run gives the facts of the call;
- `DBG_PROF` is not set;
- the C library by its answers (`LibraryAnswers`), and the code beside it (`RuntimeCode`);
- for a run that starts with no pool, `SetupConditions`, which no theorem gives for a process.

**The ends of `start` without random bytes.** That a request for random bytes returns is not asked, since a real system does not promise it; asked is only what each of the five library functions does if it returns. So `start` can also end
where the system refuses the bytes, where a request is asked again for ever, or where a request has no answer.

**The ends of `execute_once` with no pool**: also a stop inside a setup of the pool, at an end with a name.

`Frozen.P06.seed_at_prove`: at the prover's own calls the premises of both clauses hold, under the premises of that theorem, but for the four of the first clause on `start`'s return address.

`Frozen.P06.executionSeed` is another text, kept as a record. It lacks facts of this list, and neither text gives the other. `Frozen.P06.frozen_executionSeed_of` has each fact that it lacks as a named hypothesis. -/
def executionSeed [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  LibraryAnswers rt libcStack tls → RuntimeCode rt libcStack workerStack tls cell off →
  -- `DBG_PROF` is not set: an approved limit of the statement.
  ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack →
  SeedLinked fns → SeedStacks startStack libcStack workerStack →
  -- In each execution `r`, `start` returns with the program and with `TABLES` built, or an allocation fails, or a request for random bytes does not give them. No place of `r` before is at `start`'s return address. This address is in none of
  -- the functions that `start` runs and is no entry of the library, and the library's calls for random bytes and the stub of `__tls_get_addr` do not pass it.
  (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    ∀ (r : Nat → MachineState) (i : Nat) (V : Seen) (e : BitVec 64), Trace r → (r 0).data.fsBase = Host.tp → HrkCallsOn r rt libcStack e V →
    ∀ σ x R buf cap m, r i = ⟨m, Host.addrOf k⟩ → σ.tls 0 = tls → StartPreK rt startStack (StartWrites tls) tls σ x R buf cap m → PathMaskAt m.dmem →
      Frozen.P08.Clear ProverX64V3Clmul.Shim.ExecuteJoin.startBodies [retOf m] → ¬ Host.library.entry (retOf m) → RandomOff [retOf m] r rt libcStack e V → @PltJmp (Frozen.P08.exitHost [retOf m]) "__tls_get_addr" →
      ∃ j, i ≤ j ∧ (∀ l, i ≤ l → l < j → (r l).pc ≠ retOf m) ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostTables rt startStack σ x m (r j).data ∨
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

theorem executionSeed_holds [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) :
    Deployment.P06.Target.executionSeed fns rt startStack libcStack workerStack tls cell off := by
  intro hL hP hG hF hS
  have hRC := hP.contracts hL
  have h := Frozen.P06.p06_seedFixed (startStack := startStack) hRC hG hF (hP.libDf hL) hS
  refine ⟨fun k hk r i V e hr hbase hrand σ x R buf cap m hi ht hpre hmask hA hlib hoff hplt ↦ ?_, h.2⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, htls, hplt0, _⟩, _⟩ := id hRC
  subst ht
  have L : ProverX64V3Clmul.Shim.ExecuteJoin.StartHost rt libcStack (σ.tls 0) := ⟨⟨k, hk⟩, startPlaced_of hF.placed, hF.random, .of_contracts hRC, htls, hplt0, hF.tables⟩
  obtain ⟨j, h1, h2, h3⟩ := start_first L hL hS.start hk hr hbase hrand hoff hplt hA hlib hi hpre hmask
  exact ⟨j, h1, h2, h3.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, startPostTables_of c⟩) (.imp_left fun h ↦ ⟨h.1, h.2.1⟩)⟩

#guard_axioms executionSeed_holds

end Deployment.P06.Target
