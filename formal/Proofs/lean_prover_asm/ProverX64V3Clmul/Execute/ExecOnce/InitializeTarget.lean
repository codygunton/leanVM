import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverX64V3Clmul.Execute.ExecOnce.HeadKept
import ProverAsm.Heavy

/-!
# C6.10: the start of an execution

`InitializeExecution`: from a call of `execute_once` in a run of `cpu::prove`, every run comes to the first call of a walk, with the plan and the first state of the model's run, or to a stop; a call that the model refuses returns its error.

The state of `Runtime.Witness.Joint.once_meets` has all premises of the first part. `Runtime.Witness.Joint.c610_refusal_joint` shows the second part's premises on the host together; no state of a refused call is shown.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame)

/-- C6.10 (`execute.rs::execute_once`, `Plan::new`). The walk's call is produced from the call of `execute_once` that a run of `cpu::prove` makes
(`SeedCallFacts`), the plan and fresh model memory (`seedOf`: zero PC and steps, no row, the renumbered streams at cursor zero), not assumed.
The second part: a name of the advice given twice, or a main frame that is too large, returns that error, and no walk starts.
The stops: a failed allocation; for a run with no pool also a stop inside a setup that this call makes, at an end with a name.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def InitializeExecution [Host] (fns : List (Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  (RuntimeContracts rt libcStack workerStack tls cell off → GetenvDbgProfSpec rt libcStack → Frozen.P06.SeedLinked fns →
    ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off → Frozen.P06.SeedStacks startStack libcStack workerStack →
    ∃ H : WalkMem.HeldLaws, H.Held = Frozen.P06.EventsAt ∧
    ∀ (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (k ke ks : Nat) (pool : PoolSt) (w : Frozen.P06.RunStart) (kl : Nat),
      c.rt = rt → c.σ.tls 0 = tls → Frozen.P06.OnceRoom libcStack c →
      Placed ExecuteExecuteOnce.code k → Placed ExecuteMem.code ke → Placed SegmentsRun.code ks →
      ProverX64V3Clmul.Shim.StartProgram x p → WordAt c.m0.dmem (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel + 48#64) 4 0 →
      c.mf = p.decoded.mainFrame → c.mf < maxCells → c.names = p.decoded.witness.map Prod.fst →
      pool.At c.σ (c.σ.tls 0) cell off c.m0.dmem → Frozen.P06.SeedCallFacts tls off x p c seg w →
      (PoolUninit w.m0.dmem → ProverX64V3Clmul.DispKit.SetupConditions rt tls off kl ProverAsm.Runtime.Spawn.StartRefused ⟨c.m0, Host.addrOf k⟩) →
      let plan := Frozen.P06.planOf p
      let seed := Frozen.P06.seedOf p
      Eventually (step1 Host.exe) (fun st ↦ Frozen.P06.AllocationAbort st ∨
        (PoolUninit w.m0.dmem ∧ ProverX64V3Clmul.DispKit.NamedSetupStop rt tls off kl ProverAsm.Runtime.Spawn.StartRefused ⟨c.m0, Host.addrOf k⟩ st) ∨
        SegRun.Top.SeedCall c st.data ∧ NoWrap (reg st.data .rsi) 48 ∧ WalkMem.InsMatch plan x.prog ∧
        ∃ planBuffers,
          let K := WalkMem.fixedKit (ExecOnce.eoReads c planBuffers) H
          if seg then
            st.pc = Host.addrOf ks ∧ retOf st.data = Host.addrOf (k + 1230) ∧
            ∃ σ S Th bl tb, S + segRunFrame = c.S ∧ Frozen.P06.IsaTablesKept σ c.m0.dmem st.data.dmem ∧
              (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
              SegRunPre K (ExecOnce.topoEnv (SegRun.Top.DispatchWrites c pool Th)) rt S σ plan x.prog Th seed [] bl tb st.data
          else
            st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧ reg st.data .r9 = c.fr.base + 88#64 ∧
            ∃ σ S bl tb, S + WalkMem.walkFrame = c.S ∧ Frozen.P06.IsaTablesKept σ c.m0.dmem st.data.dmem ∧
              (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧ WalkMem.WalkMemPre K rt S σ plan x.prog seed [] .never bl tb st.data)
        ⟨c.m0, Host.addrOf k⟩) ∧
  ∀ (c : ExecOnce.Call) (k : Nat), Placed ExecuteExecuteOnce.code k → ExecOnce.Entry c → BcmpSpecDf c.S → ExecOnce.TwiceFormatSpec c.rt c.S →
    SegWalk.ExecErrorNewAllocSpec c.rt c.S → (c.GivenTwice ∨ maxCells ≤ c.mf) →
    Eventually (step1 Host.exe) (fun st ↦ ExecOnce.EarlyErrKept c st ∨ ExecOnce.HeadStop c st) ⟨c.m0, Host.addrOf k⟩

theorem InitializeExecution_holds [Host] fns rt a b c tls cell off : InitializeExecution fns rt a b c tls cell off :=
  ⟨fun h1 h2 h3 h4 h5 ↦ (Frozen.P06.p06_seedFixed h1 h2 h3 h4 h5).2, fun _ _ h1 h2 h3 h4 h5 h6 ↦ ExecOnce.early_run h1 h2 h3 h4 h5 h6⟩


#guard_axioms InitializeExecution_holds

end Deployment.C6.Target
