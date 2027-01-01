import ProverX64V3Clmul.Execute.ExecOnce.RestartAny
import ProverAsm.Heavy

/-!
# C6.20: `execute_as`, its restart and its return

`RestartRejectedExecution`: the first call of `execute_once`, its return, and for `None` the second call without segments. `CompleteExecutionReturn`: the return of `execute_as` with the program's serial run or its fault.

`eventsFit` is a premise of its own: `ValidInput` does not give it. `Runtime.Witness.Joint.c620_state` shows a state at the entry of `execute_as`, in a run of `cpu::prove`, with all premises of both for a program that halts.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame ExecLoaded)
open ProverX64V3Clmul.DispKit (SetupStopIn)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- C6.20 restart (`execute.rs::execute_as`), in the call of `cpu::prove` at `m`, with the premises of `CompleteExecutionReturn`. The first call of `execute_once`, with segments and its precondition; its
return with a result, or a stop; and then: for `None` (the first word `2 ^ 64 - 1`) the second call, without segments, on the same inputs, with the lanes' `Vec` empty again and the precondition of a fresh run
(`AtSecondOnce`); otherwise the return with the first call's result and lanes (`Done`). For a program whose serial run halts the first call gives that run or `None`; for one whose serial run fails, that fault or `None`.
The stops: a failed allocation; and, only where the pool was not set up, a stop inside a setup that this call makes.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def RestartRejectedExecution [Host] (rt : Runtime) (tb : BitVec 64) (off S0 Sw Sc S Te k : Nat) (x : Input) (σ : RtState) (H0 : BitVec 64 → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let Z : BitVec 64 → Prop := fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q
  Placed ExecuteExecuteWith.code k → (∃ k, Placed ExecuteExecuteOnce.code k) → (∃ k, Placed SegmentsRun.code k) → (∃ k, Placed ExecuteMemMem.code k) →
  (∃ k, Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) → (∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k) → ExecOnce.OnceCode → SegRunPlaced → ProverX64V3Clmul.Execute.ExtraPlaced →
  PublishStart rt tb off S0 x program bl x.rho σ H0 m → ExecLoaded Z σ m tb off → ProverX64V3Clmul.Shim.StartProgram x program → ValidInput x → eventsFit x.adv = true →
  RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off → ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off → GetenvDbgProfSpec rt rt.budget →
  rt.budget + 6128 ≤ Sc → Sc + SegRun.workerFrame ≤ Sw → Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame → S + segRunFrame + ExecOnce.frameSize + 672 ≤ Te →
  let V := publishVocab tb off σ m m.dmem
  let PR := ProverAsm.Model.End.Repr.callRepr.only (· = program)
  let So := S + segRunFrame + ExecOnce.frameSize
  let Goes (C : ProverAsm.Model.Orch.Callees (EntryTypes RunTrace Unit)) (R : OnceRel RunTrace Unit) (XR : ExecRepr RunTrace Unit) : Prop :=
    ∀ σ' H' program' bl' (m' : MachineData), ProverX64V3Clmul.Shim.ExecuteWith.In V Z σ m PR rt Te σ' H' x program' bl' m' →
      Eventually (step1 Host.exe) (fun first ↦ first.pc = Kraken.label! executeOnceLabel ∧ ExecuteOncePre V Z σ m PR rt So σ' H' x program' bl' true first.data ∧
        Eventually (step1 Host.exe) (fun back ↦ (AllocAbort back ∨ PoolUninit m.dmem ∧ SetupStopIn rt tb off ⟨m', Kraken.label! executeWithLabel⟩ back) ∨ ∃ σ1 H1, back.pc = Host.addrOf (k + 19) ∧
          ProverX64V3Clmul.Shim.ExecuteWith.OnceAt V Z σ m XR rt σ' H' m' (R program' true) 328 σ1 H1 (fun _ ↦ 0) back.data ∧
          Eventually (step1 Host.exe) (fun out ↦
            let tag := ProverAsm.Model.End.fieldOf back.data.dmem (ProverX64V3Clmul.Shim.ExecuteWith.base m' + 328#64) 0
            (tag ≠ 2 ^ 64 - 1 ∧ ProverX64V3Clmul.Shim.ExecuteWith.Done V C XR rt Te σ' H' x program' m' out) ∨
            tag = 2 ^ 64 - 1 ∧ ProverX64V3Clmul.Shim.ExecuteWith.AtSecondOnce V Z σ m PR R XR rt Te So σ' H' x program' bl' m' k σ1 H1 out) back) first) ⟨m', Kraken.label! executeWithLabel⟩
  (∀ m1 (y : WalkState GPow) es, SerialRun x program m1 y es →
    ∀ C, (∀ p, ProverAsm.Contract.Prove.EntryImage.OnceRuns C (oneRun (ExecOnce.serialExec program y es) ⟨y.2.2.toList⟩) x p) →
      Goes C (oneRun (ExecOnce.serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Unit ProverAsm.Contract.Prove.PagesOf)) ∧
  ∀ e, RunFails x program e → Goes (faultCallees e) (faultRun e) (faultRepr Unit)

theorem RestartRejectedExecution_holds [Host] rt tb off S0 Sw Sc S Te k x σ H0 program bl m : RestartRejectedExecution rt tb off S0 Sw Sc S Te k x σ H0 program bl m := by
  intro a1 ⟨ko, a2⟩ ⟨ks, a3⟩ ⟨km, a4⟩ a5 a6 a7 a8 a9 hst hld made hv hf hRC hdk hge b1 b2 b3 b4
  refine ⟨fun m1 y es hser C hC σ' H' program' bl' m' hIn ↦ ?_, fun e he σ' H' program' bl' m' hIn ↦ ?_⟩
  · obtain ⟨Stp, hc, hs⟩ := ExecOnce.stops_by_pool (s0 := ⟨m', Kraken.label! executeWithLabel⟩)
      (P := fun Stp ↦ ExecuteOnceSharedIn Stp _ _ (oneRun (ExecOnce.serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Unit ProverAsm.Contract.Prove.PagesOf) _ _ _ _ _ _) fun Et Ep hN ↦
      ExecOnce.once_known_ends (Sl := rt.budget) hf a2 a3 a4 a7 a8 a9 hst hld made hv hser hRC hdk (ExecOnce.envLookup_once a5 a6 hge hst hRC b1 b3) b1 b2 b3 _ hN
    exact (ExecOnce.runs_of (ExecOnce.restart_any a1 hC hc b4 hIn)).mono fun _ ⟨⟨e1, e2, h⟩, hr⟩ ↦ ⟨e1, e2, (ExecOnce.runs_of h).mono fun _ ⟨h, hr'⟩ ↦ h.imp_left (hs _ (hr.trans hr'))⟩
  · obtain ⟨Stp, hc, hs⟩ := ExecOnce.stops_by_pool (s0 := ⟨m', Kraken.label! executeWithLabel⟩)
      (P := fun Stp ↦ ExecuteOnceSharedIn Stp _ _ (faultRun e) (faultRepr Unit) _ _ _ _ _ _) fun Et Ep hN ↦
      ExecOnce.once_tied_fault_ends (Sl := rt.budget) a2 a3 a4 a7 a8 a9 hst hld made hv he hRC hdk (ExecOnce.envLookup_once a5 a6 hge hst hRC b1 b3) b1 b2 b3 hf _ hN
    exact (ExecOnce.runs_of (ExecOnce.restart_any a1 (faultCallees_runs e x) hc b4 hIn)).mono fun _ ⟨⟨e1, e2, h⟩, hr⟩ ↦ ⟨e1, e2, (ExecOnce.runs_of h).mono fun _ ⟨h, hr'⟩ ↦ h.imp_left (hs _ (hr.trans hr'))⟩

/-- C6.20 complete execution return (`execute.rs::execute_as`, `execute_once`), in the call of `cpu::prove` at `m`. For a program whose serial run halts, `execute_as` returns that run
(`serialExec`: memory, cycles, ordered unwritten reads, the six tables in serial order, the counts, and the span `1 + max(max_pc_count, max_cell_count)`), in the serial run's pages or one more, and its lanes,
whether its segments were kept or rejected. For one whose serial run fails, it returns that fault and its PC.
The stops: a failed allocation; and, only where the pool was not set up, a stop inside a setup that this call makes. The relation to the statement's executor is another theorem (`executeAsSeg_simE`, `Input.FaultsWith`).
`eventsFit`: no instruction's hints look at more than `2 ^ 30 - 8` cells. It is a premise on the input that `ValidInput` does not give, and stays until a bound on the heap's blocks is decided.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def CompleteExecutionReturn [Host] (rt : Runtime) (tb : BitVec 64) (off S0 Sw Sc S Te : Nat) (x : Input) (σ : RtState) (H0 : BitVec 64 → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let Z : BitVec 64 → Prop := fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q
  (∃ k, Placed ExecuteExecuteWith.code k) → (∃ k, Placed ExecuteExecuteOnce.code k) → (∃ k, Placed SegmentsRun.code k) → (∃ k, Placed ExecuteMemMem.code k) →
  (∃ k, Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) → (∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k) → ExecOnce.OnceCode → SegRunPlaced → ProverX64V3Clmul.Execute.ExtraPlaced →
  PublishStart rt tb off S0 x program bl x.rho σ H0 m → ExecLoaded Z σ m tb off → ProverX64V3Clmul.Shim.StartProgram x program → ValidInput x → eventsFit x.adv = true →
  RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off → ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off → GetenvDbgProfSpec rt rt.budget →
  rt.budget + 6128 ≤ Sc → Sc + SegRun.workerFrame ≤ Sw → Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame → S + segRunFrame + ExecOnce.frameSize + 672 ≤ Te →
  let V := publishVocab tb off σ m m.dmem
  let PR := ProverAsm.Model.End.Repr.callRepr.only (· = program)
  let Ends (C : ProverAsm.Model.Orch.Callees (EntryTypes RunTrace Unit)) (XR : ExecRepr RunTrace Unit) : Prop :=
    ∀ σ' H' program' bl' (m' : MachineData), ProverX64V3Clmul.Shim.ExecuteWith.In V Z σ m PR rt Te σ' H' x program' bl' m' →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧ ExecuteWithSharedPost V C XR rt Te σ' H' x program' m' st.data) ∨ AllocAbort st ∨
        PoolUninit m.dmem ∧ SetupStopIn rt tb off ⟨m', Kraken.label! executeWithLabel⟩ st) ⟨m', Kraken.label! executeWithLabel⟩
  (∀ m1 (y : WalkState GPow) es, SerialRun x program m1 y es →
    ∀ C, (∀ p, ProverAsm.Contract.Prove.EntryImage.OnceRuns C (oneRun (ExecOnce.serialExec program y es) ⟨y.2.2.toList⟩) x p) → Ends C (pagedReprOf Unit ProverAsm.Contract.Prove.PagesOf)) ∧
  ∀ e, RunFails x program e → Ends (faultCallees e) (faultRepr Unit)

theorem CompleteExecutionReturn_holds [Host] rt tb off S0 Sw Sc S Te x σ H0 program bl m : CompleteExecutionReturn rt tb off S0 Sw Sc S Te x σ H0 program bl m := by
  intro ⟨kx, a1⟩ ⟨ko, a2⟩ ⟨ks, a3⟩ ⟨km, a4⟩ a5 a6 a7 a8 a9 hst hld made hv hf hRC hdk hge b1 b2 b3 b4
  refine ⟨fun m1 y es hser C hC σ' H' program' bl' m' hIn ↦ ?_, fun e he σ' H' program' bl' m' hIn ↦ ?_⟩
  · obtain ⟨Stp, hc, hs⟩ := ExecOnce.stops_by_pool (s0 := ⟨m', Kraken.label! executeWithLabel⟩) (P := fun Stp ↦ ExecuteWithShared Stp _ _ C _ _ _ _ _ _ _) fun Et Ep hN ↦
      ExecOnce.executor_any hf a1 a2 a3 a4 a5 a6 a7 a8 a9 hst hld made hv hRC hdk hge b1 b2 b3 b4 _ hN hser hC
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hIn
    exact (ExecOnce.runs_of (hc σ' H' program' bl' m' ⟨h1, h2, h3, h4, h5, h6, h7⟩)).mono fun _ ⟨h, hr⟩ ↦ h.imp_right (hs _ hr)
  · obtain ⟨Stp, hc, hs⟩ := ExecOnce.stops_by_pool (s0 := ⟨m', Kraken.label! executeWithLabel⟩) (P := fun Stp ↦ ExecuteWithShared Stp _ _ (faultCallees e) (faultRepr Unit) _ _ _ _ _ _) fun Et Ep hN ↦
      ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec a1 (faultCallees_runs e x)
        (ExecOnce.once_tied_fault_ends (Sl := rt.budget) a2 a3 a4 a7 a8 a9 hst hld made hv he hRC hdk (ExecOnce.envLookup_once a5 a6 hge hst hRC b1 b3) b1 b2 b3 hf _ hN) b4
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hIn
    exact (ExecOnce.runs_of (hc σ' H' program' bl' m' ⟨h1, h2, h3, h4, h5, h6, h7⟩)).mono fun _ ⟨h, hr⟩ ↦ h.imp_right (hs _ hr)


#guard_axioms RestartRejectedExecution_holds
#guard_axioms CompleteExecutionReturn_holds

end Deployment.C6.Target
