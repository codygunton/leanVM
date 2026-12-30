module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run: its stops, each at its place in the run (x86-64)

**`once_tied`**: in the run from a given state, `execute_once` returns with its postcondition or stops at one of these:

- a failed allocation (`AllocAbort`), anywhere;
- a stop inside a setup of the pool that this run calls (`SetupStopIn`).

No capacity overflow of its own is among them: the segments' claims stop only at a failed allocation too. `resume_unwind` can be a stop inside a setup, as `SetupStopIn` allows each
stop entry there.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs SetupStopIn setupStops_abort)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- **`execute_once` in the published run's call of `cpu::prove`**, its stops in the run from `s0`: a failed allocation; a stop inside a setup. The premises
are `once_closed_in`'s. At the end of the run from `s0`, `eventually_tied` leaves these two only. -/
theorem once_tied {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  have hset := setupStops_abort (rt := rt.withBudget Sl) (tb := tb) (off := off) (s0 := s0) (G := fun st ↦ AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st)
    (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
  exact once_closed_seg hpl hkm hcode h hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hset.alloc (fun _ h ↦ h) allocAbort_ok hset
    (segRun_closed hps h hx loaded hsp hv hser hf hRC hdk h1 h2 h3 hset)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied
