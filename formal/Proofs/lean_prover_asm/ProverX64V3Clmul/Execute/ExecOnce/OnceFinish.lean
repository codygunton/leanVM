module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceWay
public import ProverX64V3Clmul.Execute.SegRun.Top.SegFinish
import ProverAsm.Heavy

/-!
# `execute_once` with segments, from its call through `finish`'s entry to its return (x86-64)

**`once_finish`**: `once_way` on the way `SegFinish`: the run from the call comes to the call `c` of `segments::run` at the program's seed (`RunCall`), *from it* to the launch of its first dispatch,
*from it* to the workers' join, *from it* to `finish`'s entry, and *from it* to `execute_once`'s return with its postcondition. Or the epilogue is in the place of launch and join: then the way names
no launch, which does not say that there was none.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs SetupStops)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Execute.SegRun.Top (SegFinish segRun_finish)

public section

variable [Host] {rt : Runtime}

/-- **`execute_once` with segments, in the published run's call of `cpu::prove`, on its way.** From the call at `m`: a stop, or the call `c` of `segments::run` at the program's seed, and from it
through its first launch, the join after it and `finish` to `execute_once`'s return with its postcondition. The premises are those of `once_closed_in`, with the two stop sets `Stp` and `Cs`. -/
theorem once_finish [CallShape] {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) (hps : Placed SegmentsRun.code ks)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupStops Stp (rt.withBudget Sl) tb off)
    (j1 : ∀ st, JoinStop st → Stp st) {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl true m) :
    Eventually (step1 Host.exe) (fun q ↦ Stp q ∨ ∃ c, RunCall (rt.withBudget Sl) tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      SegFinish Stp off c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
          program true m st'.data) q) ⟨m, Kraken.label! executeOnceLabel⟩ :=
  once_way (Way := SegFinish Stp off) (fun h ↦ h.bind) hpl hkm hcode hc2 hx hps hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hcs hca hst (fun _ ↦ hset)
    (fun e a1 a2 a3 a4 _ L F hE hT hk herr _ ↦ segRun_finish j1 (by rw [a2, a4]; exact hset) L F (a1 ▸ hps) (by rw [a2, a4]; exact hRC.withBudget.1) (show Sl ≤ e.S by rw [a3]; have e1 : WalkMem.walkFrame = 2688 := rfl; have e2 : SegRun.workerFrame = 2096 := rfl; omega) hE hT hk herr) h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_finish
