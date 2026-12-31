module

public import ProverAsm.Model.Segments.SegRoom
public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run stops only at a failed allocation, or inside a setup of the pool (x86-64)

`segRun_closed_narrow`, `once_tied_narrow`: `segRun_closed` and `once_tied` without the stops inside `segments::run`, for hints that look at few cells (`eventsFit`). No premise of the
statement gives that bound.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (eventsFit)
open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn setupStops_abort)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- **`segRun_closed_narrow` from the ends of `POOL`'s setup only** (`PoolEnds`). -/
theorem segRun_closed_narrow_pool_on [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 :=
  segRun_closed_tight_pool_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 (.narrow hst) (.narrow h.merge (.of_contracts hRC.withBudget) (SegRun.Top.runFits_start hv hsp hser hf) hst) hset

/-- **`segRun_closed_narrow_pool_on` for the C entry's program** (`shimRepr`). -/
theorem segRun_closed_narrow_pool [ProverAsm.Model.End.Repr.CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 :=
  segRun_closed_narrow_pool_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 hser hf hst hset

/-- **`segRun_closed_on` with the failed allocations as the only stops of the segments**, for the calls with few shared reads. -/
theorem segRun_closed_narrow_on [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 :=
  segRun_closed_narrow_pool_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 hser hf hst (fun hu ↦ (hset hu).poolEnds)

/-- **`segRun_closed_narrow_on` for the C entry's program** (`shimRepr`). -/
theorem segRun_closed_narrow {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 :=
  segRun_closed_narrow_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 hser hf hst hset

/-- **`once_tied` with no stop inside `segments::run`.** -/
theorem once_tied_narrow_on [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hf : eventsFit x.adv = true) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  let G (st : MachineState) : Prop := AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st
  have hset := setupStops_abort (rt := rt.withBudget Sl) (tb := tb) (off := off) (s0 := s0) (G := G) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
  exact (once_closed_seg_tight hpl hkm hcode h hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hset.alloc (fun _ h ↦ h) allocAbort_ok (fun _ ↦ hset)
    (segRun_closed_narrow_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 hser hf (fun _ h ↦ .inl (.inl h)) fun _ ↦ hset)).paged

/-- **`once_tied_narrow_on` for the C entry's program** (`shimRepr`). -/
theorem once_tied_narrow {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hf : eventsFit x.adv = true) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_tied_narrow_on hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hf s0

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.segRun_closed_narrow
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied_narrow
