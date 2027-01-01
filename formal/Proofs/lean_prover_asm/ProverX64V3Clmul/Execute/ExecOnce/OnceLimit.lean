module

public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverX64V3Clmul.Execute.ExecOnce.OnceNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run: an internal stop of the segments has a cause in the input (x86-64)

**`once_limit_exact`**, `once_limit`: `once_ends_exact`, `once_ends` where a stop inside `segments::run` that is no failed allocation occurs only if `eventsFit x.adv` is false: some instruction's hints
look at more than `2 ^ 30 - 8` cells. The premises are the same; none on the input is added.
**`once_mode`**: `once_ends` in each `SegMode`.

It does not say that such an input leads to such a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (eventsFit)
open ProverX64V3Clmul.DispKit (Runs StopsIn Returned SetupStopIn SetupStopOf SetupsEnd setupStops_ends setupStops_abort eventually_tied eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- **`once_limit_exact` for an entry that may have `TOPOLOGY` set.** For `tp = true` it is the contract for the calls with `TOPOLOGY` set: a premise on the state at the entry, which no caller is shown to meet. Then `hN` asks
nothing of the ends of `TOPOLOGY`'s setup, so `Et` can be empty. `once_limit_exact` follows from the case `tp = false`. -/
theorem once_limit_exact_from [CallShape] {tp : Bool} {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : ProverX64V3Clmul.DispKit.SetupsFrom tp m0.dmem Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨
      eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  cases hf : eventsFit x.adv with
  | false =>
    exact fun σ H program' bl seg m hm ↦ (once_ends_exact_from hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 hN σ H program' bl seg m hm).mono
      fun _ h ↦ h.imp_right (·.imp_left (·.imp_right (·.imp_right fun h ↦ ⟨rfl, h⟩)))
  | true =>
    let G (st : MachineState) : Prop := AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st
    have hset := hN.tied (s0 := s0) (G := G) fun _ _ h ↦ .inr h
    exact fun σ H program' bl seg m hm ↦ (once_closed_seg_tight_from hpl hkm hcode h hs loaded hsp hv hser hRC hdk henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok hset
      (segRun_closed_narrow_pool_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 hser hf (fun _ h ↦ .inl (.inl h)) hset.pool) σ H program' bl seg m hm).mono
        fun _ h ↦ h.imp_right (·.imp_left (·.imp_right .inl))

/-- **`once_closed_libDf` with the stops named**: `Stp` has the ends of the two setups (`SetupStops`) and `LimitStop x.adv`: a failed allocation, or, only where `eventsFit x.adv` is false, any stop of a dispatch. -/
theorem once_closed_limit {Stp : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hst : ∀ st, SegRun.Top.LimitStop x.adv st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.SetupStops Stp (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  (once_closed_seg_tight hpl hkm hcode h hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hst (fun _ h ↦ .inl h) SegRun.Top.limitStop_ok hset
    (segRun_closed_tight_pool_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 (.limit hst) (.limit h.merge (.of_contracts hRC.withBudget) hv hsp hser hst) fun hu ↦ (hset hu).poolEnds)).paged

/-- **`once_closed_limit` with the ends of the call itself**: a call returns, or it is at a stop of `LimitStop`, or, only if there is no pool yet, at an end inside a setup that the run from this call's entry calls (`SetupStopIn`). -/
theorem once_closed_ends {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {σ : RtState} {H : BitVec 64 → Prop} {program' : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {seg : Bool} {m : MachineData}
    (hm : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x program' bl seg m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H program' seg m st.data) ∨
      SegRun.Top.LimitStop x.adv st ∨ (PoolUninit m0.dmem ∧ SetupStopIn (rt.withBudget Sl) tb off ⟨m, Kraken.label! executeOnceLabel⟩ st))
      ⟨m, Kraken.label! executeOnceLabel⟩ :=
  eventually_tied (once_closed_limit hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 (fun _ h ↦ .inl (.inl h))
    (fun hu ↦ setupStops_abort (fun _ h _ ↦ .inl (.inl h)) fun _ h ↦ .inr ⟨hu, h⟩) σ H program' bl seg m hm)

/-- **`once_ends_exact` with the cause of the segments' internal stops**: the third stop has the clause that `eventsFit x.adv` is false. -/
theorem once_limit_exact [CallShape] {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨
      eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_limit_exact_from (tp := false) hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 (.of_setups hN)

/-- **`once_limit` for an entry that may have `TOPOLOGY` set.** For `tp = true` it is the contract for the calls with `TOPOLOGY` set: a premise on the state at the entry, which no caller is shown to meet. Then `hN` asks
nothing of the ends of `TOPOLOGY`'s setup, so `Et` can be empty. `once_limit` follows from the case `tp = false`. -/
theorem once_limit_from [CallShape] {tp : Bool} {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : ProverX64V3Clmul.DispKit.SetupsFrom tp m0.dmem Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨
      eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  (once_limit_exact_from hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 hN).paged

/-- **`once_limit_exact` with the lower bound alone** on the pages (`pagedRepr`). -/
theorem once_limit [CallShape] {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨
      eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_limit_from (tp := false) hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 (.of_setups hN)

/-- **`once_ends` in each mode** of what is said of a stop in `segments::run`. -/
theorem once_mode [CallShape] {md : SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) (hmd : md.Ok x.adv)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨
      md.Stops (SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0) st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  cases md with
  | any => exact once_ends (Block := Block) hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 hN
  | limit a =>
    obtain rfl : a = x.adv := hmd
    exact fun σ H program' bl seg m hm ↦ (once_limit (Block := Block) hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 hN σ H program' bl seg m hm).mono fun _ h ↦ h.imp_right (·.imp_left (·.imp_right (·.imp_right .inr)))
  | alloc => exact fun σ H program' bl seg m hm ↦ (once_limit (Block := Block) hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 hN σ H program' bl seg m hm).mono fun _ h ↦ h.imp_right (·.imp_left (·.imp_right (·.imp_right fun h ↦ Bool.noConfusion (h.1.symm.trans hmd))))

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_limit_exact_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_limit_exact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_limit_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_limit
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_mode
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed_ends
