module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultIn
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.RunLanesNarrow
import ProverX64V3Clmul.Execute.WalkMem.LanesSpec
import ProverAsm.Heavy

/-!
# `execute_once` on an input that fails, whose hints look at few cells (x86-64)

- `segRun_closed_lanes_narrow`: `segRun_closed_lanes` for the calls with few shared reads, where each stop is a failed allocation, or in a setup of the pool;
- **`once_tied_fault_narrow`**: `once_tied_fault_closed` with two kinds of stops: a failed allocation (`AllocAbort`), and a stop inside a setup of the pool. Outside the setups, none is listed at `resume_unwind` or as a capacity overflow in the text of an error; **`once_tied_fault_ends`**: the same for setups that end in given sets (`SetupsEnd`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput AtAllocFailure)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr shimRepr_laws)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs Returned SetupStops SetupStopIn setupStops_ends eventually_runsBy SetupStopOf SetupsEnd)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)
open ProverAsm.Model.Segments (eventsFit)

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- **`segRun_closed_lanes` for the calls with few shared reads**, with no stop but a failed allocation and one in a setup. -/
theorem segRun_closed_lanes_narrow [ProverAsm.Model.End.Repr.CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hf : eventsFit x.adv = true) (hst : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) :
    SegRunInLanes Stp (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCallsTight (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0) := by
  have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e4 : drainFrame = 128 := rfl
  have hR := hRC.withBudget
  refine SegRun.Top.segRun_in_and (KE := fun _ _ _ _ ↦ True) (A := SegRun.Top.FewKit) hps pools (by omega) (fun plan T s r t d R bl hD ↦ ?_) (fun R r H plan prog T s bl t m hD hpre ↦ ?_)
    (SegRun.Top.onceRuns_lanes_narrow (x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
      (SegRun.Top.walkRoom_start hv hsp hf) h.merge (ProverX64V3Clmul.Execute.LibSpecs.of_contracts hR) hst hset (show Sl ≤ S by omega) rfl hR.1 (SegRun.Top.onceLibs_of_contracts_at _ hR h hx hdk.withBudget pools hal' loaded.tableAt h1 h2 h3)
      fun K ↦ WalkMem.walkMem_placed_few (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
        rw [List.map_map]
        exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact h.walk b hb) (by omega))
  · obtain ⟨⟨rfl, rfl, hn, σ, H, bl', seg, m, h, hC⟩, -⟩ := hD
    exact ⟨⟨rfl, rfl⟩, ⟨SegRun.Top.loopBy_seed, .start hv hsp⟩, hn, _, hC, fun q hq ↦ entryWr_heap h hq⟩
  · obtain ⟨-, R', hT⟩ := hD
    -- a kit at fixed reads does not read the program
    have hT : TightFor R R' plan prog s.2.1.streams m := ⟨hT.few, hT.sub, hT.shared, hT.objs⟩
    exact ⟨tightKit R', ⟨tightKit_bare R', hT.few⟩, hT.sub, fun W hW ↦ (hpre W hW).tight hT, fun _ h ↦ h.wide hT.sub⟩

/-- **`once_tied_fault_narrow` where the two setups end in the sets `Et` and `Ep` only** (`SetupsEnd`): an end inside a setup is itself in its set. -/
theorem once_tied_fault_ends [ProverAsm.Model.End.Repr.CallShape] {Et Ep : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hfit : eventsFit x.adv = true) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (ProverX64V3Clmul.Runtime.AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  let G (st : MachineState) : Prop := ProverX64V3Clmul.Runtime.AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st
  have hset := fun hu ↦ setupStops_ends (s0 := s0) (G := G) (hN hu) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
  have call := once_closed_seg_fault_tight (L := True) (Block := Block) hpl hkm hcode h hs loaded hsp hv hf hRC hdk henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok hset
    fun R r H plan prog T s bl t m hm ↦ (segRun_closed_lanes_narrow hps h hx loaded hsp hv hRC hdk h1 h2 h3 hfit (fun _ h ↦ .inl (.inl h)) hset R r H plan prog T s bl t m hm).mono
      fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ h.2.2.2⟩
  exact fun σ H p bl seg m hm ↦ (call σ H p bl seg m hm).mono fun _ h ↦ h.imp_right (·.resolve_right fun h ↦ h.1 trivial)

/-- **`once_tied_fault_closed` with no stop listed at `resume_unwind` outside the setups**, for hints that look at few cells (`hfit`). The premises are else the same. -/
theorem once_tied_fault_narrow [ProverAsm.Model.End.Repr.CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hfit : eventsFit x.adv = true) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (ProverX64V3Clmul.Runtime.AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_tied_fault_ends hpl hps hkm hcode h hx hs loaded hsp hv hf hRC hdk henv h1 h2 h3 hfit s0 fun _ ↦ .wide

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.segRun_closed_lanes_narrow
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied_fault_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied_fault_narrow
