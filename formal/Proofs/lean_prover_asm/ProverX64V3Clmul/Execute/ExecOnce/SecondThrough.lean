module

public import ProverX64V3Clmul.Execute.ExecOnce.SecondNamed
public import ProverX64V3Clmul.Execute.ExecOnce.SerialWalk
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once` without segments, from its call through the serial walk to its return (x86-64)

`once_known` says that a call of `execute_once` returns or stops. **`second_through`** names the states between, for a call without segments: the call of `walk::<Mem>` from the seed with no stop, its
return, and from each such return with the walk's postcondition the return of `execute_once` with its own. The state of the runtime `σ` and the shared memory `H` at the call are free, so this is also
for the second call, which is made where the first one left them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_name)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Blocks Execution)
open ProverAsm.Model.Segments (toExecution RunSteps run0 startMem)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes WalkMemPre WalkMemPost)
open LeanVM.Semantics (LeanIsaProgram)

open ProverAsm.Model.Execute (planNew)
open ProverX64V3Clmul.DispKit (Runs SetupStops SetupsFrom)
open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverAsm.Contract.Layout (TablesBuilt)

public section

section
variable [Host] {rt : Runtime}

/-- **`second_through` for each `tp`**, where the call `w` of `walk::<Mem>` has all of `SecondCallAt` if `TABLES` is built at the call of `cpu::prove`. For `tp = true` the call comes with `TOPOLOGY` set (`h'`), so no stop of its setup is asked, and leaves it set. -/
theorem second_named [CallShape] {tp : Bool} {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupsFrom tp m0.dmem Stp Stp (rt.withBudget Sl) tb off)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h' : ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl false m) :
    Eventually (step1 Host.exe) (fun w ↦ Stp w ∨ (Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ w ∧ w.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf w.data = Host.addrOf (k + 1250) ∧ (TablesBuilt m0.dmem → SecondCallAt (rt.withBudget Sl) S x program σ H m w) ∧
      ∃ (K : WalkMem.MemWalkKit) (r : RtState) (bl' : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
        WalkCall K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' t w ∧
        ∀ e, e.pc = retOf w.data → rspOf e.data = rspOf w.data + 8#64 → WalkMemPost K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' w.data e.data →
          Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
            ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
              program false m st'.data) e)) ⟨m, Kraken.label! executeOnceLabel⟩ := by
  have h := h'.base
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  have hl := loaded.image
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk.bcmp
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl ≤ Sl ∧ Sl + 8 ≤ S + segRunFrame := by omega
  have roomD : Sc + SegRun.workerFrame + drainFrame ≤ S + segRunFrame := by omega
  have hP := ProverAsm.Model.End.Repr.callRepr_laws
  obtain ⟨hI, hX⟩ := call_image hs hl h
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hl.site _ _ _ _ _ _ _ _ _ _ (h.preVocab hX) hI
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦ .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  -- the witness's columns are in the blocks that hold it
  obtain ⟨wbl, hwo, ⟨wbh, hwh, hws'⟩, hwl, hwf⟩ := witness_blocks h
  have hws := fun V w ↦ hwf V (rt.withBudget Sl) (S + segRunFrame) w
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  have seed := seed_run_at hpl h hsp hv hl.once hl.loop hl.seg hP hlive hvec hwl hws hser.frame hnm ⟨fun st h ↦ hcs st (hca st h), fun hu hc ↦ hset.topo (Bool.eq_false_iff.2 fun e ↦ (ExecVocab.topoIf_set h'.shared.1 e).elim fun _ ht ↦ not_topoCold ht hc) hu, hset.pool⟩ hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, ⟨hdk.bcmp.withBudget.topology, hdk.bcmp.withBudget.pool⟩, roomD, by omega, hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2, lone, once_claim hcode (by omega) hca⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hdk.bcmp hroom) hl.errno (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once ProverAsm.Model.End.Repr.callRepr_laws callRepr_name).1 h2 hs.image hl.fixed loaded.key) (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))
  rw [← hk] at seed
  refine (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) seed).mono fun st ⟨hst, hrun⟩ ↦ ?_
  rcases hst with hst | ⟨w, T, r, t, Hq, hout, hT, b1, hbk, h2', hlv, hlb, hc⟩
  · exact .inl hst
  have hsec : TablesBuilt m0.dmem → SecondCallAt (rt.withBudget Sl) S x program σ H m st := fun hb ↦ second_words h hb ⟨wbh, hwh, hws'⟩ hwo b1 hbk hc
  obtain ⟨hpc, hret, R, bl', hpre, hback⟩ := back_walk_cut_from (tb := tb) (cell := tb + addrOf workerIdDtpoffLabel) (off := off) (σs := σ0) (ms := m0) (w0 := m0.dmem) (tp := tp) (Block := Block) hpl h' hsp hv hl.once hP hl.labs hser hout htop hT h2' hlv hlb b1 hc (lone.free.up (by omega))
  have W : WalkMem.WalkMemSpecIn (fixedKit R rowsHeld) (rt.withBudget Sl) (S + 2448) := WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact hc2.walk b hb) (by omega)
  have hw := serial_walk W hser (.refl _) .never hpre
  rw [← hpc] at hw
  exact .inr ⟨hrun, hpc, hret, hsec, _, r, bl', t, rfl, hw, fun e a1 a2 a3 ↦ hback e a1 a2 a3⟩

/-- **`second_through` for each `tp`**: for `tp = true` the call comes with `TOPOLOGY` set (`h'`), so no stop of its setup is asked, and leaves it set. -/
theorem second_through_from [CallShape] {tp : Bool} {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupsFrom tp m0.dmem Stp Stp (rt.withBudget Sl) tb off)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h' : ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl false m) :
    Eventually (step1 Host.exe) (fun w ↦ Stp w ∨ (Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ w ∧ w.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf w.data = Host.addrOf (k + 1250) ∧
      ∃ (K : WalkMem.MemWalkKit) (r : RtState) (bl' : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
        WalkCall K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' t w ∧
        ∀ e, e.pc = retOf w.data → rspOf e.data = rspOf w.data + 8#64 → WalkMemPost K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' w.data e.data →
          Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
            ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
              program false m st'.data) e)) ⟨m, Kraken.label! executeOnceLabel⟩ :=
  (second_named (tp := tp) (Block := Block) hpl hcode hc2 hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hcs hca hst hset h').mono fun _ hq ↦ hq.imp_right fun ⟨a1, a2, a3, _, h⟩ ↦ ⟨a1, a2, a3, h⟩


/-- **`execute_once` without segments, in the published run's call of `cpu::prove`, on its way.** From the call at `m`: a stop, or the call `w` of `walk::<Mem>` at the program's seed with no stop
(`WalkCall`), and from each return of it with its postcondition the return of `execute_once` with its own. The premises are those of `once_closed_seg_on`. -/
theorem second_through [CallShape] {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl false m) :
    Eventually (step1 Host.exe) (fun w ↦ Stp w ∨ (Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ w ∧ w.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf w.data = Host.addrOf (k + 1250) ∧
      ∃ (K : WalkMem.MemWalkKit) (r : RtState) (bl' : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
        WalkCall K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' t w ∧
        ∀ e, e.pc = retOf w.data → rspOf e.data = rspOf w.data + 8#64 → WalkMemPost K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' w.data e.data →
          Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
            ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
              program false m st'.data) e)) ⟨m, Kraken.label! executeOnceLabel⟩ :=
  second_through_from (tp := false) hpl hcode hc2 hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hcs hca hst (.of_stops hset) h

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.second_through
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.second_through_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.second_named
