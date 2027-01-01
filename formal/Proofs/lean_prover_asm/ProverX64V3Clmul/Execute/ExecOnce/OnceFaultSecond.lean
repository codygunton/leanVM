module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceWay
public import ProverX64V3Clmul.Execute.ExecOnce.SecondNamed
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFault
import all ProverX64V3Clmul.Execute.ExecOnce.OnceFault
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.ExecOnce.EarlyPost
import ProverX64V3Clmul.Execute.ExecOnce.TightShare
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.WalkMem.LanesSpec
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# The call of `execute_once` without segments, for a run that fails, with its walk in view (x86-64)

**`second_fault_few`**: from the call to its call of `walk::<Mem>` at the program's seed, and from there to the return with the error. The stops are a failed allocation and those of a setup. A walk that fails makes the text of its error; its length
overflows a capacity only for a name of `2 ^ 59` bytes, and the names that this call reads are shorter (`walkMem_placed_few`, `TightAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState Plan ExecError planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (run0 startMem eventsFit)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes LanesOnErr WalkMemPre)
open LeanVM.Semantics (LeanIsaProgram)
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverX64V3Clmul.DispKit (Runs SetupsFrom)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime}

/-- **`execute_once` without segments, for a run that fails, on its way**: from the call at `m`, a stop, or the call `w` of `walk::<Mem>` at the program's seed with no stop, and from it the return with the error, or a stop. Each stop is a failed allocation or one in a setup: a walk that fails has no
capacity overflow, as the names that this call reads are short (`walkMem_placed_few`). For `tp = true` the call comes with `TOPOLOGY` set; at the return with the error it is set for each `tp`. -/
theorem second_fault_few [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced)
    (hb : TablesBuilt m0.dmem) (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : FaultRun x program m1 e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupsFrom tp m0.dmem Stp Stp (rt.withBudget Sl) tb off)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h' : ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 ProverAsm.Model.End.Repr.callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl false m) :
    Eventually (step1 Host.exe) (fun w ↦ Stp w ∨ (w.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf w.data = Host.addrOf (k + 1250) ∧
      SecondCallAt (rt.withBudget Sl) S x program σ H m w ∧
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        OnceFactPost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) TopologySet (faultRun e) (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H program false m st'.data) ∨ Stp st') w))
      ⟨m, Kraken.label! executeOnceLabel⟩ := by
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
  have seed := seed_run_at hpl h hsp hv hl.once hl.loop hl.seg hP hlive hvec hwl hws hf.frame hnm ⟨fun st h ↦ hcs st (hca st h), fun hu hc ↦ hset.topo (Bool.eq_false_iff.2 fun e ↦ (ExecVocab.topoIf_set h'.shared.1 e).elim fun _ ht ↦ not_topoCold ht hc) hu, hset.pool⟩ hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, ⟨hdk.withBudget.topology, hdk.withBudget.pool⟩, roomD, by omega, hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2, lone, once_claim hcode (by omega) hca⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hdk.bcmp hroom) hl.errno (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once ProverAsm.Model.End.Repr.callRepr_laws ProverAsm.Model.End.Repr.callRepr_name).1 h2 hs.image hl.fixed loaded.key) (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))
  rw [← hk] at seed
  obtain ⟨_, hkr⟩ := hc2.merge.rowSetDrop
  refine seed.mono fun st hst ↦ ?_
  rcases hst with hst | ⟨w, T, r, t, Hq, hout, hT, b1, hbk, h2', hlv, hlb, hc⟩
  · exact .inl hst
  -- the call of the walk
  have hcall : st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250) ∧ SecondCallAt (rt.withBudget Sl) S x program σ H m st := by
    obtain ⟨_, _, _, -, -, -, ⟨hpc, hret⟩, -⟩ := id hc
    exact ⟨hpc, hret, second_words h hb ⟨wbh, hwh, hws'⟩ hwo b1 hbk hc⟩
  refine .inr ⟨hcall.1, hcall.2.1, hcall.2.2, ?_⟩
  -- the walk with an error, and the steps' `Vec` whole after it
  refine (back_walk_fault_fact (tb := tb) (cell := tb + addrOf workerIdDtpoffLabel) (off := off) (σs := σ0) (ms := m0) (w0 := m0.dmem) (tp := tp) (L := True) (Block := Block) hpl h' hsp hv hl.once hP hl.labs hf hout htop hT h2' hlv hlb b1 hc (lone.free.up (by omega)) lone.free (by omega) hkr hkm
    fun R σ prog es bl tb m hm ↦ (walkIn_few (fun K ↦ WalkMem.walkMem_placed_few (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact hc2.walk b hb) (by omega)) (fun st h ↦ hcs st (hca st h)) seed_sizes σ prog es bl tb m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ h.2.2.2⟩).mono
        fun _ h ↦ h.imp_right (·.resolve_right fun h ↦ h.1 trivial)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.second_fault_few
