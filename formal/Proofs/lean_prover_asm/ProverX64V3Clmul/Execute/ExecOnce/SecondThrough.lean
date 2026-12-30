module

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

- `back_walk_through`: `back_walk` with the walk's call and return in view.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Blocks Execution)
open ProverAsm.Model.Segments (toExecution RunSteps run0 startMem)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes WalkMemPre WalkMemPost)
open LeanVM.Semantics (LeanIsaProgram)

open ProverAsm.Model.Execute (planNew)
open ProverX64V3Clmul.DispKit (Runs SetupStops)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem} {Z : BitVec 64 → Prop} {σ0 σ r : RtState} {m0 m : MachineData}
  {rt : Runtime} {S k T : Nat} {H Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Stp : MachineState → Prop}
  {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region}

/-- **`back_walk`, cut at the walk's return**: the call of `walk::<Mem>`, and from each return of it with its postcondition the return of `execute_once`. -/
private theorem back_walk_through {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws shimRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data) false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) :
    st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250) ∧ ∃ (R : BitVec 64 → Prop) (bl' : List Region),
      WalkMemPre (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' t st.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st.data → rspOf st2.data = rspOf st.data + 8#64 →
        WalkMemPost (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' st.data st2.data →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
          ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) rt (S + segRunFrame + frameSize) σ H program false
            m st'.data) st2 := by
  obtain ⟨d0, pb, bl1, hd0, -, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, -, hpre⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP shimRepr_name).1
  rw [hb0 hk 0 hvk] at hb hpre
  -- the shared memory at the call; `TOPOLOGY` is `w`'s
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩ := b1
  have hTn : TopologyAt T st.data.dmem := topo_at_call (h0 := h.histPre) hT ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (h4.held q).2 (.inl hq)
  have hoff : ∀ q, HeldMem r H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data (F ++ onceBuf m) q := fun q hq ↦
    ⟨fun hx ↦ he.ok.not_scratchRet_of_heapish (hrt.own q (.inr (.inl (.inl (hheld q hq))))) (he.ok.scratch_sub hd.rsp hx),
      fun hx ↦ (wOwn_call he hlv hrt hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))⟩
  refine ⟨hpc, hret, _, _, hpre, fun st2 hpc2 hsp2 hpost ↦ ?_⟩
  rw [hret] at hpc2
  have hSer : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m1 := hser.start
  have hstart : seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 =
      (m1, run0 (onePlan program), #[]) := seedState_start hSer
  obtain ⟨r', H1', bl', eb, hstep, hres⟩ := walk_shared hpre h1 hTn hoff hpost
  rw [show (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }).mf = program.decoded.mainFrame from rfl,
    hstart] at hres
  dsimp only at hres
  have hwn := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m1 (run0 (onePlan program))
  rcases hw : (ProverAsm.Model.Execute.walk (onePlan program) .never #[] m1 (run0 (onePlan program)) : Except ProverAsm.Model.Execute.ExecError _) with e' | ⟨b, y1, y2, y3⟩
  · rw [hw] at hwn
    exact absurd hwn (walk_no_error hser)
  rw [hw] at hres
  obtain ⟨rfl, hz, ht0, hn⟩ := hres
  rw [List.append_nil] at hstep
  rw [List.nil_append] at hz
  have hrun : RunSteps GPow (onePlan program) x.prog T false (x.input.word0, x.input.word1) (y1, y2, y3)
      (ProverAsm.Model.Execute.walkEmits (onePlan program) x.prog .never #[] m1 (run0 (onePlan program))) := ⟨m1, hSer, ⟨b, hw⟩, rfl⟩
  obtain ⟨q1, q2, q3, -⟩ := runExec_same (Block := Block) hv hsp hser hrun
  obtain ⟨Hq', hback⟩ := onceBack_hist (whole_stable _) h hm2 rfl he hlv hd hrt hb h1 hla h3 h4 rfl hstep
  rw [hd.rdx, hd.rcx, hd.r8] at hz
  rw [hd.rcx] at hn
  rw [hd.rdi] at ht0
  refine (run_post_ok (Block := Block) (Rel := pagedRun (serialExec program y es) ⟨y.2.2.toList⟩) (whole_stable _) h hm2 hs2 rfl hpl he hlb (xOff_pre h) (xRegs_pre h hC) hfree
    site_walk rfl (.inr rfl) (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest ⟨H1, h1, hla, h3, h4⟩ hla hback hpc2 hsp2 ⟨T, hstep.topo⟩ (heldRows_fixed _) hz ht0
    fun pcs hp ↦ .inr ⟨y1.pages, ⟨q3, run_pages hv hsp hser hrun⟩, ?_, q2⟩).mono fun _ ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, post_paged a3⟩
  have hn' : (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.prog.size = program.decoded.prog.length := (prog_size hv hsp).1
  obtain rfl : pcs = _ := hp.2.symm.trans hn.2
  rw [hn', q1]
  rfl

end

section
variable [Host] {rt : Runtime}

/-- **`execute_once` without segments, in the published run's call of `cpu::prove`, on its way.** From the call at `m`: a stop, or the call `w` of `walk::<Mem>` at the program's seed with no stop
(`WalkCall`), and from each return of it with its postcondition the return of `execute_once` with its own. The premises are those of `once_closed_seg`. -/
theorem second_through {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupStops Stp (rt.withBudget Sl) tb off)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl false m) :
    Eventually (step1 Host.exe) (fun w ↦ Stp w ∨ (Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ w ∧ w.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf w.data = Host.addrOf (k + 1250) ∧
      ∃ (K : WalkMem.MemWalkKit) (r : RtState) (bl' : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
        WalkCall K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' t w ∧
        ∀ e, e.pc = retOf w.data → rspOf e.data = rspOf w.data + 8#64 → WalkMemPost K (rt.withBudget Sl) (S + 2448) r (onePlan program) x.prog (firstState x program) [] .never bl' w.data e.data →
          Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
            ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
              program false m st'.data) e)) ⟨m, Kraken.label! executeOnceLabel⟩ := by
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
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl + 8 ≤ S + segRunFrame := by omega
  have roomD : Sc + SegRun.workerFrame + drainFrame ≤ S + segRunFrame := by omega
  have hP := ProverAsm.Model.End.Repr.shimRepr_laws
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
  obtain ⟨-, wbl, hw, hwb⟩ := (h.hist (whole_stable _)).inputs
  have hwl : ∀ b ∈ wbl, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m := fun b hb ↦ by
    obtain ⟨q1, q2, q3⟩ := hwb b hb
    have h0 := (h.rt.2.2.1.2.2 b q1).2.2.2.2.1
    exact ⟨mem_view.mpr ⟨q1, q2⟩, fun hx ↦ (q3 0 h0).2 ⟨b, List.mem_append_right _ hx, inRange_offset h0⟩⟩
  have hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc wbl w program.decoded.witness
      (witWe (onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })) := fun V w keep ↦
    witSrc_in (c := onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.2.2)
      fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (keep _ fun hx ↦ (hwb b hb).2.1 ⟨_, hx, inRange_offset hi⟩)
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  have seed := seed_run hpl h hsp hv hl.once hl.loop hl.seg hP hlive hvec hwl hws hser.frame hnm (.of_setups hset.alloc hset) hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, roomD, by omega, hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2, lone, once_claim hcode (by omega) hca⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hbc hdk hroom) hl.errno (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once ProverAsm.Model.End.Repr.shimRepr_laws shimRepr_name).1 h2 hs.image hl.fixed loaded.key) (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))
  rw [← hk] at seed
  refine (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) seed).mono fun st ⟨hst, hrun⟩ ↦ ?_
  rcases hst with hst | ⟨w, T, r, t, Hq, hout, hT, b1, -, h2', hlv, hlb, hc⟩
  · exact .inl hst
  obtain ⟨hpc, hret, R, bl', hpre, hback⟩ := back_walk_through (Block := Block) hpl h hsp hv hl.once hP hl.labs hser hout htop hT h2' hlv hlb b1 hc (lone.free.up (by omega))
  have W : WalkMem.WalkMemSpecIn (fixedKit R rowsHeld) (rt.withBudget Sl) (S + 2448) := WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact hc2.walk b hb) hdk (by omega)
  have hw := serial_walk W hser (.refl _) .never hpre
  rw [← hpc] at hw
  exact .inr ⟨hrun, hpc, hret, _, r, bl', t, rfl, hw, hback⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.second_through
