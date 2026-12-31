module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.PoolCalls
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# The pool from the return of `segments::run` to that of `execute_once` (x86-64)

**`back_seg_way_pool`**: `back_seg_way_from` for the shared memory with `PoolOf W` (`ExecVocab.pooled`). `execute_once` compares its return with its call. At a call with no pool this said that a pool is there after it, and not which one. `PoolOf W` holds at such a call for each `W`, so the same walk carries it.

- `pooled_stable`, `Since.pooled`, `SegRunStep.pooled`: what the walk takes of the shared memory.

The call of `segments::run` is that of `PoolCalls`, whose names have the fact, also for a pool that `Plan::new`'s dispatch set up.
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
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes)
open LeanVM.Semantics (LeanIsaProgram)

public section

section
variable [Kraken.Labels] {V : ExecVocab} {hV : HasPool V} {W : BitVec 64 → Prop}

theorem pooled_stable (h : VStable V) : VStable (V.pooled hV W) := ⟨fun h0 h1 h2 h3 h4 h5 h6 h7 ↦ h.sets h0.1 h1 h2 h3 h4 h5 h6 h7⟩

/-- The history does not speak of the fact. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.Since.pooled {σ0 r : RtState} {H0 H Hq : BitVec 64 → Prop} {m0 : MachineData} {F0 : HeapBlock → Prop} {d : DataMem} (h : Since V σ0 H0 m0 F0 r d H Hq) :
    Since (V.pooled hV W) σ0 H0 m0 F0 r d H Hq := ⟨h.held, h.same, h.grow, h.live, h.keeps, h.writes, h.frees⟩

theorem SegRunStep.pooled {rt : Runtime} {S T : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop} {bl nb : List Region} {m m' : MachineData} (h : SegRunStep V rt S σ σ' H H' T bl nb m m') (hp : PoolOf W m'.dmem) :
    SegRunStep (V.pooled hV W) rt S σ σ' H H' T bl nb m m' := ⟨h.step.pooled hp, h.threads, h.topo, h.out, h.apart, h.stack⟩

end

/-- `execute_once`'s shared memory names its pool. -/
theorem onceVocab_pool [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem} {tp : Bool} : HasPool ((onceVocab tb cell off σs ms w0).whole.topoIf tp) := HasPool.topoIf (HasPool.whole (HasPool.tabled readyVocab_pool))

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem} {Z : BitVec 64 → Prop} {σ0 σ r : RtState} {m0 m : MachineData}
  {rt : Runtime} {S k T : Nat} {H Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Stp : MachineState → Prop}
  {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region} {tp : Bool}

/-- **`back_seg_way_from` with the pool named**: the pool at the return of `execute_once`, if there is one, is in `W`, if so is the one at its call (`hm0`) and at the return of `segments::run` (in `hseg`). At the call of `segments::run` it is (`b1`, from `seed_run_pool`). For a call with no pool `hm0` is empty. With `TOPOLOGY` set at the entry (`tp = true`) it is set at the return. `hT`: it is set after the dispatch. The contract of the call (`hseg`) also gets the runtime and the shared
reads there: those of `execute_once`'s call, with the plan's buffers `pb`, which are live and none of the objects' blocks. -/
theorem back_seg_way_pool {W : BitVec 64 → Prop} {ι : Type} {Way : ι → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : ι} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws shimRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (poolVocab W tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (poolVocab W tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame) (_hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hm0 : PoolOf W m.dmem)
    {X : ι → MachineData → Prop} (hseg : ∀ (R H1 : BitVec 64 → Prop) (bl : List Region) (t : Option Hints.GPowHdr),
      (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte Z σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t st.data) → NoWrap (reg st.data .rsi) 48 →
      CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl →
      TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data → (onceVocab tb cell off σs ms w0).whole.Sh.At r st.data.dmem H1 →
      (∀ q, HeldMem r H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data bl q) →
      (∃ pb, R = eoReadsOf (onceCall (poolVocab W tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) wb pb ∧ ∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) → ∃ c, X c st.data ∧ Way c (fun r2 ↦ r2.pc = retOf st.data ∧ rspOf r2.data = rspOf st.data + 8#64 ∧
          SegRunPostShared (fixedKit R rowsHeld) (onceVocab tb cell off σs ms w0).whole rt S r H1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
            (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl st.data r2.data ∧ PoolOf W r2.data.dmem) ⟨st.data, Kraken.label! segRunLabel⟩) :
    ∃ c, X c st.data ∧ Way c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data ∧ PoolOf W st'.data.dmem) st := by
  obtain ⟨d0, pb, bl1, hd0, hpb, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, hpre, hsh⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h.base hout htop (ExecuteOncePre.unpooled (hV := topoVocab_pool onceVocab_whole_pool) h2).1
  have he := (entry_of_shared h2 hsp hv hO hP shimRepr_name).1
  have hbuf := hb0 hk 0 hvk
  rw [hbuf] at hb hpre hsh hpb
  -- the shared memory at the call
  obtain ⟨⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩, hst0⟩ := b1
  have hTn : tp = true → ∃ T, TopologyAt T st.data.dmem := fun e ↦ ⟨T, topo_at_call (h0 := h.base.histPre) (hT e) ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩⟩
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (h4.held q).2 (.inl hq)
  have est : st = ⟨st.data, Kraken.label! segRunLabel⟩ := by rw [← hpc]
  have hnwp : NoWrap (reg st.data .rsi) 48 := by
    rw [hd.rsi]
    exact (he.ok.frame_clean.sub (show 600 + 48 ≤ frameSize + 8 by decide) (by decide)).1
  obtain ⟨c, hX, hthr⟩ := hseg _ H1 _ t hpre hnwp hsh.1 hsh.2 h1 (fun q hq ↦ ⟨fun hx ↦ by
    have hown : (view r Hq fun _ ↦ False).own q := .inr (.inl (.inl (hheld q hq)))
    exact he.ok.not_scratchRet_of_heapish (hrt.own q hown) (he.ok.scratch_sub hd.rsp hx),
    fun hx ↦ (wOwn_call he hlv hrt hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))⟩) ⟨pb, rfl, hpb⟩
  rw [← est] at hthr
  refine ⟨c, hX, hbind hthr fun st2 hst ↦ ?_⟩
  obtain ⟨hpc2, hsp2, ⟨r', H1', bl', eb, hstep, res, hloops, hres⟩, hpool2⟩ := hst
  rw [hret] at hpc2
  have hSer : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m1 := hser.start
  have hstart : seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 =
      (m1, run0 (onePlan program), #[]) := seedState_start hSer
  rcases res with e' | ⟨_ | y'⟩
  · -- an error is not possible
    have hloops' := hloops
    rw [hstart] at hloops'
    exact absurd hloops' (run_no_error hv hsp hser)
  · -- `Ok(false)`
    obtain ⟨rfl, ⟨z, es', hz⟩, ht0, ht1⟩ := hres
    rw [List.append_nil] at hstep
    exact (seg_post_none (Block := Block) (Rel := pagedRunOf PagesOf (serialExec program y es) ⟨y.2.2.toList⟩) (pooled_stable (hV := onceVocab_pool) (W := W) (topoIf_stable (whole_stable _))) (h.pooled (hV := onceVocab_pool) hm0) hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest ⟨ExecVocab.topoIf_entry h1 hTn, hst0⟩ hla h3 h4.topoIf.pooled rfl (hstep.topoIf.pooled hpool2) hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ (.inl ⟨rfl, rfl⟩)).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, post_pagedOf a3.unpooled.1, a3.unpooled.2⟩
  · -- `Ok(true)`
    obtain ⟨rfl, ⟨rows, hrows, hz⟩, ht0, ht1, hn⟩ := hres
    rw [List.append_nil] at hstep
    rw [List.nil_append] at hz
    have hrows' := hrows
    rw [hstart] at hrows'
    have hrun : RunSteps GPow (onePlan program) x.prog T true (x.input.word0, x.input.word1) y' (rows.map (·.emit)) := ⟨m1, hSer, rows, hrows', rfl⟩
    obtain ⟨q1, q2, q3, -⟩ := runExec_same (Block := Block) hv hsp hser hrun
    refine (seg_post_ok (Block := Block) (Rel := pagedRunOf PagesOf (serialExec program y es) ⟨y.2.2.toList⟩) (pooled_stable (hV := onceVocab_pool) (W := W) (topoIf_stable (whole_stable _))) (h.pooled (hV := onceVocab_pool) hm0) hm2 hs2 rfl hpl he hlv hlb hC hfree
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest ⟨ExecVocab.topoIf_entry h1 hTn, hst0⟩ hla h3 h4.topoIf.pooled rfl (hstep.topoIf.pooled hpool2) hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ hn (.inr ⟨y'.1.pages, ⟨q3, run_pages hv hsp hser hrun⟩, ?_, q2⟩)).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, post_pagedOf a3.unpooled.1, a3.unpooled.2⟩
    have hn' : (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.prog.size = program.decoded.prog.length := (prog_size hv hsp).1
    rw [hn', q1]
    rfl

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.back_seg_way_pool
