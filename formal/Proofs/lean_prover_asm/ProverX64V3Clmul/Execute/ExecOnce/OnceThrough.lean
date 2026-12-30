module

public import ProverX64V3Clmul.Execute.ExecOnce.SegCutsAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.TightKit
import ProverX64V3Clmul.Execute.ExecOnce.TightShare
public import ProverX64V3Clmul.Execute.SegRun.Top.SegThrough
import ProverAsm.Heavy

/-!
# `execute_once` with segments, from its call through seed, launch and join to its return (x86-64)

`once_tied` says that a call of `execute_once` returns with its postcondition, or stops. It names no state on the way. **`once_through`** says the way, for a call with segments: the run from the
call comes to the call `c` of `segments::run` at the program's seed (`RunCall`), *from it* to the launch of its first dispatch, *from it* to the workers' join, and *from it* to
`execute_once`'s return with its postcondition (`SegThrough`). Or the epilogue is in the place of launch and join: then the way names no launch, which does not say that there was none.

- `seg_call_through`: `segments::run`'s contract at one call of `execute_once`, with its way;
- `back_seg_through`: `back_seg` for a contract with a way.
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

open ProverAsm.Model.Execute (planNew)
open ProverX64V3Clmul.DispKit (Runs SetupStops)
open ProverX64V3Clmul.Execute.SegRun.Top (SegThrough segRun_through pool_of_call PoolSite ColdSite WarmW ColdW)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem} {Z : BitVec 64 → Prop} {σ0 σ r : RtState} {m0 m : MachineData}
  {rt : Runtime} {S k T : Nat} {H Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Stp : MachineState → Prop}
  {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region}


/-- **`back_seg`, for a contract of `segments::run` that says its way** (`hseg`): the call `c` at the seed, and from it `SegThrough` to `execute_once`'s return. -/
private theorem back_seg_through {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws shimRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    {X : SegRun.Top.Ctx → MachineData → Prop} (hseg : ∀ (R H1 : BitVec 64 → Prop) (r1 : RtState) (bl : List Region) (t : Option Hints.GPowHdr),
      (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte Z σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t st.data) → NoWrap (reg st.data .rsi) 48 →
      CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r1 t st.data R bl →
      TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data → (onceVocab tb cell off σs ms w0).whole.Sh.At r1 st.data.dmem H1 →
      (∀ q, HeldMem r1 H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data bl q) → ∃ c, X c st.data ∧ SegThrough Stp off c (fun r2 ↦ r2.pc = retOf st.data ∧ rspOf r2.data = rspOf st.data + 8#64 ∧
          SegRunPostShared (fixedKit R rowsHeld) (onceVocab tb cell off σs ms w0).whole rt S r1 H1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
            (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl st.data r2.data) ⟨st.data, Kraken.label! segRunLabel⟩) :
    ∃ c, X c st.data ∧ SegThrough Stp off c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) st := by
  obtain ⟨d0, pb, bl1, hd0, -, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, hpre, hsh⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP shimRepr_name).1
  have hbuf := hb0 hk 0 hvk
  rw [hbuf] at hb hpre hsh
  -- the shared memory at the call
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, -, -⟩ := b1
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (h4.held q).2 (.inl hq)
  have est : st = ⟨st.data, Kraken.label! segRunLabel⟩ := by rw [← hpc]
  have hnwp : NoWrap (reg st.data .rsi) 48 := by
    rw [hd.rsi]
    exact (he.ok.frame_clean.sub (show 600 + 48 ≤ frameSize + 8 by decide) (by decide)).1
  obtain ⟨c, hX, hthr⟩ := hseg _ H1 r _ t hpre hnwp hsh.1 hsh.2 h1 fun q hq ↦ ⟨fun hx ↦ by
    have hown : (view r Hq fun _ ↦ False).own q := .inr (.inl (.inl (hheld q hq)))
    exact he.ok.not_scratchRet_of_heapish (hrt.own q hown) (he.ok.scratch_sub hd.rsp hx),
    fun hx ↦ (wOwn_call he hlv hrt hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))⟩
  rw [← est] at hthr
  refine ⟨c, hX, hthr.bind fun st2 hst ↦ ?_⟩
  obtain ⟨hpc2, hsp2, r', H1', bl', eb, hstep, res, hloops, hres⟩ := hst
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
    exact (seg_post_none (Block := Block) (Rel := pagedRun (serialExec program y es) ⟨y.2.2.toList⟩) (whole_stable _) h hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hdk hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest h1 hla h3 h4 rfl hstep hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ (.inl ⟨rfl, rfl⟩)).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, post_paged a3⟩
  · -- `Ok(true)`
    obtain ⟨rfl, ⟨rows, hrows, hz⟩, ht0, ht1, hn⟩ := hres
    rw [List.append_nil] at hstep
    rw [List.nil_append] at hz
    have hrows' := hrows
    rw [hstart] at hrows'
    have hrun : RunSteps GPow (onePlan program) x.prog T true (x.input.word0, x.input.word1) y' (rows.map (·.emit)) := ⟨m1, hSer, rows, hrows', rfl⟩
    obtain ⟨q1, q2, q3, -⟩ := runExec_same (Block := Block) hv hsp hser hrun
    refine (seg_post_ok (Block := Block) (Rel := pagedRun (serialExec program y es) ⟨y.2.2.toList⟩) (whole_stable _) h hm2 hs2 rfl hpl he hlv hlb hC hfree
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest h1 hla h3 h4 rfl hstep hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ hn (.inr ⟨y'.1.pages, q3, ?_, q2⟩)).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, post_paged a3⟩
    have hn' : (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.prog.size = program.decoded.prog.length := (prog_size hv hsp).1
    rw [hn', q1]
    rfl


end

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off S Sl Sw Sc ks T : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {σ2 : RtState} {m2 : MachineData} {Z G : BitVec 64 → Prop}
  {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} {Stp : MachineState → Prop}

/-- **`segments::run`'s contract at one call of `execute_once` at `mo`, with its way.** `hpre`, `hpl`, `hC`, `hsh`, `hoff`: what `execute_once` has at the call `m` (`SegRunIn`). -/
theorem seg_call_through (hks : Placed SegmentsRun.code ks) (hcode : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) {W2 : BitVec 64 → Prop} {σ3 : RtState} {m3 : MachineData} (loaded : ExecLoaded W2 σ3 m3 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (j2 : SetupStops Stp (rt.withBudget Sl) tb off) {R H G' : BitVec 64 → Prop} {r : RtState} {bl : List Region} {t : Option Hints.GPowHdr} {m mo : MachineData}
    (hpre : ∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) (rt.withBudget Sl) S r (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t m) (hpl : NoWrap (reg m .rsi) 48)
    (hC : CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ2 m2 G' S T r t m R bl)
    (hTi : TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams m) (hG : ∀ q, G' q → G q)
    (hsh : (publishVocab tb off σ2 m2 m2.dmem).Sh.At r m.dmem H) (hoff : ∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
    (hr : Runs Host.exe ⟨mo, Kraken.label! executeOnceLabel⟩ ⟨m, Kraken.label! segRunLabel⟩) :
    ∃ c, (RunCall (rt.withBudget Sl) tb off S ks x program mo c ∧ c.m0 = m) ∧ SegThrough Stp off c (fun r2 ↦ r2.pc = retOf m ∧ rspOf r2.data = rspOf m + 8#64 ∧
      SegRunPostShared (fixedKit R rowsHeld) (publishVocab tb off σ2 m2 m2.dmem) (rt.withBudget Sl) S r H (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl m r2.data) ⟨m, Kraken.label! segRunLabel⟩ := by
  have hR := hRC.withBudget
  have hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  have ht := hC.tls
  obtain ⟨R', hTi⟩ := hTi
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  have hS : drainFrame + 232 ≤ S + WalkMem.walkFrame := by omega
  subst ht
  rw [show Kraken.label! segRunLabel = Host.addrOf ks from hks.label (j := 0) rfl] at hr ⊢
  let e0 : SegRun.Top.Ctx := {
    K := tightKit R', KSreads := R', KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := rt.withBudget Sl, S := S, σ0 := r, plan := (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog,
    threads := T, x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1, es0 := [], bl0 := bl, tb0 := t, m0 := m, k := ks }
  obtain ⟨W, -, hst, hcall, hrest, hro, hrd, -⟩ := pool_of_call (c := e0) (Sd := 0) (hC.sub hTi.sub) (fun W hW ↦ (hpre W hW).tight hTi) hG (by show 0 + drainFrame + 232 ≤ S + _; omega)
  have hL : SegRun.Top.Layout (e0.withW W) := .of_pre hst.toSegRunPre (fun q hq ↦ (hst.planOff q hq).2) hpl hC.here.noWrap.1 (.of_reads fun q hq ↦ .inr (.inl hq))
    ⟨hal _ (.head _), hal _ (.tail _ (.head _))⟩
  have hpool : (∃ P l, PoolSite (e0.withW W) P r l t bl m.dmem ∧ P.tbs 0 = r.tls 0 ∧ P.off = off ∧ P.cell = r.tls 0 + addrOf workerIdDtpoffLabel ∧
        ∀ q, W q → WarmW (e0.withW W) P l q) ∨
      ∃ (J : Image) (line : BitVec 64 × Nat), ColdSite J (e0.withW W) r (r.tls 0) off line m.dmem ∧ ∀ q, W q → ColdW (e0.withW W) line q := by
    rcases hcall with ⟨P, l, A, h0, h1, h2, -, hw⟩ | ⟨line, C, -, hw⟩
    · refine .inl ⟨P, l, A, h0, h1, h2, fun q hq ↦ ?_⟩
      rcases (hw q).1 hq with h | h | h | ⟨b, hb, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨h.1, .inl h⟩)
      · exact .inr (.inl ⟨h.1, .inr h.2⟩)
      · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
        refine .inr (.inr ⟨i, List.mem_range.1 hi, ?_⟩)
        rcases List.mem_cons.1 hb with rfl | hb
        · exact .inl h
        · rw [List.mem_singleton.1 hb] at h
          exact .inr h
    · refine .inr ⟨_, line, C, fun q hq ↦ ?_⟩
      rcases (hw q).1 hq with h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · rw [scratchCell_obj C.cold.loader.scratch] at h
        exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  obtain ⟨hW, hT, M, hM⟩ := SegRun.Top.ready_start (e := e0.withW W) (H := H) hsh.1 hoff hC.here proveImage_statics hst.table.1
    (hpool.imp_left fun ⟨P, l, A, h⟩ ↦ ⟨P, l, A.ready, h⟩)
  have hE : SegRun.Top.OnceEntry (fun s ↦ SegRun.Top.Serial.LoopBy s ∧ SegRun.Top.Serial.ShortBy s) (r.tls 0 + addrOf workerIdDtpoffLabel) off σ2 m2 H (e0.withW W) :=
    ⟨hst, hL, ⟨SegRun.Top.loopBy_seed, .start hv hsp⟩, hrest, ⟨W, rfl⟩, hC.here.loader.scratch, hro, hrd, hW, M, hM⟩
  obtain ⟨L, F⟩ := SegRun.Top.onceLibs_of_contracts_at (A := fun _ ↦ True) (rt := rt.withBudget Sl) (S := S) (KE := fun _ _ _ _ ↦ True) hR hcode hx hdk hal hal' loaded.tableAt h1 h2 h3 R' H (e0.withW W) trivial rfl rfl rfl rfl rfl hks hE
  refine ⟨e0.withW W, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨R', rfl, hTi.few⟩, hst, hL, ⟨Sc, L, F⟩, hr⟩, rfl⟩,
    SegRun.Top.SegThrough.bind (segRun_through j1 j2 L F hks hR.1 (show Sl ≤ S by omega) hE hT hsh.2 fun e he ↦ ?_) fun _ hp ↦
      .done _ (.inl ⟨hp.1, hp.2.1, SegRunPostShared.wide hTi.sub hp.2.2⟩)⟩
  rw [show (e0.withW W).x0 = _ from seedState_start hser.start] at he
  exact run_no_error hv hsp hser he

/-- **`execute_once` with segments, in the published run's call of `cpu::prove`, on its way.** From the call at `m`: a stop, or the call `c` of `segments::run` at the program's seed, and from it
through its first launch and the join after it to `execute_once`'s return with its postcondition. The premises are those of `once_closed_in`, with the two stop sets `Stp` and `Cs`. -/
theorem once_through {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) (hps : Placed SegmentsRun.code ks)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupStops Stp (rt.withBudget Sl) tb off)
    (j1 : ∀ st, JoinStop st → Stp st) {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl true m) :
    Eventually (step1 Host.exe) (fun q ↦ Stp q ∨ ∃ c, RunCall (rt.withBudget Sl) tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      SegThrough Stp off c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
          program true m st'.data) q) ⟨m, Kraken.label! executeOnceLabel⟩ := by
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  obtain ⟨_, hkr⟩ := hc2.merge.rowSetDrop
  have hl := loaded.image
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl ≤ Sl ∧ Sl + 8 ≤ S + segRunFrame := by omega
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
  have hpc : st.pc = Kraken.label! segRunLabel := by
    obtain ⟨_, _, _, -, -, -, ⟨h, -⟩, -⟩ := hc
    exact h
  have est : st = ⟨st.data, Kraken.label! segRunLabel⟩ := by rw [← hpc]
  obtain ⟨c, ⟨hcall, hc0⟩, hthr⟩ := back_seg_through (Block := Block) hpl h hsp hv hl.once hP hl.labs hser hout htop h2' hlv hlb b1 hc (lone.free.up (by omega)) lone.free (by omega) hdk hkr hkm
    (X := fun c d ↦ RunCall (rt.withBudget Sl) tb off S ks x program m c ∧ c.m0 = d) (fun R H1 r1 bl t k1 k2 k3 kt k4 k5 ↦
      seg_call_through hps hc2 hx loaded hsp hv hser hRC hdk h1 h2 h3 j1 hset k1 k2 k3 kt (fun q hq ↦ entryWr_heap h hq) k4 k5 (est ▸ hrun))
  refine .inr ⟨c, hcall, ?_, hthr⟩
  rw [hc0, hcall.k, est, hps.label (l := segRunLabel) (j := 0) rfl]
  rfl

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.seg_call_through
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_through
