module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceSeed
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.ErrEnd
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.SegSame
public import ProverAsm.Contract.Prove.TopoIf
public import ProverAsm.Contract.Prove.PagedRepr
public import ProverAsm.Contract.Prove.PublishCut
public import ProverX64V3Clmul.Execute.ExecOnce.WalkShared
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the entry to the return, for a run that is known

The serial observation of the run (`SerialRun`) halts without an unwritten read. Then a call of `execute_once` gives this run, with at least its pages, or `None`.

- `serialExec`: the published run of the serial observation;
- `SegRunIn`: the contract of `segments::run` as the call needs it, for the shared memory of `execute_once`;
- `post_paged`, `post_pagedOf`: the postcondition for the machine's pages is the one for `pagedRepr`, or for `pagedReprOf`;
- the five names with `_from`: the theorems below for each `tp`; without `_from` each follows from the case `tp = false`;
- `back_seg_way`: from the call of `segments::run` to `execute_once`'s return, on the way of its contract; `back_walk_cut`: from the call of `walk::<Mem>`, with this call and its return in view;
- `back_seg`, `back_walk`: from the call of `segments::run`, or of `walk::<Mem>`, to `execute_once`'s return;
- the five names with `_pages`: the forms with `_from` for each choice `N` of the page counts that holds of each run (`EachPages`); the forms with `_from` are the case `PagesOf` (`pagesOf_each`);
- **`once_known`**: from the entry to the return; `once_known_uninit`: the same, where the ends of the two setups are asked only if the pool is not set up.

In the theorems with `_from` the shared memory is `ExecVocab.topoIf` of the call's own, for each `tp`. For `tp = true` the entry has `TOPOLOGY` set, a premise on the state there (no caller is shown to meet it), and so has each return, also the one with `None`.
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
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes)
open LeanVM.Semantics (LeanIsaProgram)

@[expose] public section

/-- **The published run of the serial observation** `y`, `es`: its tables are the steps' as `record` makes them. -/
def serialExec {Block : Type} (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) : Execution (EntryTypes RunTrace Block) :=
  ⟨(toExecution y).mem, (toExecution y).cycles, (toExecution y).memUsed, (toExecution y).unconstrainedReads.toList,
    ⟨(ProverAsm.Model.Trace.record es
        ⟨RowSet.new, Array.replicate program.decoded.prog.length 0, Array.replicate (toExecution y).mem.len 0⟩).rows.toTables, bcCounts program y,
      1 + max ((bcCounts program y).foldl max 0) y.1.counts⟩⟩

/-- **`segments::run`'s contract as `execute_once` calls it**, for the shared memory with the names `V`: at the entry its precondition `SegRunPre` holds at the real runtime `r`,
and the shared memory `H` is there, off the call's stack and off what the call writes; it returns with `SegRunPostShared`, or the run ends in `Stp`. The precondition
holds for each write set in `G`: the callee takes the one of the pool that is there. `D`: what the call says of the plan, of the walk's state and of that pool (`CallShare`) and of the shared reads (`TightAt`). -/
def SegRunIn [Host] (Stp : MachineState → Prop) (V : ExecVocab) (rt : Runtime) (S : Nat) (G : BitVec 64 → Prop)
    (D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop) : Prop :=
  ∀ (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (plan : Plan) (prog : LeanIsaProgram) (T : Nat) (s : WalkState GPow) (bl : List Region)
    (t : Option Hints.GPowHdr), EntryImage.SpecOrStop Stp (Kraken.label! segRunLabel)
      (fun m ↦ (∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan prog T s [] bl t m) ∧ D plan T s r t m R bl ∧ V.Sh.At r m.dmem H ∧
        ∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
      (SegRunPostShared (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl)

/-- **`walk::<Mem>`'s contract as `execute_once` calls it**: from the state `x` of the plan `plan`, with no stop, it returns with its postcondition or the run ends in `Stp`. -/
def WalkMemIn [Host] (Stp : MachineState → Prop) (K : WalkMem.MemWalkKit) (rt : Runtime) (S : Nat) (plan : Plan) (x : WalkState GPow) : Prop :=
  ∀ σ prog es bl tb, EntryImage.SpecOrStop Stp (Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel)
    (WalkMem.WalkMemPre K rt S σ plan prog x es .never bl tb) (WalkMem.WalkMemPost K rt S σ plan prog x es .never bl)

/-- The results of a call for the run `e`, as the machine leaves it: with some pages, at least the model's. -/
def pagedRun {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) : OnceRel RunTrace Block :=
  fun _ seg o ks' ↦ (seg = true ∧ o = .ok none) ∨ ∃ P, e.mem.pages ≤ P ∧ o = .ok (some (withPages e P)) ∧ ks' = ks

/-- The results of a call for the run `e`, as the machine leaves it: with one of the page counts that `N` allows. -/
def pagedRunOf {Block : Type} (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) : OnceRel RunTrace Block :=
  fun _ seg o ks' ↦ (seg = true ∧ o = .ok none) ∨ ∃ P, N e P ∧ o = .ok (some (withPages e P)) ∧ ks' = ks

end

public section

/-- **The postcondition with the machine's pages** gives the one for `pagedReprOf`, for the page counts that `N` allows. -/
theorem post_pagedOf [Kraken.Labels] {Block : Type} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {V : ExecVocab} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {rt : Runtime} {S : Nat} {σ : RtState}
    {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}
    (h : ExecuteOncePost V (pagedRunOf N e ks) (runRepr Block) rt S σ H program seg m m') : ExecuteOncePost V (oneRun e ks) (pagedReprOf Block N) rt S σ H program seg m m' := by
  obtain ⟨σ', H', hS, o, ks', ebl, kbl, hR, hv, hO, hs, ht⟩ := h
  rcases hR with ⟨hseg, rfl⟩ | ⟨P, hP, rfl, rfl⟩
  · exact ⟨σ', H', hS, _, ks', ebl, kbl, .inl ⟨hseg, rfl⟩, hv, hO, hs, ht⟩
  · obtain ⟨h1, h2, h3⟩ := hs
    exact ⟨σ', H', hS, .ok (some e), ks', ebl, kbl, .inr ⟨rfl, rfl⟩, hv, hO, ⟨h1, h2, P, hP, h3⟩, fun _ ↦ ht ⟨_, rfl⟩⟩

/-- **The postcondition with the machine's pages** gives the one for `pagedRepr`. -/
theorem post_paged [Kraken.Labels] {Block : Type} {V : ExecVocab} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {rt : Runtime} {S : Nat} {σ : RtState}
    {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}
    (h : ExecuteOncePost V (pagedRun e ks) (runRepr Block) rt S σ H program seg m m') : ExecuteOncePost V (oneRun e ks) (pagedRepr Block) rt S σ H program seg m m' :=
  post_pagedOf (N := fun e P ↦ e.mem.pages ≤ P) h

/-- **The kit's `Held` in the words of the `Execution`.** -/
theorem heldRows_fixed (R : BitVec 64 → Prop) : HeldRows (fixedKit R rowsHeld) := by
  rintro d rw la es ks hb ⟨rh, hk, hbl, hR, hV, hL⟩
  exact ⟨rh, hk, hbl, hR, hV, hL⟩

/-- The walk's state at the call is the start of the serial observation. -/
theorem seedState_start {x : Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (h : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m1) :
    seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 =
      (m1, run0 (onePlan program), #[]) := by
  rw [startMem_eq] at h
  cases h
  rfl

variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem} {Z : BitVec 64 → Prop} {σ0 σ r : RtState} {m0 m : MachineData}
  {rt : Runtime} {S k T : Nat} {H Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Stp : MachineState → Prop}
  {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region} {tp : Bool}

/-- **`TOPOLOGY` at the call** is that of the entry that the walk goes on from. -/
theorem topo_at_call {h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)} (hT : TopologyAt T w) {d : DataMem}
    (h : (callVocab tb cell off σs ms w0 σ H m h0 w).Sh.At r d Hq) : TopologyAt T d :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦ h.2.1 _ (inRange_offset (by unfold topoBytes at hi; omega))

/-- **What both returns take of the call**: the entry that the walk goes on from has the entry's bytes but for held ones, and the caller's buffer. -/
theorem back_facts [CallShape] (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg
      { m with dmem := w }) :
    (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) ∧ (∀ q, (w.get? q).isSome = (m.dmem.get? q).isSome) ∧
      ∀ hk n, VecHdrAt w (reg m .r9) hk n → hk.block lanesBytes = onceBuf m := by
  have hs2 : ∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q := fun q hq ↦ hout q fun hx ↦ hq (htop q hx)
  have hm2 : ∀ q, (w.get? q).isSome = (m.dmem.get? q).isSome := fun q ↦ by
    by_cases hq : HeldMem σ H q
    · rw [((callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.off h2.shared.1 q hq).1]
      rcases hq with hq | ⟨b, hbl, -, hin⟩
      · exact (((onceVocab tb cell off σs ms w0).whole.Sh.off h.shared.1 q hq).1).symm
      · obtain ⟨i, hi, rfl⟩ := range_exists hin
        exact ((h.rt.2.2.1.2.2 b hbl).1 i hi).symm
    · rw [hs2 q hq]
  refine ⟨hs2, hm2, fun hk n hvk ↦ ?_⟩
  refine (onceBuf_hdr (m := { m with dmem := w }) hvk).trans ?_
  have key : ∀ j < 3, fieldOf w (reg m .r9) j = fieldOf m.dmem (reg m .r9) j := fun j hj ↦ Moved.word fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hs2 _ fun hx ↦ (h.shared.2 _ hx).2 (reg m .r9, 24) (by simp [onceWr]) (inRange_offset (by omega))
  show vecBlock 200 (fieldOf w (reg m .r9) 0) (fieldOf w (reg m .r9) 1) = _
  rw [key 0 (by decide), key 1 (by decide)]
  exact rfl

/-- **The page counts `N` hold of each run** of `execute_once` on the input, with segments or without them, against the serial run `y`, `es`. -/
@[expose] def EachPages {Block : Type} (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) : Prop :=
  ∀ {threads : Nat} {segments : Bool} {y' : WalkState GPow} {es' : List Emit}, RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es' → N (serialExec program y es) y'.1.pages

omit [Host] in
/-- The serial run's count, or one more, holds of each run. -/
theorem pagesOf_each {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) :
    EachPages (Block := Block) PagesOf x program y es := by
  intro _ _ _ _ hrun
  exact ⟨(run_same hv hsp hser hrun).2.2.1, run_pages hv hsp hser hrun⟩

/-- **`back_seg_way_from` for each choice `N` of the page counts** that holds of each run on the input (`hpg`). -/
theorem back_seg_way_pages [CallShape] {ι : Type} {Way : ι → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : ι} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block) → Nat → Prop} (hpg : EachPages N x program y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    {X : ι → MachineData → Prop} (hseg : ∀ (R H1 : BitVec 64 → Prop) (bl : List Region) (t : Option Hints.GPowHdr),
      (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte Z σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t st.data) → NoWrap (reg st.data .rsi) 48 →
      CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl →
      TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data → (onceVocab tb cell off σs ms w0).whole.Sh.At r st.data.dmem H1 →
      (∀ q, HeldMem r H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data bl q) →
      (∃ pb, R = eoReadsOf (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) wb pb ∧ ∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) → ∃ c, X c st.data ∧ Way c (fun r2 ↦ r2.pc = retOf st.data ∧ rspOf r2.data = rspOf st.data + 8#64 ∧
          SegRunPostShared (fixedKit R rowsHeld) (onceVocab tb cell off σs ms w0).whole rt S r H1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
            (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl st.data r2.data) ⟨st.data, Kraken.label! segRunLabel⟩) :
    ∃ c, X c st.data ∧ Way c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) st := by
  obtain ⟨d0, pb, bl1, hd0, hpb, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, hpre, hsh⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h.base hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP callRepr_name).1
  have hbuf := hb0 hk 0 hvk
  rw [hbuf] at hb hpre hsh hpb
  -- the shared memory at the call
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩ := b1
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
    exact (seg_post_none (Block := Block) (Rel := pagedRunOf N (serialExec program y es) ⟨y.2.2.toList⟩) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest (ExecVocab.topoIf_entry h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ (.inl ⟨rfl, rfl⟩)).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, post_pagedOf a3⟩
  · -- `Ok(true)`
    obtain ⟨rfl, ⟨rows, hrows, hz⟩, ht0, ht1, hn⟩ := hres
    rw [List.append_nil] at hstep
    rw [List.nil_append] at hz
    have hrows' := hrows
    rw [hstart] at hrows'
    have hrun : RunSteps GPow (onePlan program) x.prog T true (x.input.word0, x.input.word1) y' (rows.map (·.emit)) := ⟨m1, hSer, rows, hrows', rfl⟩
    obtain ⟨q1, q2, q3, -⟩ := runExec_same (Block := Block) hv hsp hser hrun
    refine (seg_post_ok (Block := Block) (Rel := pagedRunOf N (serialExec program y es) ⟨y.2.2.toList⟩) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlv hlb hC hfree
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest (ExecVocab.topoIf_entry h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ hn (.inr ⟨y'.1.pages, hpg hrun, ?_, q2⟩)).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, post_pagedOf a3⟩
    have hn' : (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.prog.size = program.decoded.prog.length := (prog_size hv hsp).1
    rw [hn', q1]
    rfl

/-- **`back_seg_way` for each `tp`**: with `TOPOLOGY` set at the entry (`tp = true`) it is set at the return. `hT`: it is set after the dispatch. The contract of the call (`hseg`) also gets the runtime and the shared
reads there: those of `execute_once`'s call, with the plan's buffers `pb`, which are live and none of the objects' blocks. -/
theorem back_seg_way_from [CallShape] {ι : Type} {Way : ι → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : ι} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    {X : ι → MachineData → Prop} (hseg : ∀ (R H1 : BitVec 64 → Prop) (bl : List Region) (t : Option Hints.GPowHdr),
      (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte Z σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t st.data) → NoWrap (reg st.data .rsi) 48 →
      CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl →
      TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data → (onceVocab tb cell off σs ms w0).whole.Sh.At r st.data.dmem H1 →
      (∀ q, HeldMem r H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data bl q) →
      (∃ pb, R = eoReadsOf (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) wb pb ∧ ∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) → ∃ c, X c st.data ∧ Way c (fun r2 ↦ r2.pc = retOf st.data ∧ rspOf r2.data = rspOf st.data + 8#64 ∧
          SegRunPostShared (fixedKit R rowsHeld) (onceVocab tb cell off σs ms w0).whole rt S r H1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
            (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl st.data r2.data) ⟨st.data, Kraken.label! segRunLabel⟩) :
    ∃ c, X c st.data ∧ Way c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) st :=
  back_seg_way_pages (N := PagesOf) (Way := Way) (X := X) (@hbind) hpl h hsp hv hO hP hC hser (pagesOf_each hv hsp hser) hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg

/-- **From the call of `segments::run` to `execute_once`'s return**, for the run of the serial observation, on the way `Way c Q` that the call's contract says (`hseg`): any way to a state with `Q`
that goes on to a later state (`hbind`). `h2`, `hlv`, `hlb`, `b1`, `hc`: what `seed_run` gives at the call; `hC`, `hfree` to `hkm`: what the code past the call takes. -/
theorem back_seg_way [CallShape] {ι : Type} {Way : ι → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : ι} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    {X : ι → MachineData → Prop} (hseg : ∀ (R H1 : BitVec 64 → Prop) (r1 : RtState) (bl : List Region) (t : Option Hints.GPowHdr),
      (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte Z σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t st.data) → NoWrap (reg st.data .rsi) 48 →
      CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r1 t st.data R bl →
      TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data → (onceVocab tb cell off σs ms w0).whole.Sh.At r1 st.data.dmem H1 →
      (∀ q, HeldMem r1 H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data bl q) → ∃ c, X c st.data ∧ Way c (fun r2 ↦ r2.pc = retOf st.data ∧ rspOf r2.data = rspOf st.data + 8#64 ∧
          SegRunPostShared (fixedKit R rowsHeld) (onceVocab tb cell off σs ms w0).whole rt S r1 H1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
            (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl st.data r2.data) ⟨st.data, Kraken.label! segRunLabel⟩) :
    ∃ c, X c st.data ∧ Way c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) st :=
  back_seg_way_from (tp := false) (@hbind) hpl h hsp hv hO hP hC hser hout htop nofun h2 hlv hlb b1 hc hfree hfs hSf hkr hkm fun R H1 bl t k1 k2 k3 kt k4 k5 _ ↦ hseg R H1 r bl t k1 k2 k3 kt k4 k5

/-- **`back_seg_from` for each choice `N` of the page counts** that holds of each run on the input (`hpg`). -/
theorem back_seg_pages [CallShape] {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block) → Nat → Prop} (hpg : EachPages N x program y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st') st := by
  obtain ⟨-, -, h⟩ := back_seg_way_pages (ι := Unit) (Way := fun _ Q st ↦ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stp r) st)
    (fun h hq ↦ Eventually.bind h fun r h ↦ h.elim (hq r) fun h ↦ .done _ (.inr h)) (Block := Block) hpl h hsp hv hO hP hC hser hpg hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm (X := fun _ _ ↦ True)
    fun R H1 bl t k1 k2 k3 kt k4 k5 _ ↦ ⟨(), trivial, hseg R r H1 _ _ T _ bl t st.data ⟨k1, ⟨rfl, rfl, k2, k3, kt⟩, k4, k5⟩⟩
  exact h

/-- **`back_seg` for each `tp`**, as `back_seg_way_from`. -/
theorem back_seg_from [CallShape] {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st') st :=
  back_seg_pages (N := PagesOf) hpl h hsp hv hO hP hC hser (pagesOf_each hv hsp hser) hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg

/-- **From the call of `segments::run` to `execute_once`'s return**, for the run of the serial observation. `h2`, `hlv`, `hlb`, `b1`, `hc`: what `seed_run` gives at the call;
`hC`, `hfree` to `hkm`: what the code past the call takes; `hseg`: the contract of the call. -/
theorem back_seg [CallShape] {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st') st :=
  back_seg_from (tp := false) hpl h hsp hv hO hP hC hser hout htop nofun h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg

/-- **`back_walk_cut_from` for each choice `N` of the page counts** that holds of each run on the input (`hpg`). -/
theorem back_walk_cut_pages [CallShape] {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block) → Nat → Prop} (hpg : EachPages N x program y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) :
    st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250) ∧ ∃ (R : BitVec 64 → Prop) (bl' : List Region),
      WalkMem.WalkMemPre (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl' t st.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st.data → rspOf st2.data = rspOf st.data + 8#64 →
        WalkMem.WalkMemPost (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl' st.data st2.data →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
          ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) rt (S + segRunFrame + frameSize) σ H program false
            m st'.data) st2 := by
  obtain ⟨d0, pb, bl1, hd0, -, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, -, hpre, -⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h.base hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP callRepr_name).1
  rw [hb0 hk 0 hvk] at hb hpre
  -- the shared memory at the call; `TOPOLOGY` is `w`'s
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩ := b1
  have hTn : TopologyAt T st.data.dmem := topo_at_call (h0 := h.base.histPre) hT ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩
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
  rw [show (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }).mf = program.decoded.mainFrame from rfl,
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
  obtain ⟨Hq', hback⟩ := onceBack_hist (topoIf_stable (whole_stable _)) h hm2 rfl he hlv hd hrt hb (ExecVocab.topoIf_at h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf
  rw [hd.rdx, hd.rcx, hd.r8] at hz
  rw [hd.rcx] at hn
  rw [hd.rdi] at ht0
  refine (run_post_ok (Block := Block) (Rel := pagedRunOf N (serialExec program y es) ⟨y.2.2.toList⟩) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlb (xOff_pre h) (xRegs_pre h hC) hfree
    site_walk rfl (.inr rfl) (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest ⟨H1, ExecVocab.topoIf_at h1 hTn, hla, h3, h4.topoIf⟩ hla hback hpc2 hsp2 ⟨T, hstep.topo⟩ (heldRows_fixed _) hz ht0
    fun pcs hp ↦ .inr ⟨y1.pages, hpg hrun, ?_, q2⟩).mono fun _ ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, post_pagedOf a3⟩
  have hn' : (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.prog.size = program.decoded.prog.length := (prog_size hv hsp).1
  obtain rfl : pcs = _ := hp.2.symm.trans hn.2
  rw [hn', q1]
  rfl

/-- **`back_walk_cut` for each `tp`**, as `back_seg_way_from`: the call with its precondition, and from each return of it with its postcondition the return of
`execute_once`. The premises are `back_seg`'s, with `hT`, the threads that `PoolIn` names. -/
theorem back_walk_cut_from [CallShape] {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) :
    st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250) ∧ ∃ (R : BitVec 64 → Prop) (bl' : List Region),
      WalkMem.WalkMemPre (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl' t st.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st.data → rspOf st2.data = rspOf st.data + 8#64 →
        WalkMem.WalkMemPost (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl' st.data st2.data →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
          ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program false
            m st'.data) st2 :=
  back_walk_cut_pages (N := PagesOf) (Dw := Dw) hpl h hsp hv hO hP hC hser (pagesOf_each hv hsp hser) hout htop hT h2 hlv hlb b1 hc hfree

/-- **From the call of `walk::<Mem>` to `execute_once`'s return**, for the run of the serial observation: the call with its precondition, and from each return of it with its postcondition the return of
`execute_once`. The premises are `back_seg`'s, with `hT`, the threads that `PoolIn` names. -/
theorem back_walk_cut [CallShape] {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) :
    st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250) ∧ ∃ (R : BitVec 64 → Prop) (bl' : List Region),
      WalkMem.WalkMemPre (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl' t st.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st.data → rspOf st2.data = rspOf st.data + 8#64 →
        WalkMem.WalkMemPost (fixedKit R rowsHeld) rt (S + 2448) r (onePlan program) x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl' st.data st2.data →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
          ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program false
            m st'.data) st2 :=
  back_walk_cut_from (tp := false) hpl h hsp hv hO hP hC hser hout htop hT h2 hlv hlb b1 hc hfree

/-- **`back_walk_from` for each choice `N` of the page counts** that holds of each run on the input (`hpg`). -/
theorem back_walk_pages [CallShape] {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block) → Nat → Prop} (hpg : EachPages N x program y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) rt (S + segRunFrame + frameSize) σ H program false
        m st'.data) ∨ Stp st') st := by
  obtain ⟨hpc, -, R, _, hpre, hback⟩ := back_walk_cut_pages (Block := Block) hpl h hsp hv hO hP hC hser hpg hout htop hT h2 hlv hlb b1 hc hfree
  have h := hwalk R r _ _ _ t st.data hpre
  rw [← hpc] at h
  exact h.bind fun st2 h ↦ h.elim (fun ⟨a1, a2, a3⟩ ↦ (hback st2 a1 a2 a3).mono fun _ h ↦ .inl h) fun h ↦ .done _ (.inr h)

/-- **`back_walk` for each `tp`**, as `back_seg_way_from`. The premises are `back_seg`'s, with `hwalk`, the contract of the walk,
and `hT`, the threads that `PoolIn` names. -/
theorem back_walk_from [CallShape] {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program false
        m st'.data) ∨ Stp st') st :=
  back_walk_pages (N := PagesOf) (Dw := Dw) hpl h hsp hv hO hP hC hser (pagesOf_each hv hsp hser) hout htop hT h2 hlv hlb b1 hc hfree hwalk

/-- **From the call of `walk::<Mem>` to `execute_once`'s return**, for the run of the serial observation. The premises are `back_seg`'s, with `hwalk`, the contract of the walk,
and `hT`, the threads that `PoolIn` names. -/
theorem back_walk [CallShape] {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hser : SerialRun x program m1 y es) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program false
        m st'.data) ∨ Stp st') st :=
  back_walk_from (tp := false) hpl h hsp hv hO hP hC hser hout htop hT h2 hlv hlb b1 hc hfree hwalk

/-- **`once_known_from` for each choice `N` of the page counts** that holds of each run on the input (`hpg`). -/
theorem once_known_pages [CallShape] {Block : Type} {n St Sp Sd : Nat} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block) → Nat → Prop} (hpg : EachPages N x program y es)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hal : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : ProverX64V3Clmul.DispKit.SetupsFrom tp ms.dmem Stp Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.base.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st) ⟨m, Host.addrOf k⟩ := by
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦ .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  -- the witness's columns are in the blocks that hold it
  obtain ⟨-, wbl, hw, hwb⟩ := (h.base.hist (whole_stable _)).inputs
  have hwl : ∀ b ∈ wbl, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m := fun b hb ↦ by
    obtain ⟨q1, q2, q3⟩ := hwb b hb
    have h0 := (h.rt.2.2.1.2.2 b q1).2.2.2.2.1
    exact ⟨mem_view.mpr ⟨q1, q2⟩, fun hx ↦ (q3 0 h0).2 ⟨b, List.mem_append_right _ hx, inRange_offset h0⟩⟩
  have hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc wbl w program.decoded.witness
      (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })) := fun V w keep ↦
    witSrc_in (c := onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.2.2)
      fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (keep _ fun hx ↦ (hwb b hb).2.1 ⟨_, hx, inRange_offset hi⟩)
  refine (seed_run_at hpl h.base hsp hv hO hCl hC hP hlive hvec hwl hws hser.frame hnm
    ⟨hal, fun hu hc ↦ hset.topo (Bool.eq_false_iff.2 fun e ↦ (ExecVocab.topoIf_set h.shared.1 e).elim fun _ ht ↦ not_topoCold ht hc) hu, hset.pool⟩ hcs hst hD hX hXO hI hfmt hnew htls L hte henv hvi).bind fun st hst ↦ ?_
  rcases hst with hst | ⟨w, T, r, t, Hq, hout, hT, b1, -, h2, hlv, hlb, hc⟩
  · exact .done _ (.inr hst)
  cases seg with
  | true => exact back_seg_pages hpl h hsp hv hO hP hLab hser hpg hout htop (fun _ ↦ hT) h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg
  | false => exact back_walk_pages hpl h hsp hv hO hP hLab hser hpg hout htop hT h2 hlv hlb b1 hc hfree hwalk

/-- **`once_known` for each `tp`**, with the setups' ends that such a call can meet (`hset`). `hal`: `Stp` has a failed allocation. From the entry it returns with this run, in at least its pages, or with `None` if it has segments; or it ends in
`Stp`. The premises are `seed_run`'s, those of the code past the call, and the contracts of the two interpreters (`hseg`, `hwalk`). -/
theorem once_known_from [CallShape] {Block : Type} {n St Sp Sd : Nat} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hal : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : ProverX64V3Clmul.DispKit.SetupsFrom tp ms.dmem Stp Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.base.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st) ⟨m, Host.addrOf k⟩ :=
  once_known_pages (N := PagesOf) hpl h hsp hv hser (pagesOf_each hv hsp hser) hO hCl hC hLab hP hlive hvec hal hset hcs hst hD hX hXO hI hfmt hnew htls L hte henv hvi hfree hfs hSf hkr hkm hseg hwalk

/-- **`once_known`, where the ends of the two setups are asked only if the pool is not set up at the call** (`hset`). `hal`: `Stp` has a failed allocation. From the entry it returns with this run, in at least its pages, or with `None` if it has segments; or it ends in
`Stp`. The premises are `seed_run`'s, those of the code past the call, and the contracts of the two interpreters (`hseg`, `hwalk`). -/
theorem once_known_uninit [CallShape] {Block : Type} {n St Sp Sd : Nat} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hal : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st) ⟨m, Host.addrOf k⟩ :=
  once_known_from (tp := false) hpl h hsp hv hser hO hCl hC hLab hP hlive hvec hal (.of_stops hset) hcs hst hD hX hXO hI hfmt hnew htls L hte henv hvi hfree hfs hSf hkr hkm hseg hwalk

/-- **A call of `execute_once` on the input of a known run**: from the entry it returns with this run, in at least its pages, or with `None` if it has segments; or it ends in
`Stp`. The premises are `seed_run`'s, those of the code past the call, and the contracts of the two interpreters (`hseg`, `hwalk`). -/
theorem once_known [CallShape] {Block : Type} {n St Sp Sd : Nat} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunIn Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st) ⟨m, Host.addrOf k⟩ :=
  once_known_uninit hpl h hsp hv hser hO hCl hC hLab hP hlive hvec hset.alloc (fun _ ↦ hset) hcs hst hD hX hXO hI hfmt hnew htls L hte henv hvi hfree hfs hSf hkr hkm hseg hwalk

end

#guard_axioms post_paged
#guard_axioms back_seg
#guard_axioms back_walk_from
#guard_axioms back_walk
#guard_axioms once_known_from
#guard_axioms once_known_uninit
#guard_axioms once_known

end ProverX64V3Clmul.Execute.ExecOnce
