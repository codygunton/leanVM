module

public import ProverAsm.Model.End.ReprLaws
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookup
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCallees
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunTight
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): its contract in the published run's call of `cpu::prove`

**`once_in`**: `ExecuteOnceSharedIn` for a known run, from the start of `cpu::prove`'s call (`PublishStart`), the executor's image (`OnceImage`), the C library's
contracts, and the contracts of the two interpreters. Both calls of `execute_once` are covered: the one with segments, and the one after `None`, where the lanes' `Vec` can
have a buffer.

What a call of `execute_once` takes of the image follows from the start: the run between them never writes a byte that the image fixes, and the image's statics are shared memory
(`call_image`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

/-! ## The contract -/

@[expose] public section

/-- **What `execute_once` takes of the loaded image**, in the run from `m0` that may write the bytes `Z`: the constants at `m0`, which the run never writes; `TABLE` off
`__errno_location`'s GOT slot; and at each call of the run the image's fields of `PlanSite`. -/
structure OnceImage [CallShape] [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (tb : BitVec 64) (off : Nat) : Prop where
  once : OnceConsts Z σ0 m0
  loop : LoopConsts Z σ0 m0
  seg : SegConsts Z σ0 m0
  labs : LabsRo Z σ0 m0
  fixed : ∀ q, InRegions proveImage.fixed q → ¬ HeapByte Z σ0 m0 q
  errno : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8
  site : ∀ (V : ExecVocab) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (x : Input) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (seg : Bool)
    (m : MachineData), ExecuteOncePre V Z σ0 m0 callRepr rt (S + frameSize) σ H x p bl seg m → ImageHere proveImage (S + frameSize) σ tb off m →
      PlanJob.EoImage (onceCall V rt S σ H p m) tb off σ ∧ EoLabRo (onceCall V rt S σ H p m) ∧ PlanJob.EoPlanRo (onceCall V rt S σ H p m) ∧
        EoVt (onceCall V rt S σ H p m) ∧ NoWrap (addrOf Disp.eoK.vt) (vtableCall + 8)

/-- **`segments::run`'s contract in the calls of `execute_once`** that the run of `cpu::prove` from `m0` makes: with the model's plan of the program and the
witness (`planNew`), at the start `seedState` of the walk, with the plan's header in the caller's frame, and what the call says of the pool (`CallShare`).
`S0`: the stack of `cpu::prove`'s call. It promises nothing for another plan. `once_in_on` assumes it and calls with this plan only, so its conclusion is the same. -/
def SegRunAtOnce [CallShape] [Host] (Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off S0 S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState)
    (H0 : BitVec 64 → Prop) (m0 : MachineData) : Prop :=
  SegRunIn Stp (publishVocab tb off σ0 m0 m0.dmem) rt S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) fun plan T s r t d R bl' ↦
    plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧
    s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg d .rsi) 48 ∧
    ∃ σ H bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x
        program bl seg m ∧
      CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r t d R bl'

end

public section

/-- A contract for each call is one for these. -/
theorem SegRunAtOnce.tight [CallShape] [Host] {Stp : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (h : SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0) : SegRunAtTight Stp rt tb off S0 S x program σ0 H0 m0 :=
  fun R r H plan prog T s bl t m hm ↦ h R r H plan prog T s bl t m ⟨hm.1, hm.2.1.1, hm.2.2⟩

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat}
  {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **The dispatcher's own bytes are thread-locals of the image.** -/
theorem own_image (ho : ScratchDtpoff off) {q : BitVec 64} (h : OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q) : ImgRw tb q := by
  have cell : ∀ {l : Label × Nat}, l ∈ proveImage.locals → InRange (tb + addrOf l.1) l.2 q → ImgRw tb q := fun hl hx ↦
    ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩), hx⟩
  rcases h with h | h | h | h
  · refine cell (l := (scratchDtpoffLabel, scratchCellBytes)) (by decide +kernel) ?_
    unfold scratchCell at h
    rwa [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from ho] at h
  · exact cell (l := (workerIdDtpoffLabel, 8)) (by decide +kernel) h
  · exact cell (l := (inTaskDtpoffLabel, 1)) (by decide +kernel) h
  · exact cell (l := (spawnHooksDtpoffLabel, 16)) (by decide +kernel) h

/-- **The image at a call of `execute_once`**, in the run of `cpu::prove` from `m0`; its statics and thread-locals are shared memory in no live block. -/
theorem call_image [CallShape] (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0) {n : Nat} {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {seg : Bool}
    {m : MachineData} {PR : ProgramRepr} (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 PR rt n σ H x program bl seg m) :
    ImageHere proveImage n σ tb off m ∧ ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  have same : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = m0.dmem.get? q := fun r hr q hq ↦
    h.run.1.same q (hl.fixed q ⟨r, hr, hq⟩)
  have rw : ∀ q, ImgRw tb q → H q := fun q hq ↦ image_shared hs.image.loader.scratch h.shared.1.1 hq
  refine ⟨{
    sub := hs.image.sub
    link := hs.image.link
    file := hs.image.file.of_same same
    loader := hs.image.loader.of_same same
    image := fun r hr ↦ ⟨fun i hi ↦ (h.run.1.offHeap (hs.not_src ⟨r, hr, inRange_add hi⟩)).1, fun q hq ↦ (h.run.1.offHeap (hs.not_src ⟨r, hr, hq⟩)).2⟩
    hole := h.run.1.holeUnmapped hs.image.hole
    stk := fun q hq ⟨r, hr, hx⟩ ↦ ?_ }, fun q hq ↦ ⟨rw q hq, ?_⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hl.fixed q ⟨r, hr, hx⟩ (h.run.2 q (.inl hq))
      · exact (h.shared.2 q (.inl (rw q ⟨r, List.mem_append_left _ hr, hx⟩))).1 hq
    · exact (h.shared.2 q (.inl (rw q ⟨r, List.mem_append_right _ hr, hx⟩))).1 hq
  · obtain ⟨r, hr, hx⟩ := hq
    refine (h.run.1.offHeap (hs.not_src ⟨r, ?_, hx⟩)).2.2
    exact (List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)) (List.mem_append_right _)

/-- **`once_in_tight_from` for each choice `N` of the page counts** that holds of each run on the input (`hpg`). -/
theorem once_in_tight_pages [CallShape] {tp : Bool} {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block) → Nat → Prop} (hpg : EachPages N x program y es)
    (hset : ProverX64V3Clmul.DispKit.SetupsFrom tp m0.dmem Stp Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpecDf rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunAtTight Stp rt tb off S0 S x program σ0 H0 m0)
    (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ExecuteOnceSharedIn Stp ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  intro σ H p bl seg m ht0
  have h := ht0.base
  obtain ⟨hprog, rfl⟩ := ProverAsm.Model.End.programAt_only.1 h.prog
  have h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x p bl
      seg m := { h with prog := hprog, inputs := h.inputs }
  have ht : ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x p bl
      seg m := { h with shared := ht0.shared }
  obtain ⟨hI, hX⟩ := call_image hs hl h
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hl.site _ _ _ _ _ _ _ _ _ _ (h.preVocab hX) hI
  -- the setups' contracts at stacks of at least the library's
  have hT : rt.budget ≤ max rt.budget St ∧ max rt.budget St + 8 ≤ S + segRunFrame := by unfold onceCallRoom at hroom; omega
  have hP : rt.budget ≤ max rt.budget Sp ∧ max rt.budget Sp + 8 ≤ S + segRunFrame := by unfold onceCallRoom at hroom; omega
  have hw : Eventually (step1 Host.exe) _ ⟨m, Host.addrOf k⟩ := once_known_pages (Block := Block) hpl ht hsp hv hser hpg hl.once hl.loop hl.seg hl.labs callRepr_laws hlive hvec (fun st h ↦ hcs st (hca st h)) hset hcs hst
    ⟨s1, s2, s3, s4, s5, hT, hP, topo.up (Nat.le_max_right _ _), pool.up (Nat.le_max_right _ _), ⟨hdk.1.up (Nat.le_max_right _ _), hdk.2.up (Nat.le_max_right _ _)⟩, roomD, by omega, drain, lone, once_claim hcode roomC hca⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hbc hroom) hl.errno (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once callRepr_laws callRepr_name).1 h2 hs.image hl.fixed hkey) (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩))) (lone.free.up (by omega)) lone.free (by unfold onceCallRoom at hroom; omega) hkr hkm
    (fun R r H' plan prog T s bl' t d ⟨a, ⟨e0, e, hw, b, b2⟩, c⟩ ↦ hseg R r H' plan prog T s bl' t d ⟨a, ⟨⟨e0, e, hw, σ, H, bl, seg, m, h, b⟩, b2⟩, c⟩) hwalk
  rw [show Kraken.label! executeOnceLabel = Host.addrOf k from hpl.label (j := 0) rfl]
  exact hw

/-- **`once_in_tight` for each `tp`**, with the setups' ends that such a call can meet (`SetupsFrom`). For `tp = true` it is the contract for calls with `TOPOLOGY` set, a
premise on the state at the entry; then each return has it set too, and no stop inside its setup is asked. -/
theorem once_in_tight_from [CallShape] {tp : Bool} {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hset : ProverX64V3Clmul.DispKit.SetupsFrom tp m0.dmem Stp Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpecDf rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunAtTight Stp rt tb off S0 S x program σ0 H0 m0)
    (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ExecuteOnceSharedIn Stp ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_in_tight_pages (N := PagesOf) hpl hs hl hsp hv hser (pagesOf_each hv hsp hser) hset hcs hca hst roomT roomP topo pool roomD roomC drain lone hbc hcode hroom henv hkey hdk hkr hkm hseg hwalk

/-- **`once_in` where the contract of `segments::run` is only for calls with few shared reads** (`SegRunAtTight`): `execute_once` makes no other. -/
theorem once_in_tight [CallShape] {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpecDf rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunAtTight Stp rt tb off S0 S x program σ0 H0 m0)
    (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_in_tight_from (tp := false) hpl hs hl hsp hv hser (.of_stops hset) hcs hca hst roomT roomP topo pool roomD roomC drain lone hbc hcode hroom henv hkey hdk hkr hkm hseg hwalk

/-- **`execute_once` meets its contract in the published run's call of `cpu::prove`** from `m0`, for the run of the serial observation (`hser`), with
unwritten reads or without them, in the pages of that run or one more (`pagedReprExact`). `hs`: the start of the call; `hl`: the image that the executor reads; `hseg`, `hwalk`: the contracts of the two interpreters; `henv`: the lookup of the profile's
variable finds none, at the key `hkey`; `lone`, `hbc`: the C library's contracts, `hcode`: the placed code of the other callees. `hset`: `Stp` takes the stops inside a setup, for the setups' contracts
(`topo`, `pool`) allow such ends; `Cs`: the stops of the dispatch's claims. -/
theorem once_in_on [CallShape] {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpec rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : DfKept) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0)
    (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_in_tight hpl hs hl hsp hv hser (fun _ ↦ hset) hcs hca hst roomT roomP topo pool roomD roomC drain lone (.of_kept hdk hbc) hcode hroom henv hkey ⟨.of_kept hdk topo, .of_spec hdk pool⟩ hkr hkm hseg.tight hwalk

/-- **`once_in_on` for the C entry's program** (`shimRepr`). -/
theorem once_in {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpec rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : DfKept) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0)
    (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_in_on hpl hs hl hsp hv hser hset hcs hca hst roomT roomP topo pool roomD roomC drain lone hbc hcode hroom henv hkey hdk hkr hkm hseg hwalk

/-- **`once_in` with the flag at the calls that need it**: `bcmp` and the two setups return with the direction flag clear (`BcmpSpecDf`, `SetupsDf`, the parts of `LibDf`), in the place of `BcmpSpec` and `DfKept`. -/
theorem once_in_libDf {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpecDf rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0)
    (hwalk : ∀ R, WalkMemIn Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt
      (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_in_tight hpl hs hl hsp hv hser (fun _ ↦ hset) hcs hca hst roomT roomP topo pool roomD roomC drain lone hbc hcode hroom henv hkey hdk hkr hkm hseg.tight hwalk

end

end

#guard_axioms call_image
#guard_axioms SegRunAtOnce.tight
#guard_axioms once_in_tight_from
#guard_axioms once_in_tight_pages
#guard_axioms once_in_tight
#guard_axioms once_in
#guard_axioms once_in_libDf

end ProverX64V3Clmul.Execute.ExecOnce
