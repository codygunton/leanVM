module

public import ProverX64V3Clmul.Execute.ExtraPlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.CallLibOf
public import ProverX64V3Clmul.Execute.WalkMem.General
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Runtime.X64.RustAlloc
import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Reserve
import ProverX64V3Clmul.Execute.SegRun.Args.Spec
import ProverX64V3Clmul.Execute.SegRun.Own.Abort
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Callees
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsGrow
import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Extend
import ProverX64V3Clmul.Hints.OfLib
import ProverX64V3Clmul.Runtime.GrowOneAborts
import ProverX64V3Clmul.Runtime.HoleLib
import ProverAsm.Heavy

/-!
# `segments::run`'s contract at `execute_once`'s calls, from the runtime's contracts and the placed code (x86-64)

- `segRunCode`: the bodies that `segments::run` reaches, those of `ExtraPlaced` apart; `SegRunPlaced`: they are in the program;
- `joinLib_of_contracts`, `workerPlaced_of_codes`, `onceLibs_of_contracts`: all that `segments::run` takes of its callees at each call of `execute_once`;
- `segRun_once`: `SegRunAtOnce`, warm and cold; `segRun_once_tight`: `SegRunAtTight`. Its premises on the program are the runtime's contracts, the placement, the image's alignments and the stack.

`Sc` is a claim's stack: the claim's deepest path takes `S0 + 6128` of it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2 (A2Lib)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit walkFrame WalkMemSpecIn walkMemCode walkHintsCode walkFmtCode)
open ProverX64V3Clmul.Hints (ClosurePlaced gpowNewFrame)

@[expose] public section

/-- **The bodies that `segments::run` reaches**, itself and those of `extraCode` apart. -/
def segRunCode : List (List Directive) :=
  walkMemCode ++ Merge.mergeFnCodes ++ [ExecuteRunClosure0.code, SegmentsSegment.code, PredictionOwn.code, SegmentLink.code, SegmentOver.code, SegmentSpread.code,
    SegmentsEventGrowOne.code, SegmentsFixupGrowOne.code, HintsGPowGPow.code, TraceKrowPushMut.code]

/-- **They are in the program.** -/
def SegRunPlaced [Host] : Prop := ∀ b ∈ segRunCode, ∃ k, Placed b k

end

/-- A body is in one of the two lists. -/
local macro "code" : tactic => `(tactic| simp only [segRunCode, walkMemCode, walkHintsCode, walkFmtCode, Merge.mergeFnCodes, extraCode, DropGlue.RunVec2.oCode,
  DropGlue.RowSet.rsCode, DropGlue.Seg.sCode, List.mem_append, List.mem_cons, true_or, or_true])

public section

variable [Host] {rt : Runtime} {S0 Sw S Sc off : Nat} {tb cell : BitVec 64} {c : Ctx}

theorem SegRunPlaced.walk (h : SegRunPlaced) : ∀ b ∈ walkMemCode, ∃ k, Placed b k := fun b hb ↦ h b (List.mem_append_left _ (List.mem_append_left _ hb))

theorem SegRunPlaced.merge (h : SegRunPlaced) : Merge.MergePlaced := .of_codes fun b hb ↦ h b (List.mem_append_left _ (List.mem_append_right _ hb))

/-- The g-power table's functions. -/
theorem SegRunPlaced.closure (h : SegRunPlaced) : ClosurePlaced := by constructor <;> exact h _ (by code)

/-- **`finish`'s bodies.** -/
theorem SegRunPlaced.finish (h : SegRunPlaced) (hx : ExtraPlaced) : FinishPlaced :=
  ⟨hx _ (by code), hx _ (by code), hx _ (by code), hx _ (by code), hx _ (by code), hx _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code)⟩

/-- **The bodies of a claim's callees.** `hal`: the alignment of `place_value`'s constant. -/
theorem workerPlaced_of_codes (h : SegRunPlaced) (hx : ExtraPlaced) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0) : Prep.WorkerPlaced where
  walk := h _ (by code)
  rowSet := h _ (by code)
  args := h _ (by code)
  argsRehash := h _ (by code)
  own := h _ (by code)
  outDrop := h _ (by code)
  segDrop := h _ (by code)
  callees :=
    { errNew := h _ (by code)
      over := h _ (by code)
      overRehash := hx _ (by code)
      spread := h _ (by code)
      cacheInsert := hx _ (by code)
      cacheRehash := hx _ (by code)
      find := h _ (by code)
      readK := hx _ (by code)
      link := h _ (by code)
      linksRehash := h _ (by code)
      heapBase := hx _ (by code)
      pop := h _ (by code)
      alloc := h _ (by code)
      inv := h _ (by code)
      frobenius := h _ (by code)
      finishGrow := h _ (by code)
      pend := hx _ (by code)
      event := h _ (by code)
      fixup := h _ (by code)
      chunks := h _ (by code)
      lanes := h _ (by code)
      u32 := h _ (by code)
      format := ⟨h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code),
        h _ (by code), h _ (by code), h _ (by code)⟩
      keccak := ⟨h _ (by code), h _ (by code), h _ (by code), h _ (by code), h _ (by code)⟩
      align := hal }
  dlog := { h.closure with dlog := h _ (by code), init := h _ (by code) }

/-- **`GPow::new`** as the launch calls it. -/
theorem gpowNew_of_lib (hL : LibSpecs c.rt S0) (h : SegRunPlaced) (hS : S0 + 3344 ≤ c.S) :
    Prep.GPowNewSpecA c.rt (c.S + walkFrame - gpowNewFrame) := fun σ ↦ by
  have hf : gpowNewFrame ≤ 2688 := by decide
  exact Hints.gpowNew_of_lib h.closure hL (by show _ ≤ c.S + 2688 - gpowNewFrame; omega) (by show _ ≤ c.S + 2688 - gpowNewFrame; omega) σ

theorem gpowNew_of_contracts (hRC : RuntimeContracts c.rt S0 Sw tb cell off) (h : SegRunPlaced) (hS : S0 + 3344 ≤ c.S) : Prep.GPowNewSpecA c.rt (c.S + walkFrame - gpowNewFrame) := gpowNew_of_lib (.of_contracts hRC) h hS

/-- **The callees of the checked iterations** (1123 to 1873). -/
theorem a2Lib_of_lib (hl : LoneLib (c.rt.withBudget S0) tb) (h : SegRunPlaced) (hS : S0 + 3344 ≤ c.S) : A2Lib c := by
  obtain ⟨_, hown⟩ := h PredictionOwn.code (by code)
  obtain ⟨_, hargs⟩ := h PredictionArgs.code (by code)
  obtain ⟨_, hseeds⟩ := h ExecuteCellClosure0.code (by code)
  obtain ⟨_, hfc⟩ := h Std.AllocGlobal.code (by code)
  obtain ⟨_, hra⟩ := h Isa.RustcRustAlloc.code (by code)
  obtain ⟨_, hcell⟩ := h ExecuteCellGrowOne.code (by code)
  obtain ⟨_, hfg⟩ := h Runtime.FinishGrowCore.code (by code)
  have hL : LibSpecs c.rt S0 := .of_lone hl
  have hdf : BcmpSpecDf S0 := hl.mem.cmp
  have hma := hL.malloc
  have hca := hL.calloc
  have hre := hL.realloc
  have hpm : PosixMemalignSpec c.rt S0 := hl.memalign
  refine ⟨?_, ?_, hdf.up ?_, RustAlloc.rust_alloc_spec hra (hma.up ?_) hpm ?_, hca.up ?_, ProverX64V3Clmul.Runtime.cell_abort hcell hfg hma hre ?_,
    WalkMem.memExtendHole_of_holed fun H hH ↦ ?_⟩
  · exact SegRun.Args.args_spec hargs (SegRun.Args.Seeds.seedsReserve_spec (rt := c.rt.withBudget S0) hseeds hfc hl (by
      show S0 + 176 ≤ c.S + 2688 - 224
      omega))
  · exact fun σ p hc hd ↦ SegRun.Own.own_of_lib hown hL (by show S0 ≤ c.S + 2688 - 128; omega) σ p hc hd
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨Sx, e⟩ : ∃ Sx, c.S + walkFrame = Sx + ProverX64V3Clmul.Hints.extendFrame := ⟨c.S + walkFrame - 112, by show c.S + 2688 = c.S + 2688 - 112 + 112; omega⟩
    have hx : c.S + 2688 = Sx + 112 := e
    rw [e]
    exact WalkMem.E2.Callee.memExtend_abort (Hints.extend_of_lib h.closure (hL.holed hH) (by omega) (by omega))

/-- **What the serial part of a pass takes of its callees.** -/
theorem joinLib_of_lib (L : Lib c) (hl : LoneLib (c.rt.withBudget S0) tb) (h : SegRunPlaced) (hx : ExtraPlaced) (hS : S0 + 3344 ≤ c.S) :
    JoinLib c := by
  obtain ⟨_, hr⟩ := h Runtime.ReserveCore.code (by code)
  obtain ⟨_, hf⟩ := h Runtime.FinishGrowCore.code (by code)
  obtain ⟨_, hi⟩ := h Field.F64Inv.code (by code)
  obtain ⟨_, hfr⟩ := h Field.Gf264Frobenius.code (by code)
  obtain ⟨_, hg⟩ := hx Bus.LeafSourceGrowOne.code (by code)
  have hL : LibSpecs c.rt S0 := .of_lone hl
  exact ⟨L, a2Lib_of_lib hl h hS, reserveAbort_of hr hf hL.malloc hL.realloc (by omega),
    Pred.args_grow_one hg (FinishGrow.fg_spec hf hL.malloc hL.realloc (Nat.le_refl _)) (by omega), Pred.inv_callee hi hfr⟩

/-- The same from the runtime's contracts. -/
theorem joinLib_of_contracts (L : Lib c) (hRC : RuntimeContracts c.rt S0 Sw tb cell off) (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : BcmpSpecDf S0) (hS : S0 + 3344 ≤ c.S) :
    JoinLib c := joinLib_of_lib L (loneLib_of_contracts hRC hdf) h hx hS

/-- **What `segments::run` takes of its callees at each call of `execute_once`**, for the kits that satisfy `A`. `hRC`: the runtime's contracts at the dispatcher's thread pointer `tb`; `h`, `hx`: the
placed code; `hal`, `hal'`, `htab`: the alignment of the constant pools and of `TABLE` in the image; `h1` to `h3`: the stack. -/
theorem onceLibs_of_contracts_at (A : MemWalkKit → Prop) {σs : RtState} {ms : MachineData} {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (hRC : RuntimeContracts rt S0 Sw tb cell off) (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (htab : (addrOf Hints.tableLabel).toNat % 8 = 0)
    (h1 : S0 + 6128 ≤ Sc) (h2 : Sc + workerFrame ≤ Sw) (h3 : Sc + workerFrame + drainFrame + 232 ≤ S + walkFrame) :
    OnceLibsAt A rt S cell off (Sc + workerFrame) Sc σs ms KE := by
  intro R H e _ a1 a2 a3 a4 a5 hp hE
  have ht : e.σ0.tls 0 = tb := hE.ready.elim fun _ K ↦ BitVec.add_left_inj _ |>.mp (K.ready.st.cellEq.symm.trans hRC.1.2.1)
  subst a4 a5 ht
  have hS : S0 + 3344 ≤ e.S := by
    have h3 : Sc + 2096 + 128 + 232 ≤ e.S + 2688 := h3
    omega
  have hks : ∀ q, e.KSreads q → e.K.reads q := fun q hq ↦ by
    rw [a1]
    rwa [a2] at hq
  have U := contracts_up hRC.1 (show S0 ≤ e.S + walkFrame by omega)
  have J : JoinLib e := joinLib_of_contracts {
    placed := hp
    pre := hE.pre.entry
    layout := hE.layout
    kit := .of_reads fun q hq ↦ .inr (.inl (hks q hq))
    align := hal
    malloc := U.2.2.2.2.1
    free := U.2.2.2.2.2.2.2.2.1 } hRC h hx hdf.bcmp hS
  have W : WalkMemSpecIn e.K e.rt e.S := WalkMem.walkMem_placed (fns := walkMemCode.map fun b ↦ ("", b)) hRC hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact h.walk b hb) hS
  exact ⟨.of_contracts hp J W hRC h.merge (h.finish hx) (h _ (by code)) hdf.bcmp (by omega) (by omega) h2 (by unfold workerFrame; omega) h3 rfl hE.fit hE.roOff hE.reads,
    .of_contracts hRC hdf.pool rfl (h _ (by code)) htab J.counts.own (gpowNew_of_contracts hRC h hS) (workerPlaced_of_codes h hx hal') h1 h2 h3 hE.env⟩

/-- **What `segments::run` takes of its callees at each call of `execute_once`.** `hRC`: the runtime's contracts at the dispatcher's thread pointer `tb`; `h`, `hx`: the
placed code; `hal`, `hal'`, `htab`: the alignment of the constant pools and of `TABLE` in the image; `h1` to `h3`: the stack. -/
theorem onceLibs_of_contracts {σs : RtState} {ms : MachineData} {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (hRC : RuntimeContracts rt S0 Sw tb cell off) (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (htab : (addrOf Hints.tableLabel).toNat % 8 = 0)
    (h1 : S0 + 6128 ≤ Sc) (h2 : Sc + workerFrame ≤ Sw) (h3 : Sc + workerFrame + drainFrame + 232 ≤ S + walkFrame) :
    OnceLibs rt S cell off (Sc + workerFrame) Sc σs ms KE :=
  fun R H e a1 ↦ onceLibs_of_contracts_at FixedKit hRC h hx hdf hal hal' htab h1 h2 h3 R H e ⟨R, a1⟩ (by rw [a1]; rfl)

/-- **`segRun_once` for each stop set `J`** of the claims (`hT`). -/
theorem segRun_once_at [CallShape] {J Stp : MachineState → Prop} {S1 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {σ0 : RtState}
    {H0 : BitVec 64 → Prop} {m0 : MachineData} (hRC : RuntimeContracts rt S0 Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hp : Placed SegmentsRun.code k)
    (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off) (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0)
    (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (htab : (addrOf Hints.tableLabel).toNat % 8 = 0) (h1 : S0 + 6128 ≤ Sc)
    (h2 : Sc + workerFrame ≤ Sw) (h3 : Sc + workerFrame + drainFrame + 232 ≤ S + walkFrame) (hv : ProverAsm.Statement.ValidInput x)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hJ : ClaimStops J Stp)
    (hT : PlanStops J Stp rt off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (ExecOnce.seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) (j2 : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp rt tb off) :
    ExecOnce.SegRunAtOnce Stp rt tb off S1 S x program σ0 H0 m0 :=
  segRun_of_libs_at (KE := fun _ _ _ _ ↦ True) hp hal (by omega) hv hsp hJ hT j2 (show S0 ≤ S by
    have h3 : Sc + 2096 + 128 + 232 ≤ S + 2688 := h3
    omega) hRC.1 (onceLibs_of_contracts hRC h hx hdf hal hal' htab h1 h2 h3)

/-- **`segRun_once_at` for the calls with few shared reads** (`SegRunAtTight`). -/
theorem segRun_once_tight [CallShape] {J Stp : MachineState → Prop} {S1 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {σ0 : RtState}
    {H0 : BitVec 64 → Prop} {m0 : MachineData} (hRC : RuntimeContracts rt S0 Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hp : Placed SegmentsRun.code k)
    (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off) (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0)
    (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (htab : (addrOf Hints.tableLabel).toNat % 8 = 0) (h1 : S0 + 6128 ≤ Sc)
    (h2 : Sc + workerFrame ≤ Sw) (h3 : Sc + workerFrame + drainFrame + 232 ≤ S + walkFrame) (hv : ProverAsm.Statement.ValidInput x)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hJ : ClaimStops J Stp)
    (hT : KitStops FewKit J Stp rt off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (ExecOnce.seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) (j2 : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp rt tb off) :
    ExecOnce.SegRunAtTight Stp rt tb off S1 S x program σ0 H0 m0 :=
  segRun_of_libs_tight (KE := fun _ _ _ _ ↦ True) hp hal (by omega) hv hsp hJ hT j2 (show S0 ≤ S by
    have h3 : Sc + 2096 + 128 + 232 ≤ S + 2688 := h3
    omega) hRC.1 (onceLibs_of_contracts_at _ hRC h hx hdf hal hal' htab h1 h2 h3)

/-- **`segments::run`'s contract at `execute_once`'s calls**, with a pool, or with none and a dispatch that sets it up. `hv`, `hsp`: the run's input and program;
`j1`, `j2`: the stops of a dispatch and of the pool's setup are the caller's. -/
theorem segRun_once [CallShape] {Stp : MachineState → Prop} {S1 k : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {σ0 : RtState}
    {H0 : BitVec 64 → Prop} {m0 : MachineData} (hRC : RuntimeContracts rt S0 Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hp : Placed SegmentsRun.code k)
    (h : SegRunPlaced) (hx : ExtraPlaced) (hdf : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off) (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0)
    (hal' : (addrOf ".LCPI195_0").toNat % 32 = 0) (htab : (addrOf Hints.tableLabel).toNat % 8 = 0) (h1 : S0 + 6128 ≤ Sc)
    (h2 : Sc + workerFrame ≤ Sw) (h3 : Sc + workerFrame + drainFrame + 232 ≤ S + walkFrame) (hv : ProverAsm.Statement.ValidInput x)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (j1 : ∀ st, Prep.JoinStop st → Stp st) (j2 : DispKit.SetupStops Stp rt tb off) :
    ExecOnce.SegRunAtOnce Stp rt tb off S1 S x program σ0 H0 m0 :=
  segRun_once_at hRC hp h hx hdf hal hal' htab h1 h2 h3 hv hsp (.wide j1) (.wide j1) fun _ ↦ j2.poolEnds

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceLibs_of_contracts
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.onceLibs_of_contracts_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_once_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_once_tight
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_once
