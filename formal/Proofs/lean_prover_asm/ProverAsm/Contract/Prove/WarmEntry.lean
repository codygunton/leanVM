module

public import ProverAsm.Contract.Prove.WarmReads
import ProverAsm.Heavy

/-!
# The build's start at directive 118, from the entry of `prove_execution`

`At118At.start`: with a pool that is set up at the entry, or with none, the state at 118 is a start of the build
(`WarmStartAt`) at the run's arguments. The stages of `BuildEnds.lean` go on from there.

**Open.** On the entry: the held set (`WarmBaseAt`), the pool's places (`PoolPlaced`, `PoolPlaces`) and `TablesBuilt`;
that the call's stack is off the live blocks (`hstk`); `LayoutPre` and `BuildCaller`. On the run: `RunKnownAt`. On the
linked file: `BuildLink`, and the path error's address that is not `0`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF HeadRepr LayoutPre headPre_of headRepr_run)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

variable {cold : Option Nat}
variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sx T n unit cap off : Nat}
  {σ σ1 : RtState} {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches}
  {me mx d m1 : MachineData} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {ρ : Nat} {q : BitVec 64} {H : HoldSet}

section
variable {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)}
  {ks : ProverAsm.Model.Orch.Blocks}

/-- **A byte of data memory at the entry**, none of the runtime's, in no live block and off the call's stack, is so at
118. -/
theorem At118At.kept_off [CallShape] (h1 : At118At cold rt H me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre H callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hm : (mx.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ scratchRet mx (S + hF.P + 8) q) :
    (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ((∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) → ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 q) := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of hX h.1
  have e1 : d.dmem.get? q = mx.dmem.get? q := h1.head.same q fun hx ↦
    hs (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hx))
  have hd : (d.dmem.get? q).isSome := by rw [e1]; exact hm
  obtain ⟨bs, ⟨-, -, -, hkept, -⟩, hgift, -, -, -, -, -, hfresh, hleft, -⟩ := h1.layout
  refine ⟨hkept q ho hd, fun hx ↦ (hgift q hx).elim ho (ProverAsm.Runtime.not_none_of_some hd), fun hl b hb hx ↦ ?_⟩
  rcases hleft.live b hb with hb | hb
  · exact hl b hb hx
  · obtain ⟨i, hi, rfl⟩ := range_offset hx
    rcases ((hfresh b hb).1.2.2 i hi).1 with h | h | h
    · exact ho h
    · exact ProverAsm.Runtime.not_none_of_some hd h
    · exact h

end

omit [Host] in
/-- The frame's region is the stack below the frame, and the frame. -/
theorem frameRegion_cases [Kraken.Labels] {m : MachineData} (h : InRange (frameRegion S m).1 (frameRegion S m).2 q) :
    scratch m S q ∨ Fragment.InFrag m 2888 q := by
  obtain ⟨i, hi, rfl⟩ := range_offset h
  unfold frameRegion at hi ⊢
  dsimp only at hi ⊢
  by_cases hs : i < S
  · exact .inl (inRange_offset hs)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
    right
    rw [← ProverAsm.Runtime.add_ofNat_add, BitVec.sub_add_cancel]
    exact rsp_frag (inRange_offset (by omega))

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **The pool's places where the warm set is held**, at a later state. -/
theorem PoolPlaced.of_held (W : WarmBaseAt cold σ mx tb off n unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ T pool wp cell sc mx.dmem) (h : ProverAsm.Runtime.Held Hw σ1 m1.dmem)
    (hB : gPowBlocks m1.dmem = gPowBlocks mx.dmem) : PoolPlaced σ1 T pool wp cell sc m1.dmem where
  scratch q hq := P.scratch q (shared_held W h hq).2
  starts hT := by
    have := P.starts hT
    unfold StartApart StartMem at this ⊢
    rwa [show σ1.thr = σ.thr from h.threads.2]
  tables := P.tables
  buffers q hq := by
    rw [hB] at hq
    exact ⟨fun hx ↦ (P.buffers q hq).1 (shared_held W h hx).2, (P.buffers q hq).2⟩

variable {Block : Type} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {ks : ProverAsm.Model.Orch.Blocks} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {a : BuildArgs} {bs : List HeapBlock}

/-- The regions of the arguments are in the build's list. -/
theorem argRegions_sub {r : BitVec 64 × Nat} (hr : r ∈ argRegions a m1) : r ∈ startRs a tb m1 := by
  unfold argRegions at hr
  unfold startRs
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
    · exact List.mem_append_right _ hr

/-- The layout's blocks at 118 are the new ones. -/
theorem layout_blocks118
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hlay : a.layout = proveLayoutOfLoc.layoutRs d) :
    layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) = bs := by
  rw [hlay]
  exact ((C.layout.layout m1.dmem fun _ _ ↦ rfl).2).symm

/-- A new block is a region that the build may speak of. -/
theorem StartFacts.news_in
    (F : StartFacts cold rt σ σ σ1 mx mx m1 tb off n unit R buf cap T pool wp cell sc (S + hF.P + 8) (S + 8) a)
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    {b : BitVec 64 × Nat} (hb : b ∈ bs) : RegIn (S + 8) σ1 T pool wp cell sc m1 b :=
  F.caller_in (C.rt1.2.1.2.2 b (C.news b hb).1).2.2.2.2.1 (C.news b hb).2.2.1 (C.news b hb).2.2.2

/-- The caller's regions are ones that the build may speak of. -/
theorem StartFacts.callers_in
    (F : StartFacts cold rt σ σ σ1 mx mx m1 tb off n unit R buf cap T pool wp cell sc (S + hF.P + 8) (S + 8) a)
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hlay : a.layout = proveLayoutOfLoc.layoutRs d) :
    ∀ r ∈ callerRegions a m1, RegIn (S + 8) σ1 T pool wp cell sc m1 r := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · exact F.startRs_in (argRegions_sub hr)
  · rw [layout_blocks118 C hlay] at hr
    exact F.news_in C hr

/-- The stack below the frame and the frame are the call's stack. -/
theorem StartFacts.stack_in
    (F : StartFacts cold rt σ σ σ1 mx mx m1 tb off n unit R buf cap T pool wp cell sc (S + hF.P + 8) (S + 8) a)
    (hq : InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2 q) : scratchRet mx (S + hF.P + 8) q :=
  F.args.stack q (frameRegion_cases hq)

/-- The stack is off the live blocks. -/
theorem StartFacts.stack_live
    (F : StartFacts cold rt σ σ σ1 mx mx m1 tb off n unit R buf cap T pool wp cell sc (S + hF.P + 8) (S + 8) a)
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q) {b : BitVec 64 × Nat}
    (hb : b ∈ σ1.live) : Apart b.1 b.2 (rspOf m1 - BitVec.ofNat 64 (S + 8)) (S + 8 + 8) := by
  have hm := C.rt1.2.1.2.2 b hb
  have h0 := F.args.rt.1.1
  have h2 := F.args.rt.1.2.1
  refine Fragment.apart_of_disjoint hm.2.2.2.2.1 (Nat.succ_pos _) hm.2.1 ?_ fun q hq hx ↦ ?_
  · unfold NoWrap
    rw [Fragment.sub_toNat h0]
    omega
  · rcases C.layout.live b hb with hb | hb
    · exact (F.off_stack (hstk b hb q hq)).1 hx
    · exact (F.news_in C hb).1.stack q hq hx

/-- The scratches are off the stack and the caller's regions. -/
theorem StartFacts.scratch_off
    (F : StartFacts cold rt σ σ σ1 mx mx m1 tb off n unit R buf cap T pool wp cell sc (S + hF.P + 8) (S + 8) a)
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hlay : a.layout = proveLayoutOfLoc.layoutRs d) :
    ScratchPre T sc (frameRegion (S + 8) m1 :: callerRegions a m1) := fun q hq ⟨r, hr, hx⟩ ↦ by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact F.entry.stack q (regions_held F.warm hq) (F.stack_in hx)
  · exact (F.callers_in C hlay r hr).1.scratch q hx hq

/-- The pool's memory is off the stack and the caller's regions. -/
theorem StartFacts.pool_off
    (F : StartFacts cold rt σ σ σ1 mx mx m1 tb off n unit R buf cap T pool wp cell sc (S + hF.P + 8) (S + 8) a)
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (hlay : a.layout = proveLayoutOfLoc.layoutRs d) :
    BlocksOffPool σ1 pool wp T sc.tbs m1.dmem (frameRegion (S + 8) m1 :: callerRegions a m1) := fun r hr q hq hx ↦ by
  have hs : Shared σ1 T pool wp cell sc m1.dmem q := by
    rcases hx with hx | ⟨hT, hx | ⟨i, -, hi, hx⟩⟩
    · exact .inl (.inl hx)
    · exact .inr (.inr ⟨hT, hx⟩)
    · exact .inr (.inl ⟨i, hi, .inr hx⟩)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact F.entry.stack q (shared_held F.warm F.held hs).1 (F.stack_in hq)
  · exact (F.callers_in C hlay r hr).1.shared q hq hs

/-- A byte of the image is off the call's stack. -/
theorem image_stack (W : WarmBaseAt cold σ mx tb off n unit R buf cap T pool wp cell sc) (hn : n = S + hF.P + 8) :
    ∀ r ∈ imageList tb, Mapped mx.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧
      (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ scratchRet mx (S + hF.P + 8) q := fun r hr ↦ by
  obtain ⟨h1, h2⟩ : Mapped mx.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap mx q :=
    (List.mem_append.mp hr).elim (W.image.held.held r) (W.image.held.cells r)
  exact ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2.1, fun hx ↦ (h2 q hq).2.2 (.inr (.inr (.inr (hn ▸ hx))))⟩⟩

/-- **The state at 118 is a start of the build**, with a pool that is ready or with none, at arguments `a` of the run.
`hstk`: the stack that the call may use is off
the blocks that are live at the entry. -/
theorem At118At.start_of [CallShape]
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (C : CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs)
    (A : ArgsOfRun prog img steps mx d m1 bl (ebl ++ kbl) bs a)
    (hI : BuildIn rt Hw (S + hF.P + 8) (S + 8) mx σ1 m1 a) :
    WarmStartAt cold rt (S + 8) σ1 tb off prog img steps a T pool wp sc m1 := by
  have hX := headRepr_run Block
  have hla : LiveApart σ mx.dmem := h.1.1.1.2.2.1
  have F : StartFacts cold rt σ σ σ1 mx mx m1 tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc _ (S + 8) a :=
    ⟨W, P, hla, hT, hb, hc, h.2.1, h1.warm, h1.held, hI, by omega⟩
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by rw [← W.tbs]; exact W.poolReady.cellEq
  subst hcell
  have hbs := layout_blocks118 C A.layout
  have himg := image_stack W rfl
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = mx.dmem.get? q := fun hT q hq ↦
    h1.held.same q (.inr (.inr ⟨_, (W.poolReady.live hT).2.1, .inl ⟨hT, .inr (.inl rfl)⟩, hq⟩))
  refine {
    rows := A.rows.1
    counters := A.rows.2.2
    layout := A.rows.2.1
    admitted := by rw [A.layout]; exact C.mu
    args := hI.atStart
    liveIn := hI.liveIn
    eight := by omega
    frame := {
      low := hI.low
      top := hI.top
      map := fun i hi ↦ (hI.frame _ (rsp_frag (inRange_offset hi))).1
      own := fun i hi ↦ (hI.frame _ (inRange_offset hi)).2.1
      got := fun l hl i hi hin ↦ (hI.frame _ hin).2.2 l hl i hi (inRange_self (by decide))
      live := hI.offLive }
    stackOffLive := fun b hb ↦ F.stack_live C hstk hb
    align := hI.align
    df := hI.df
    runtime := hI.rt
    link := W.image.imageLink hpath
    buildLink := hc
    file := F.file118
    loader := W.image.loader.of_same fun r hr q hq ↦ F.start.image.same q ⟨r, hr, hq⟩
    image := fun r hr ↦ ?_
    imageOffFrame := fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ ?_
    hole := h1.warm.hole
    tables := h1.warm.tables
    built := F.built118
    tablesOff := fun q hq ⟨r, hr, hx⟩ ↦ ?_
    owned := fun b hb ↦ ?_
    layoutOffTaken := ?_
    regions := ⟨fun r hr ↦ ?_, hI.apart⟩
    frameOff := fun q hq ⟨r, hr, hx⟩ ↦ F.frame_apart q hq ⟨r, List.mem_append_left _ (argRegions_sub hr), hx⟩
    readsOff := h1.reads_image W hX h
    tbs := W.tbs
    offEq := W.offEq
    ready := h1.warm.ready
    places := fun hT ↦ (hpl hT).of_mem ⟨h1.held.threads.1, h1.held.threads.2⟩ fun q hq ↦
      (ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp hq
    placed := P.of_held W h1.held F.buffers.1
    inTask := h1.warm.inTask
    scratchOff := F.scratch_off C A.layout
    offPool := F.pool_off C A.layout
    tlsOffImage := W.cells
    thread := fun hT h0 ↦ by
      obtain rfl := W.poolReady.two hT
      exact At118At.thread_off W h1 hX h hT h0 }
  · -- the image
    obtain ⟨hm, ho⟩ := himg r hr
    have key := fun q (hq : InRange r.1 r.2 q) ↦
      h1.kept_off hX h (BarFix.mapped hm hq) (ho q hq).1 (ho q hq).2.2
    exact ⟨fun i hi ↦ (key _ (inRange_offset hi)).1, fun q hq ↦ ⟨(key q hq).2.1, (key q hq).2.2 (ho q hq).2.1⟩⟩
  · obtain rfl := List.mem_singleton.mp hr'
    exact ((himg r hr).2 q hq).2.2 (F.stack_in hx)
  · rcases List.mem_append.mp hr with hr | hr
    · exact (F.startRs_not (argRegions_sub hr) hx).2.2 hq
    · rw [A.layout] at hr
      exact h1.layout_old (h1.tables_live hT h) q ⟨r, hr, hx⟩ hq
  · rcases List.mem_append.mp hb with hb | hb
    · exact hI.live b hb
    · rw [hbs] at hb
      exact (C.news b hb).1
  · rw [A.layout]
    exact h1.layout_old fun b hb ↦
      (C.old b (List.mem_append_right _ (A.perm.subset (List.mem_append_left _ hb)))).1
  · have hr := (F.startRs_in (argRegions_sub hr)).1
    exact ⟨hr.offStack hI.rt.1, fun i hi ↦ hr.own _ (inRange_offset hi), hr.got⟩

/-- **The state at 118 is a start of the build**, at arguments of the run that hold the steps' lanes. The last three
facts
are for the build's end: which arguments these are, the layout, and that the trace's blocks were live at the entry. -/
theorem At118At.start [CallShape]
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1) :
    ∃ a, WarmStartAt cold rt (S + 8) σ1 tb off prog img steps a T pool wp sc m1 ∧ a.LanesHeld ∧
      (∃ g buf cap L inputs, a = argsOf e g program ks buf cap L inputs) ∧ a.layout = proveLayoutOfLoc.layoutRs d ∧
      ∀ b ∈ traceBlocks m1.dmem (Statement.Commit.off (proveBuildLoc.exec m1) 56), b ∈ σ.live :=
  let ⟨a, _, C, A, _, hI, hh, hs⟩ := runIn_of_at118 h1 h hL hC hrun
  ⟨a, h1.start_of W P hpl hT hb hc hpath h hstk C A hI, hh, hs, A.layout, fun b hb ↦
    (C.old b (List.mem_append_right _ (A.perm.subset (List.mem_append_right _ hb)))).1⟩

end

#guard_axioms At118At.start

end ProverAsm.Contract.Prove.EntryImage
