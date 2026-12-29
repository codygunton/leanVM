module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Regions
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Keep

/-!
# `walk::<Segment>`'s prologue: the objects at the loop's head (x86-64)

`Opened.held_leaf`: `Held` of the entry's state (`Opened.s`) in a memory `d` that differs from the
entry's only on its stack and the run (`EOff`), kept mapped, given what the prologue writes there:
`fp`, `next_free` and the step count in the frame, the rows' tables moved to the frame, the run's
placeholders, and the plan in its layout.

Each of `Held`'s apartness facts is the entry's kinds' (`Entry/Regions.lean`): the frame and the
callees' stack lie on the entry's stack, the objects and blocks off it, the read-only data (the
constants, the jump tables, the static empty group, the sites) off both and off what the walk writes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.LoopEntry (Kind apart_of_sep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem (PlanAt)

public section

/-! ## The read-only data -/

section
variable [Kraken.Labels]

/-- **A byte the segment's calls read only** lies in the walk's read-only data (`walkConsts`). -/
theorem roByte_walkConsts {p : BitVec 64} (hp : SegWalk.RoByte p) :
    ∃ r ∈ walkConsts, InRange r.1 r.2 p := by
  have hL : ∀ {r : Region}, r ∈ lookupLabels.map (fun l ↦ (addrOf l, 16)) ++
      [(addrOf Field.Inv.frobLabel, 6144), (addrOf vtableLabel + 32#64, 8), (errnoSlot, 8)] → r ∈ walkConsts :=
    fun h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have hP : ∀ {r : Region}, r ∈ SegWalk.segPoolRegions → r ∈ walkConsts :=
    fun h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  rcases hp with (⟨l, hl, hin⟩ | hin | hin) | hin | ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩
  · exact ⟨_, hL (List.mem_append_left _ (List.mem_map_of_mem hl)), hin⟩
  · exact ⟨_, hL (List.mem_append_right _ List.mem_cons_self), hin⟩
  · exact ⟨_, hL (r := (errnoSlot, 8)) (List.mem_append_right _ (by simp)), hin⟩
  · exact ⟨_, hL (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), hin⟩
  · exact ⟨r, hP (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩
  · exact ⟨r, hP (List.mem_append_left _ (List.mem_append_right _ hr)), hin⟩
  · exact ⟨r, hP (List.mem_append_right _ hr), hin⟩

theorem emptyGroup_walkConsts : ((addrOf emptyGroupLabel, 16) : Region) ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

theorem segJtRegions_pos : ∀ r ∈ segJtRegions, 0 < r.2 := by
  intro r hr
  simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show 0 < 4 * (segJtTargets 0).length; decide
  · show 0 < 4 * (segJtTargets 1).length; decide

end

/-! ## The entry's facts, by kind -/

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)

local notation "cE" => E.c rt stop

include P hS in
/-- **The callees' stack is on the entry's.** -/
theorem Opened.callee_scratch {p : BitVec 64}
    (hp : InRange ((cE).R - BitVec.ofNat 64 ((cE).hS + 8)) ((cE).hS + 16) p) : scratchRet m S p :=
  LoopEntry.callee_scratch (F := walkFrame) (pre_stackN P).1 (pre_stackN P).2 hS hp

include P hS in
theorem Opened.callee_noWrap :
    NoWrap ((cE).R - BitVec.ofNat 64 ((cE).hS + 8)) ((cE).hS + 16) :=
  LoopEntry.callee_noWrap (F := walkFrame) (pre_stackN P).1 (pre_stackN P).2 hS

/-- The callees' stack, as `Held.stack` writes it. -/
theorem Opened.callee_eq :
    (cE).R - 8#64 - BitVec.ofNat 64 (cE).hS = (cE).R - BitVec.ofNat 64 ((cE).hS + 8) := by
  rw [BitVec.sub_sub, Nat.add_comm, BitVec.ofNat_add]

include P hS in
/-- **A range off the entry's stack is apart from the frame.** -/
theorem Opened.apart_frame {a : BitVec 64} {k : Nat} (hnw : NoWrap a k) (hk : 0 < k)
    (h : ∀ q, InRange a k q → ¬ scratchRet m S q) : Apart a k (frameReg (cE).R).1 (frameReg (cE).R).2 :=
  apart_of_sep hnw (E.frame_noWrap P hS) hk (by show 0 < frameRegBytes; decide) h
    fun q hq hn ↦ hn (E.frame_scratch P hS hq)

include P hS in
/-- **A range off the entry's stack is apart from the callees' stack.** -/
theorem Opened.apart_callee {a : BitVec 64} {k : Nat} (hnw : NoWrap a k) (hk : 0 < k)
    (h : ∀ q, InRange a k q → ¬ scratchRet m S q) :
    Apart a k ((cE).R - 8#64 - BitVec.ofNat 64 (cE).hS) ((cE).hS + 16) := by
  rw [E.callee_eq]
  exact apart_of_sep hnw (E.callee_noWrap P hS) hk (by omega) h
    fun q hq hn ↦ hn (E.callee_scratch P hS hq)

include P in
/-- **The objects but the run are apart from it.** -/
theorem Opened.run_apart {r : Region}
    (hr : r ∈ (reg m .rdx, segBytes) :: E.h.blocks ∨ r = (reg m .rdi, walkResBytes) ∨
      r = (reg m .r8, 24) ∨ r ∈ E.s.blocks) :
    Apart r.1 r.2 (reg m .rcx) runBytes := by
  have hd := E.objL_disj P
  unfold Opened.objL at hd
  obtain ⟨hAB, -, hABC⟩ := LoopEntry.disjoint_append_iff.1 hd
  obtain ⟨-, hB, hAx⟩ := LoopEntry.disjoint_append_iff.1 hAB
  have hrun : ((reg m .rcx, runBytes) : Region) ∈
      [(reg m .rdi, walkResBytes), (reg m .rcx, runBytes), (reg m .r8, 24)] := by simp
  rcases hr with hr | rfl | rfl | hr
  · exact hAx r hr _ hrun
  · exact List.rel_of_pairwise_cons hB.2 List.mem_cons_self
  · exact LoopEntry.apart_comm (List.rel_of_pairwise_cons hB.2.of_cons List.mem_cons_self)
  · exact LoopEntry.apart_comm (hABC _ (List.mem_append_right _ hrun) r hr)

omit [Kraken.Labels] in
/-- What the walk writes includes the run. -/
theorem run_walkW {q : BitVec 64} (hq : InRange (reg m .rcx) runBytes q) :
    WalkW m bl x.2.2.1 pg n q :=
  .inl ⟨(reg m .rcx, runBytes), by simp, hq⟩

omit [Kraken.Labels] in
/-- An object's byte is what the walk writes. -/
theorem objByte_walkW {q : BitVec 64} (hq : objByte m bl q) : WalkW m bl x.2.2.1 pg n q := .inl hq

omit [Kraken.Labels] in
/-- A page's byte is what the walk reads besides. -/
theorem pageByte_walkT {q : BitVec 64} (hq : pageByte pg pgt n q) :
    WalkT m bl x.2.2.1 pg pgt n q := .inr hq

omit [Kraken.Labels] in
/-- **Off the entry's stack and what the walk writes**: off what the prologue writes. -/
theorem eoff_of {q : BitVec 64} (hs : ¬ scratchRet m S q) (hw : ¬ WalkW m bl x.2.2.1 pg n q) :
    EOff m S q :=
  ⟨hs, fun hr ↦ hw (run_walkW hr)⟩

include P in
/-- **A byte of an object but the run**: off what the prologue writes. -/
theorem Opened.obj_eoff {r : Region}
    (hr : r ∈ (reg m .rdx, segBytes) :: E.h.blocks ∨ r = (reg m .rdi, walkResBytes) ∨
      r = (reg m .r8, 24) ∨ r ∈ E.s.blocks) (hob : ∀ q, InRange r.1 r.2 q → objByte m bl q)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : EOff m S q := by
  have hnw : NoWrap r.1 r.2 := (E.objL_kind P) r (by
    unfold Opened.objL
    rcases hr with hr | rfl | rfl | hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · exact List.mem_append_right _ hr) |>.1
  exact ⟨(pre_obj_ok P (hob q hq)).2.1, not_inRange_of_apart' hnw
    ((pre_objs_disj P).1 (reg m .rcx, runBytes) (by simp)) (E.run_apart P hr) hq⟩

include P in
/-- A byte of the loop's blocks: off what the prologue writes. -/
theorem Opened.blocks_eoff {q : BitVec 64} (hq : InRegions E.s.blocks q) : EOff m S q := by
  obtain ⟨r, hr, hin⟩ := hq
  exact E.obj_eoff P (.inr (.inr (.inr hr))) (fun q hq ↦ ⟨r, List.mem_append_right _ (E.s_bl hr), hq⟩) hin

include P in
/-- **The walk's read-only data are constant areas of the entry's stack.** -/
theorem pre_walkConsts_const : ∀ r ∈ walkConsts, ConstArea σ m S r.1 r.2 := by
  intro r hr
  unfold walkConsts at hr
  rcases List.mem_append.1 hr with hr | hr
  swap
  · exact P.errConsts.1.2 r hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        exact (P.hints.1.1 l hl).2.2
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact P.hints.1.2.2
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact P.hints.2.2
          · rw [List.mem_singleton.1 hr]; exact P.hints.1.2.1.2.1.2
    · unfold SegWalk.segPoolRegions at hr
      rcases List.mem_append.1 hr with hr | hr
      · exact P.pools.2.2.2.2.1 r hr
      · exact (P.segConsts.2 r hr).1
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact P.pools.2.2.2.2.2.2.1
    · exact P.keccakConsts.2.1 r hr

include P in
/-- **A byte of the walk's read-only data**: off the entry's stack, what the walk writes, the page
pointers, the pages and the shared reads. -/
theorem pre_ro_ok {r : Region} (hr : r ∈ walkConsts) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet m S q ∧ ¬ WalkT m bl x.2.2.1 pg pgt n q ∧ ¬ K.reads q :=
  ⟨pre_const_scratch P (pre_walkConsts_const P r hr) hq, (P.roApart r hr q hq).1,
    (P.roApart r hr q hq).2⟩

end

/-! ## `Held` at the head -/

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)

local notation "cE" => E.c rt stop

/-- **Each pc's hint list at the pointers `lpOf`**, by the plan in its layout. -/
theorem Opened.lists_of_plan {d : DataMem} (hplan : PlanAt LK.HintAt LK.OpAt d (reg m .rsi) E.ph plan) :
    ListsAt (cE) d := fun pc hpc l hl ↦ by
  obtain ⟨hat, hm⟩ := hplan.atEntry pc hpc
  have hl' : plan.lists pc = some l := hl
  rw [hl'] at hm
  obtain ⟨h0, -, hLA⟩ := hm
  exact ⟨E.ph.atv pc, E.ph.lfirst (E.ph.atv pc - 1), hat, h0, hLA.ptr, hLA.firstW, rfl⟩

include P hS in
/-- **`Held` of the entry's state** in a memory `d` off the entry's stack and the run as the
entry's, kept mapped, holding the frame's words and the run's placeholders the prologue writes, the
rows' tables in the frame and the plan in its layout. -/
theorem Opened.held_leaf {d : DataMem} (hk : Kept m.dmem d)
    (hag : ∀ p, EOff m S p → d.get? p = m.dmem.get? p)
    (hfp : WordAt d ((cE).slot 124) 4 x.2.1.fp) (hnf : WordAt d ((cE).slot 524) 4 x.2.1.nextFree)
    (hst : WordAt d ((cE).slot 1384) 8 x.2.1.steps)
    (hrows : ∀ t < 6, RowTableAl d ((cE).R + BitVec.ofNat 64 (rowsOff t)) (E.rs t))
    (hplaces : WordAt d (reg m .rcx) 8 0 ∧ WordAt d (reg m .rcx + 8#64) 8 8 ∧
      WordAt d (reg m .rcx + 16#64) 8 0 ∧ WordAt d (reg m .rcx + 24#64) 8 0 ∧
      WordAt d (reg m .rcx + 32#64) 8 4 ∧ WordAt d (reg m .rcx + 40#64) 8 0 ∧
      (∀ t < 6, RowTableAt d (reg m .rcx + BitVec.ofNat 64 (48 + 32 * t)) emptyRowTable) ∧
      WordAt d (reg m .rcx + 240#64) 8 (2 ^ 64 - 1))
    (hplan : PlanAt LK.HintAt LK.OpAt d (reg m .rsi) E.ph plan) :
    Held (cE) E.s d := by
  have hT := E.table
  have htd := hT.1
  have hN := pre_stackN P
  -- agreement off what the prologue writes
  have agW : ∀ q, ¬ scratchRet m S q → ¬ WalkW m bl x.2.2.1 pg n q → d.get? q = m.dmem.get? q :=
    fun q hs hw ↦ hag q (eoff_of hs hw)
  have agR : ∀ q, K.reads q → d.get? q = m.dmem.get? q := fun q hq ↦
    agW q (pre_reads_ok P hq).2.2.1 fun hw ↦ (P.wOk q hw).2.2.1 hq
  have agB : ∀ q, InRegions E.s.blocks q → d.get? q = m.dmem.get? q := fun q hq ↦
    hag q (E.blocks_eoff P hq)
  -- TABLE's bytes: off the stack and the objects
  have tabOff : ∀ q, TableMem E.tb q → ¬ scratchRet m S q ∧ ¬ objByte m bl q := fun q hq ↦
    ⟨pre_table_scratch P htd hT.2.1 hT.2.2.1 hq, fun hob ↦ (pre_obj_ok P hob).2.2.2.2.2 _ hT.2.2.2.2.2 hq⟩
  have tabNW : NoWrap (addrOf tableLabel) tableBytes := htd.2.1
  -- an `OffTable` of regions of the fixed regions' and the blocks' kinds
  have offT : ∀ {l : List Region}, Kind (fun q ↦ scratchRet m S q ∨ objByte m bl q) l → OffTable E.tb l := by
    intro l hl r hr
    obtain ⟨hnw, hpos, hin⟩ := hl r hr
    refine ⟨apart_of_sep hnw tabNW hpos (by show 0 < tableBytes; decide) hin
      fun q hq h ↦ h.elim (tabOff q (.inl hq)).1 (tabOff q (.inl hq)).2, fun hb e b hbb ↦ ?_⟩
    have hbuilt := htd
    rw [e] at hbuilt
    obtain ⟨-, -, -, -, -, -, -, hlive, -⟩ := hbuilt
    have he := e
    exact apart_of_sep hnw (hlive b hbb).2.2 hpos (hT.2.2.2.1 hb e b hbb) hin
      fun q hq h ↦ h.elim (tabOff q (.inr ⟨hb, he, b, hbb, hq⟩)).1 (tabOff q (.inr ⟨hb, he, b, hbb, hq⟩)).2
  -- the loop's regions
  have hreg := E.regions_disj (rt := rt) (stop := stop) P hS
  have hfix := E.fixed_kind (rt := rt) (stop := stop) P hS
  have hblk : Kind (objByte m bl) E.s.blocks := fun r hr ↦ (E.objL_kind P) r (E.blocks_objL hr)
  have hcross : ∀ r ∈ (cE).fixedRegs ++ segRegions (cE).sa (cE).ga (cE).pgt (cE).n (cE).pg E.s.h
      (cE).gh E.s.mem.mem.g, ∀ b ∈ E.s.blocks, Apart r.1 r.2 b.1 b.2 :=
    (LoopEntry.disjoint_append_iff.1 hreg).2.2
  -- a constant area of the entry's stack, apart from the frame and the callees' stack
  have caF : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m S a k → 0 < k →
      Apart a k (frameReg (cE).R).1 (frameReg (cE).R).2 := fun hc hk ↦
    E.apart_frame P hS hc.1 hk fun q hq ↦ pre_const_scratch P hc hq
  have caC : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m S a k → 0 < k →
      Apart a k ((cE).R - 8#64 - BitVec.ofNat 64 (cE).hS) ((cE).hS + 16) := fun hc hk ↦
    E.apart_callee P hS hc.1 hk fun q hq ↦ pre_const_scratch P hc hq
  -- the static empty group
  have egC : ConstArea σ m S (addrOf emptyGroupLabel) 16 := P.pools.2.2.2.2.2.2.1
  have hempty := E.emptyCtrls_eq P
  -- the frame and the objects, by kind
  have frK := E.frame_kind (rt := rt) (stop := stop) P hS
  have frameReg_mem : frameReg (cE).R ∈ [frameReg (cE).R] := List.mem_singleton_self _
  have hsk := (E.seg_kind P).2
  have sitesP := P.sites
  obtain ⟨prog, hprogW, hsitesM, hsitesF⟩ := sitesP
  obtain rfl : prog = E.ph.program.toNat := LoopEnv.wordAt_unique hprogW E.planAt.program
  have agFoot : ∀ q, sitesFoot m.dmem (BitVec.ofNat 64 E.ph.program.toNat) q →
      d.get? q = m.dmem.get? q := fun q hq ↦
    agW q (hsitesF q hq).2.2.2.2 fun hw ↦ (hsitesF q hq).2.1 (.inl hw)
  -- the rows' blocks among the loop's
  have hrowsSub : (rowBlocks E.rs).Sublist E.s.blocks :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have hrowsK : Kind (objByte m bl) (rowBlocks E.rs) := fun r hr ↦ hblk r (hrowsSub.subset hr)
  exact
  { frame :=
      { mapped := fun i hi ↦ hk _ (pre_scratch_ok P (E.frame_scratch P hS (inRange_off0 hi))).1
        noWrap := E.frame_noWrap P hS
        notOwned := fun q ⟨r, hr, hq⟩ ↦ by
          rw [List.mem_singleton.1 hr] at hq
          exact (pre_scratch_ok P (E.frame_scratch P hS hq)).2.1
        got := gotApart_of fun q hq ↦ (pre_scratch_ok P (E.frame_scratch P hS hq)).2.2
        seg := fun r hr ↦ LoopEntry.cross_sep frK hsk (fun q hs hb ↦ (E.seg_ok P hb).2.1 hs) _
          frameReg_mem r hr
        empty := fun e he ↦ by
          rw [hempty e he]; exact LoopEntry.apart_comm (caF egC (by decide))
        table := offT ((frK.mono fun _ h ↦ .inl h))
        lookups := fun l hl r hr ↦ by
          rw [List.mem_singleton.1 hr]; exact caF (P.hints.1.1 l hl).2.2 (by decide)
        frob := caF P.hints.1.2.2 (by decide)
        errno := caF P.hints.1.2.1.2.1.2 (by decide)
        vtable := caF P.hints.2.2 (by decide)
        pools := fun r hr ↦ caF (P.pools.2.2.2.2.1 r hr) (by
          rcases List.mem_append.1 hr with hr | hr
          · simp only [SegWalk.poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> simp
          · simp only [HashTable.poolRegions, SegWalk.cachePools, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> simp)
        segConsts := fun r hr ↦ caF (P.segConsts.2 r hr).1 (by
          simp only [HashTable.poolRegions, SegWalk.segConsts, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> simp) }
    lookupsOff := fun l hl r hr ↦ by
      rw [List.mem_singleton.1 hr]
      refine ⟨P.roOff.1.1 l hl, fun hb e b hbb ↦ ?_⟩
      have hbuilt := htd
      have e' : E.tb = some hb := e
      rw [e'] at hbuilt
      obtain ⟨-, -, -, -, -, -, -, -, -, hco⟩ := hbuilt
      exact (hco b hbb).1 l hl
    fp := hfp
    nextFree := hnf
    steps := hst
    taken := by
      obtain ⟨-, -, -, hle⟩ := E.run.streams
      obtain ⟨-, -, hpcsW, hpcs⟩ := E.run.counts
      obtain ⟨k0, hk0, hk0le⟩ := P.countsLen
      have e40 : reg m .rcx + 24#64 + 16#64 = reg m .rcx + 40#64 := by rw [BitVec.add_assoc]; rfl
      rw [e40] at hpcsW
      obtain rfl : E.pcs = k0 := LoopEnv.wordAt_unique hpcsW hk0
      refine ⟨hle, E.hsCap, fun i hi ↦ ⟨LoopEnv.streamAt_of_agree (E.run.stream i hi) fun p hp ↦
          agB p (LoopEnv.inRegions_mono (fun _ ↦ LS.hs_blocks)
          (LoopEnv.VecHdr.inBlock_of (Nat.lt_of_lt_of_le hi hle) hp)),
        K.entries_frame _ _ _ _ (E.entries i hi) agR⟩, hpcs, hk0le, fun i hi ↦ ?_,
        fun i hi ↦ names_agree ⟨E.names i hi, fun v hv ↦ ⟨E.hs, _, i, E.run.streams, hi, hv⟩⟩ fun p hp ↦
          agB p (LoopEnv.inRegions_mono (fun _ ↦ LS.hs_blocks)
          (LoopEnv.VecHdr.inBlock_of (Nat.lt_of_lt_of_le hi hle) hp))⟩
      exact (E.run.count i hi).of_agree fun j hj ↦
        agB _ (LoopEnv.inRegions_mono (fun _ ↦ LS.hc_blocks)
          (LoopEnv.VecHdr.inBlock (Nat.lt_of_lt_of_le hi hpcs) hj))
    rows :=
      { tables := hrows
        counts := E.parts.counts
        live := fun b hb ↦ by
          obtain ⟨hl, hmp, hnw⟩ := P.live b (E.s_bl (hrowsSub.subset hb))
          exact ⟨hl, fun i hi ↦ hk _ (hmp i hi), hnw⟩
        disj := LoopEntry.disjoint_sublist (hrowsSub.trans (List.sublist_append_right _ _))
          (E.objL_disj P)
        frame := fun b hb ↦ E.apart_frame P hS (hrowsK b hb).1 (hrowsK b hb).2.1
          fun q hq ↦ (pre_obj_ok P ((hrowsK b hb).2.2 q hq)).2.1 }
    rowsSeg := fun b hb r hr ↦ LoopEntry.apart_comm
      (hcross r (List.mem_append_right _ hr) b (hrowsSub.subset hb))
    emptyOff := fun e he r hr ↦ by
      rw [hempty e he]
      obtain ⟨hnw, hpos, hin⟩ := hfix r hr
      refine LoopEntry.apart_comm (apart_of_sep hnw egC.1 hpos (by decide) hin fun q hq h ↦ ?_)
      obtain ⟨hs, hw, -⟩ := pre_ro_ok P emptyGroup_walkConsts hq
      exact h.elim hs fun hob ↦ hw (.inl (.inl hob))
    rowsTable := offT (hrowsK.mono fun _ h ↦ .inr h)
    lanes := LK.lanes_frame _ _ _ _ _ E.parts.lanes fun p hp ↦ hp.elim
      (fun h ↦ hag p (E.obj_eoff P (.inr (.inr (.inl rfl))) (fun q hq ↦ ⟨_, by simp, hq⟩) h))
      fun h ↦ agB p (LoopEnv.inRegions_mono (fun _ ↦ LS.lb_blocks) h)
    places := hplaces
    shared := K.shared_frame _ _ _ _ _ _ P.shared agR
    plan := hplan
    lists := E.lists_of_plan hplan
    planReads := E.planReads (cE) rfl rfl rfl rfl
    refs := refsOk_agree (c := cE) (E.planReads (cE) rfl rfl rfl rfl) agR E.refs
    sites := ⟨SegWalk.SitesAt.of_foot hsitesM agFoot, fun q hq ↦ by
      have hq' := sitesFoot_of_agree agFoot hq
      obtain ⟨hown, hwT, hg, htab, hsc⟩ := hsitesF q hq'
      refine ⟨hown, fun ⟨r, hr, hin⟩ ↦ ?_, htab _ htd, fun hc ↦ hsc (E.callee_scratch P hS hc)⟩
      rcases List.mem_append.1 (E.regions_perm.subset hr) with hr' | hr'
      · rcases List.mem_append.1 hr' with hr' | hr'
        · rcases List.mem_append.1 hr' with hr' | hr'
          · rw [List.mem_singleton.1 hr'] at hin; exact hsc (E.frame_scratch P hS hin)
          · exact hwT (.inl (.inl ((E.objL_kind P r hr').2.2 q hin)))
        · exact hg (by rw [← E.gBlocks]; exact ⟨r, hr', hin⟩)
      · exact hwT (pageByte_walkT ((pre_pages_kind P r hr').2.2 q hin))⟩
    jt := ⟨segJtAt_agree P.jt.1 fun r hr p hp ↦
        agW p (pre_const_scratch P (P.jt.2 r hr).1 hp) fun hw ↦ ((P.jt.2 r hr).2.2.1 p hp).1 (.inl hw),
      fun r hr ↦ by
        obtain ⟨hca, hgot, hbytes, htb⟩ := P.jt.2 r hr
        have hpos := segJtRegions_pos r hr
        refine ⟨hca.1, fun q ⟨r', hr', hq⟩ ↦ ?_, hgot, fun q hq ↦ ?_, htb _ htd, caC hca hpos⟩
        · rw [List.mem_singleton.1 hr'] at hq
          have := hca.2.2 _ hq
          rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        · obtain ⟨hnw, hp, hin⟩ := (E.regions_kind P hS) q hq
          refine apart_of_sep hca.1 hnw hpos hp (A := fun q ↦ ¬ entryByte K m S bl pg pgt n q)
            (fun z hz h ↦ ?_) fun z hz h ↦ h (hin z hz)
          rcases h with h | h | h | h
          · exact pre_const_scratch P hca hz h
          · exact (hbytes z hz).1 (.inl (.inl h))
          · exact (hbytes z hz).2 h
          · exact (hbytes z hz).1 (pageByte_walkT h)⟩
    errConsts := ⟨fun pr hpr ↦ Hints.BytesAt.of_agree (P.errConsts.1.1 pr hpr) fun i hi ↦ by
        have hr : ((addrOf pr.1, pr.2.length) : Region) ∈ walkConsts :=
          List.mem_append_right _ (List.mem_map_of_mem hpr)
        have hin : InRange (addrOf pr.1) pr.2.length (addrOf pr.1 + BitVec.ofNat 64 i) :=
          inRange_off0 hi
        exact agW _ (pre_ro_ok P hr hin).1 fun hw ↦ (pre_ro_ok P hr hin).2.1 (.inl hw),
      fun r hr ↦ by
        have hca := P.errConsts.1.2 r hr
        have hrw : r ∈ walkConsts := List.mem_append_right _ hr
        have hpos : 0 < r.2 := ProverX64V3Clmul.Execute.errConstRegion_pos r hr
        refine ⟨hca.1, fun q ⟨r', hr', hq⟩ ↦ ?_, fun q hq ↦ ?_, fun r' hr' ↦ ?_, caC hca hpos⟩
        · rw [List.mem_singleton.1 hr'] at hq
          have := hca.2.2 _ hq
          rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        · obtain ⟨hnw, hp, hin⟩ := (E.regions_kind P hS) q hq
          refine apart_of_sep hca.1 hnw hpos hp (A := fun q ↦ ¬ entryByte K m S bl pg pgt n q)
            (fun z hz h ↦ ?_) fun z hz h ↦ h (hin z hz)
          rcases h with h | h | h | h
          · exact pre_const_scratch P hca hz h
          · exact (pre_ro_ok P hrw hz).2.1 (.inl (.inl h))
          · exact (pre_ro_ok P hrw hz).2.2 h
          · exact (pre_ro_ok P hrw hz).2.1 (pageByte_walkT h)
        · rw [List.mem_singleton.1 hr']; exact P.errConsts.2 _ htd r hr⟩
    kconsts := ⟨WalkMem.keccakConsts_of_agree P.keccakConsts.1 fun o ho i hi ↦ by
        have hr : ((addrOf o.1, o.2) : Region) ∈ walkConsts :=
          List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_map_of_mem ho)))
        have hin : InRange (addrOf o.1) o.2 (addrOf o.1 + BitVec.ofNat 64 i) := inRange_off0 hi
        exact agW _ (pre_ro_ok P hr hin).1 fun hw ↦ (pre_ro_ok P hr hin).2.1 (.inl hw),
      fun r hr ↦ by
        have hca := P.keccakConsts.2.1 r hr
        have hrw : r ∈ walkConsts :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
        have hpos : 0 < r.2 := by
          obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
          exact WalkMem.keccakRoLabels_pos o ho
        refine ⟨hca.1, fun q ⟨r', hr', hq⟩ ↦ ?_, fun q hq ↦ ?_, fun r' hr' ↦ ?_, caC hca hpos⟩
        · rw [List.mem_singleton.1 hr'] at hq
          have := hca.2.2 _ hq
          rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
        · obtain ⟨hnw, hp, hin⟩ := (E.regions_kind P hS) q hq
          refine apart_of_sep hca.1 hnw hpos hp (A := fun q ↦ ¬ entryByte K m S bl pg pgt n q)
            (fun z hz h ↦ ?_) fun z hz h ↦ h (hin z hz)
          rcases h with h | h | h | h
          · exact pre_const_scratch P hca hz h
          · exact (pre_ro_ok P hrw hz).2.1 (.inl (.inl h))
          · exact (pre_ro_ok P hrw hz).2.2 h
          · exact (pre_ro_ok P hrw hz).2.1 (pageByte_walkT h)
        · rw [List.mem_singleton.1 hr']; exact P.keccakConsts.2.2 _ htd r hr⟩
    live := fun b hb ↦ by
      obtain ⟨hl, hmp, hnw⟩ := P.live b (E.s_bl hb)
      exact ⟨hl, fun i hi ↦ hk _ (hmp i hi), hnw⟩
    mapped := fun r hr i hi ↦ hk _ ((E.loop_ok P hS r (List.mem_append_left _ hr)).1 i hi)
    disj := hreg
    notOwned := fun q ⟨r, hr, hq⟩ ↦ (entryByte_ok P (((hfix r hr).2.2 q hq).elim .inl (.inr ∘ .inl))).1
    got := fun r hr ↦ gotApart_of fun q hq ↦
      (entryByte_ok P (((hfix r hr).2.2 q hq).elim .inl (.inr ∘ .inl))).2
    offTable := offT hfix
    reads := fun q hq hrd ↦ by
      obtain ⟨r, hr, hin⟩ := hq
      simp only [LS.ownRegions, List.mem_append, List.mem_cons] at hr
      rcases hr with ((hr | (rfl | rfl | hr)) | hr) | hr
      · exact ((hfix r (List.mem_append_left _ hr)).2.2 q hin).elim
          (fun hs ↦ (pre_reads_ok P hrd).2.2.1 hs) fun hob ↦ (pre_obj_ok P hob).2.2.1 hrd
      · exact (pre_obj_ok P ⟨(reg m .rdx, segBytes), by simp, hin⟩).2.2.1 hrd
      · exact (pre_page_ok P (.inl hin)).2.2.2.1 hrd
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        exact (pre_page_ok P (.inr ⟨i, List.mem_range.1 hi, hin⟩)).2.2.2.1 hrd
      · exact (pre_obj_ok P ⟨r, List.mem_append_right _ (E.h_bl hr), hin⟩).2.2.1 hrd
      · exact (pre_obj_ok P ((hblk r hr).2.2 q hin)).2.2.1 hrd
    readsOk := fun q hq ↦ ⟨(pre_reads_ok P hq).2.1, hk _ (pre_reads_ok P hq).1,
      (pre_reads_ok P hq).2.2.2.2 _ htd, fun hc ↦ (pre_reads_ok P hq).2.2.1 (E.callee_scratch P hS hc)⟩
    pos := fun b hb ↦ P.pos b (E.s_bl hb)
    regionsRo := fun b hb q hq hro ↦ by
      have hk' : Kind (objByte m bl) ((cE).fixedRegs.tail ++ E.s.blocks) :=
        LoopEntry.Kind.append (fun r hr ↦ (E.objL_kind P) r (E.fixed_objL hr)) hblk
      obtain ⟨r, hr, hin⟩ := roByte_walkConsts hro
      exact (pre_ro_ok P hr hin).2.1 (.inl (.inl ((hk' b hb).2.2 q hq)))
    stack := fun r hr ↦ by
      have hk' : Kind (objByte m bl) (E.s.blocks ++ (cE).fixedRegs.tail) :=
        hblk.append fun r hr ↦ (E.objL_kind P) r (E.fixed_objL hr)
      obtain ⟨hnw, hpos, hin⟩ := hk' r hr
      exact E.apart_callee P hS hnw hpos fun q hq ↦ (pre_obj_ok P (hin q hq)).2.1 }

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
