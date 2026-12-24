module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Open

/-!
# `walk::<Segment>`'s prologue: the segment's machine at the entry (x86-64)

At the entry `m`, the segment's machine (`SegHeld`) holds the start's state in the opened tables
(`Opened.segHeld`), with `SegOn`'s constant part (`Opened.consts`). Its regions (`segRegions`) fall
into three kinds (`Opened.seg_kind`): the objects' bytes (the segment and its blocks), the shared
reads (the g-power table and its blocks), the pages' (the page pointers and the pages); each kind
pairwise apart, the kinds told apart by the precondition (`pre_obj_ok`, `pre_page_ok`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.LoopEntry (Kind)

public section

/-! ## The machine's regions by kind -/

/-- The machine's regions, by kind: the segment and its blocks, the g-power table and its, the
page pointers and the pages. -/
theorem segRegions_perm (sa ga pgt : BitVec 64) (n : Nat) (pg : Nat → BitVec 64) (h : SegHdrs)
    (gh : GPowHdr) (t : GPow) :
    (segRegions sa ga pgt n pg h gh t).Perm
      (((sa, segBytes) :: h.blocks) ++ ((ga, gpowBytes) :: gh.blocks t) ++
        ((pgt, 8 * n) :: pageRegs pg n)) :=
  List.perm_iff_count.2 fun r ↦ by
    simp only [segRegions, List.count_cons, List.count_append]
    omega

/-- **The pages and their pointers, pairwise apart.** -/
theorem pages_disj {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat} (hpt : NoWrap pgt (8 * n))
    (hnw : ∀ i < n, NoWrap (pg i) (cellBytes * pageCells))
    (hap : ∀ i < n, ∀ j < n, i ≠ j →
      Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells))
    (htp : ∀ i < n, Apart pgt (8 * n) (pg i) (cellBytes * pageCells)) :
    Disjoint ((pgt, 8 * n) :: pageRegs pg n) := by
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_, ?_⟩⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hpt
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      exact hnw i (List.mem_range.1 hi)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact htp i (List.mem_range.1 hi)
  · unfold pageRegs
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := n)).imp_of_mem fun hi hj hlt ↦
      hap _ (List.mem_range.1 hi) _ (List.mem_range.1 hj) (Nat.ne_of_lt hlt)

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m)

/-- A byte of the machine's regions: an object's, a shared read, or a page's. -/
def segByte (K : WalkKit GPow) (m : MachineData) (bl : List Region) (pg : Nat → BitVec 64)
    (pgt : BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  objByte m bl q ∨ K.reads q ∨ pageByte pg pgt n q

/-- The segment's blocks among the start's. -/
theorem Opened.h_sub : E.h.blocks.Sublist bl :=
  Eq.mpr (congrArg (List.Sublist E.h.blocks) E.hbl)
    (((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _))

include P in
/-- **The machine's regions, pairwise apart, each a segment's byte.** -/
theorem Opened.seg_kind :
    Disjoint (segRegions (reg m .rdx) ga pgt n pg E.h E.gh x.1.1.g) ∧
      Kind (segByte K m bl pg pgt n) (segRegions (reg m .rdx) ga pgt n pg E.h E.gh x.1.1.g) := by
  have hp := segRegions_perm (reg m .rdx) ga pgt n pg E.h E.gh x.1.1.g
  -- the segment and its blocks
  have hsub : ((reg m .rdx, segBytes) :: E.h.blocks).Sublist
      ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes), (reg m .rcx, runBytes),
        (reg m .r8, 24)] ++ bl) :=
    .cons _ (.cons_cons _ (.cons _ (.cons _ E.h_sub)))
  have d1 : Disjoint ((reg m .rdx, segBytes) :: E.h.blocks) := LoopEntry.disjoint_sublist hsub P.disj
  have k1 : Kind (objByte m bl) ((reg m .rdx, segBytes) :: E.h.blocks) := fun r hr ↦
    ⟨d1.1 r hr, by
      rcases List.mem_cons.1 hr with rfl | hr
      · show 0 < segBytes; decide
      · exact P.pos r (E.h_bl hr), fun q hq ↦ ⟨r, hsub.subset hr, hq⟩⟩
  -- the g-power table
  have k2 : Kind K.reads (gpowRegions ga E.gh x.1.1.g) := fun r hr ↦
    ⟨E.gDisj.1 r hr, by
      rcases List.mem_cons.1 hr with rfl | hr
      · show 0 < gpowBytes; decide
      · exact E.gPos r hr, E.gReads r hr⟩
  -- the pages
  have hpg := P.pages
  have d3 := pages_disj hpg.2.1 hpg.2.2.1 hpg.2.2.2.1 hpg.2.2.2.2.1
  have k3 : Kind (pageByte pg pgt n) ((pgt, 8 * n) :: pageRegs pg n) := fun r hr ↦ by
    refine ⟨d3.1 r hr, ?_, ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · show 0 < 8 * n; have := hpg.1; omega
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr; show 0 < cellBytes * pageCells; decide
    · intro q hq
      rcases List.mem_cons.1 hr with rfl | hr
      · exact .inl hq
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr; exact .inr ⟨i, List.mem_range.1 hi, hq⟩
  have d12 := LoopEntry.disjoint_of_kinds d1 E.gDisj k1 k2 fun q hq hr ↦ (pre_obj_ok P hq).2.2.1 hr
  have k12 : Kind (fun q ↦ objByte m bl q ∨ K.reads q) _ :=
    (k1.mono fun _ h ↦ .inl h).append (k2.mono fun _ h ↦ .inr h)
  have d := LoopEntry.disjoint_of_kinds d12 d3 k12 k3 fun q hq hpq ↦
    hq.elim (fun h ↦ (pre_page_ok P hpq).2.2.2.2.1 h) fun h ↦ (pre_page_ok P hpq).2.2.2.1 h
  have k : Kind (segByte K m bl pg pgt n) _ :=
    (k12.mono fun _ h ↦ h.elim (.inl) (.inr ∘ .inl)).append (k3.mono fun _ h ↦ .inr (.inr h))
  exact ⟨LoopEntry.disjoint_perm hp.symm d, fun r hr ↦ k r (hp.subset hr)⟩

include P in
/-- **A segment's byte**: none of the runtime's, the stack's, a GOT slot's, the run's or `TABLE`'s
(in the start's state). -/
theorem Opened.seg_ok {q : BitVec 64} (hq : segByte K m bl pg pgt n q) :
    ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ gotByte q ∧ ¬ TableMem E.tb q := by
  have ht := E.table
  rcases hq with hq | hq | hq
  · obtain ⟨ho, hs, -, -, hg, ht'⟩ := pre_obj_ok P hq
    exact ⟨ho, hs, hg, ht' _ ht.2.2.2.2.2⟩
  · obtain ⟨-, ho, hs, hg, ht'⟩ := pre_reads_ok P hq
    exact ⟨ho, hs, hg, ht' _ ht.1⟩
  · obtain ⟨-, ho, hs, -, -, hg, ht'⟩ := pre_page_ok P hq
    exact ⟨ho, hs, hg, ht' _ ht.2.2.2.2.2⟩

/-! ## The empty tables -/

include P in
/-- **An empty table's control pointer is the static empty group**: each of the segment's tables of
bucket mask `0`. -/
theorem Opened.emptyCtrls_eq : ∀ c ∈ emptyCtrls E.h, c = addrOf emptyGroupLabel := by
  have hseg := E.seg
  have hc := E.parts.cache.1
  -- a table's header at `o`: its control pointer `ctrl`, its mask `0`
  have key : ∀ o ∈ [88, 120, 152, 192], ∀ (ctrl : BitVec 64) (mask : Nat),
      WordAt m.dmem (reg m .rdx + BitVec.ofNat 64 o) 8 ctrl.toNat →
      WordAt m.dmem (reg m .rdx + BitVec.ofNat 64 o + 8#64) 8 mask → mask = 0 →
      ctrl = addrOf emptyGroupLabel := by
    intro o ho ctrl mask hp hm h0
    subst h0
    have e : reg m .rdx + BitVec.ofNat 64 o + 8#64 = reg m .rdx + BitVec.ofNat 64 (o + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hm
    exact BitVec.eq_of_toNat_eq (LoopEnv.wordAt_unique hp (P.emptyCtrl o ho hm))
  intro c hc'
  simp only [emptyCtrls, List.mem_append] at hc'
  rcases hc' with ((h1 | h1) | h1) | h1 <;> split_ifs at h1 with hmask <;>
    simp only [List.mem_singleton, List.not_mem_nil] at h1 <;> subst h1
  · exact key 88 (by simp) _ _ hseg.seeds.hdr.ptr hseg.seeds.hdr.mask hmask
  · exact key 120 (by simp) _ _ hseg.overlay.hdr.ptr hseg.overlay.hdr.mask hmask
  · exact key 152 (by simp) _ _ hseg.links.hdr.ptr hseg.links.hdr.mask hmask
  · exact key 192 (by simp) _ _ hc.ptr hc.mask hmask

/-! ## The machine -/

include P in
/-- **`SegOn`'s constant part at the entry**, `TABLE` in the start's state. -/
theorem Opened.consts :
    SegWalk.SegOnConsts S σ (reg m .rdx) E.h E.s.mem pg pgt ga n E.gh E.tb m := by
  obtain ⟨hd, hk⟩ := E.seg_kind P
  have htb := E.table
  obtain ⟨tb, C⟩ := SegWalk.segOn_of_segWalkPre P (sa := reg m .rdx) (h := E.h) (s := E.s.mem)
    (gh := E.gh) rfl (fun b hb ↦ E.h_bl hb) (fun r hr ↦ (hk r hr).2.1) E.gReads
    (fun tb ht ↦ by
      obtain rfl : E.tb = tb := dlog_unique htb.1 ht fun _ _ ↦ rfl
      intro r hr
      have hnw : NoWrap r.1 r.2 := E.gDisj.1 r hr
      have hpos : 0 < r.2 := by
        rcases List.mem_cons.1 hr with rfl | hr
        · show 0 < gpowBytes; decide
        · exact E.gPos r hr
      have hnt : ∀ q, InRange r.1 r.2 q → ¬ TableMem E.tb q := fun q hq ↦
        (pre_reads_ok P (E.gReads r hr q hq)).2.2.2.2 _ htb.1
      refine ⟨LoopEntry.apart_of_sep hnw htb.1.2.1 hpos (by show 0 < tableBytes; decide) (A := fun q ↦ ¬ TableMem E.tb q)
        hnt fun q hq h ↦ h (.inl hq), fun hb e b hbb ↦ ?_⟩
      have hbuilt := htb.1.2.2.2.2
      rw [e] at hbuilt
      exact LoopEntry.apart_of_sep hnw (hbuilt.2.2.2.1 b hbb).2.2 hpos (htb.2.2.2.1 hb e b hbb)
        (A := fun q ↦ ¬ TableMem E.tb q) hnt fun q hq h ↦ h (.inr ⟨hb, e, b, hbb, hq⟩))
    (E.emptyCtrls_eq P)
  obtain rfl : E.tb = tb := dlog_unique htb.1 C.table fun _ _ ↦ rfl
  exact C

include P in
/-- **The segment's machine at the entry.** -/
theorem Opened.segHeld :
    SegHeld σ m.dmem (reg m .rdx) E.h E.s.mem pg pgt ga n E.gh E.tb := by
  obtain ⟨hd, hk⟩ := E.seg_kind P
  have C := E.consts P
  have hpar := E.parts
  have hseg : (reg m .rdx, segBytes) ∈ segRegions (reg m .rdx) ga pgt n pg E.h E.gh x.1.1.g :=
    List.mem_cons_self
  refine
    { full := ⟨E.seg, hpar.seedsGen, hpar.overGen, hpar.linksGen, hpar.cache, hpar.pending,
        hpar.nbump, hpar.linkVecs, P.objs.pages, P.objs.g⟩
      pageCount := P.pageCount
      page := P.page
      mapped := fun r hr ↦ ?_
      cells := P.cells
      live := fun b hb ↦ P.live b (E.h_bl hb)
      gpow := E.gpow
      inv := E.inv
      gLive := by show BlocksLive σ m.dmem (E.gh.blocks x.1.1.g); rw [E.gBlocks]; exact P.gLive
      table := E.table.1
      disj := hd
      notOwned := fun q ⟨r, hr, hq⟩ ↦ (E.seg_ok P ((hk r hr).2.2 q hq)).1
      got := fun r hr ↦ gotApart_of fun q hq ↦ (E.seg_ok P ((hk r hr).2.2 q hq)).2.2.1
      offTable := C.offTable
      empty := C.empty
      pos := fun b hb ↦ P.pos b (E.h_bl hb)
      caps := P.caps _ E.seg
      pagesPos := P.pages.1
      consts := C.consts
      vtable := C.vtable
      vtableOff := C.vtableOff }
  -- the segment, the g-power table, the page pointers and the pages: data memory
  intro i hi
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact P.objsMapped.1 i hi
  · exact (pre_reads_ok P (E.gReads _ List.mem_cons_self _ (inRange_off0 hi))).1
  · exact (pre_page_ok P (.inl (inRange_off0 hi))).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    exact (pre_page_ok P (.inr ⟨j, List.mem_range.1 hj, inRange_off0 hi⟩)).1

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
