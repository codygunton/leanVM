module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Seg
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Env

/-!
# `walk::<Segment>`'s prologue: the loop's regions at the entry (x86-64)

The loop's regions at the entry's state (`LS.regions`) are, up to order (`Opened.regions_perm`),
the frame (on the entry's stack), the objects and the start's blocks (`Opened.objL`, the
precondition's `disj`), the g-power table's (shared reads) and the pages'. Each kind is pairwise
apart and the kinds' bytes are told apart (`pre_obj_ok`, `pre_page_ok`, `pre_reads_ok`), so the
regions are pairwise apart (`Opened.regions_disj`) and each byte is of one kind
(`Opened.regions_kind`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.LoopEntry (Kind)

@[expose] public section

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)

/-- **The objects and the start's blocks**, the loop's way round: the segment and its blocks,
the result, the run, the steps' header, the loop's blocks. -/
def Opened.objL : List Region :=
  (reg m .rdx, segBytes) :: E.h.blocks ++
    [(reg m .rdi, walkResBytes), (reg m .rcx, runBytes), (reg m .r8, 24)] ++ E.s.blocks

/-- The page pointers and the pages. -/
def pagesL (pg : Nat → BitVec 64) (pgt : BitVec 64) (n : Nat) : List Region :=
  (pgt, 8 * n) :: pageRegs pg n

/-- A byte of one of the entry's kinds: the stack's, an object's, a shared read, a page's. -/
def entryByte (K : WalkKit GPow) (m : MachineData) (S : Nat) (bl : List Region)
    (pg : Nat → BitVec 64) (pgt : BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ objByte m bl q ∨ K.reads q ∨ pageByte pg pgt n q

end

end

public section

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)

/-- The objects and the start's blocks, as the precondition lists them. -/
theorem Opened.objL_perm :
    E.objL.Perm ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes), (reg m .rcx, runBytes),
      (reg m .r8, 24)] ++ bl) := by
  refine Eq.mpr (congrArg (fun z ↦ E.objL.Perm ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes),
    (reg m .rcx, runBytes), (reg m .r8, 24)] ++ z)) E.hbl) (List.perm_iff_count.2 fun r ↦ ?_)
  simp only [Opened.objL, Opened.s, LS.blocks, heapBlocks, List.cons_append, List.nil_append,
    List.count_cons, List.count_append, List.count_nil]
  omega

include P in
/-- **The objects and the start's blocks, pairwise apart.** -/
theorem Opened.objL_disj : Disjoint E.objL :=
  LoopEntry.disjoint_perm E.objL_perm.symm P.disj

include P in
theorem Opened.objL_kind : Kind (objByte m bl) E.objL := by
  intro r hr
  have hr' := E.objL_perm.subset hr
  refine ⟨(E.objL_disj P).1 r hr, ?_, fun q hq ↦ ⟨r, hr', hq⟩⟩
  rcases List.mem_append.1 hr' with hr' | hr'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · show 0 < walkResBytes; decide
    · show 0 < segBytes; decide
    · show 0 < runBytes; decide
    · show 0 < 24; decide
  · exact P.pos r hr'

include P in
theorem pre_pages_disj : Disjoint (pagesL pg pgt n) :=
  pages_disj P.pages.2.1 P.pages.2.2.1 P.pages.2.2.2.1 P.pages.2.2.2.2.1

include P in
theorem pre_pages_kind : Kind (pageByte pg pgt n) (pagesL pg pgt n) := fun r hr ↦ by
  refine ⟨(pre_pages_disj P).1 r hr, ?_, ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · show 0 < 8 * n; have := P.pages.1; omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr; show 0 < cellBytes * pageCells; decide
  · intro q hq
    rcases List.mem_cons.1 hr with rfl | hr
    · exact .inl hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr; exact .inr ⟨i, List.mem_range.1 hi, hq⟩

theorem Opened.gpow_kind : Kind K.reads (gpowRegions ga E.gh x.1.1.g) := fun r hr ↦
  ⟨E.gDisj.1 r hr, by
    rcases List.mem_cons.1 hr with rfl | hr
    · show 0 < gpowBytes; decide
    · exact E.gPos r hr, E.gReads r hr⟩

include P hS in
theorem Opened.frame_kind :
    Kind (scratchRet m S) [frameReg (E.c rt stop).R] := fun r hr ↦ by
  rw [List.mem_singleton.1 hr]
  exact ⟨E.frame_noWrap P hS, by show 0 < frameRegBytes; decide, fun q hq ↦ E.frame_scratch P hS hq⟩

/-- **The loop's regions at the entry, by kind.** -/
theorem Opened.regions_perm :
    (E.s.regions (E.c rt stop)).Perm
      ([frameReg (E.c rt stop).R] ++ E.objL ++ gpowRegions ga E.gh x.1.1.g ++ pagesL pg pgt n) := by
  refine List.perm_iff_count.2 fun r ↦ ?_
  simp only [LS.regions, Ctx.fixedRegs, segRegions, Opened.objL, gpowRegions, pagesL, Ctx.res,
    Ctx.ra, Ctx.la, Ctx.sa, Opened.c, Opened.s, List.cons_append, List.nil_append,
    List.append_assoc, List.count_cons, List.count_append]
  omega

include P hS in
/-- **The loop's regions at the entry, pairwise apart.** -/
theorem Opened.regions_disj : Disjoint (E.s.regions (E.c rt stop)) := by
  have d1 := LoopEntry.disjoint_of_kinds (List.pairwise_singleton _ _ |> fun h ↦
      (⟨fun r hr ↦ (E.frame_kind (rt := rt) (stop := stop) P hS r hr).1, h⟩ :
        Disjoint [frameReg (E.c rt stop).R]))
    (E.objL_disj P) (E.frame_kind P hS) (E.objL_kind P) fun q hs hob ↦ (pre_obj_ok P hob).2.1 hs
  have k1 : Kind (fun q ↦ scratchRet m S q ∨ objByte m bl q) _ :=
    ((E.frame_kind P hS).mono fun _ h ↦ .inl h).append ((E.objL_kind P).mono fun _ h ↦ .inr h)
  have d2 := LoopEntry.disjoint_of_kinds d1 E.gDisj k1 E.gpow_kind fun q hq hr ↦ hq.elim
    (fun hs ↦ (pre_reads_ok P hr).2.2.1 hs) fun hob ↦ (pre_obj_ok P hob).2.2.1 hr
  have k2 : Kind (fun q ↦ (scratchRet m S q ∨ objByte m bl q) ∨ K.reads q) _ :=
    (k1.mono fun _ h ↦ .inl h).append (E.gpow_kind.mono fun _ h ↦ .inr h)
  have d3 := LoopEntry.disjoint_of_kinds d2 (pre_pages_disj P) k2 (pre_pages_kind P)
    fun q hq hpq ↦ by
      obtain ⟨-, -, hs, hr, hob, -, -⟩ := pre_page_ok P hpq
      rcases hq with (h | h) | h
      · exact hs h
      · exact hob h
      · exact hr h
  exact LoopEntry.disjoint_perm E.regions_perm.symm d3

include P hS in
/-- **A byte of the loop's regions at the entry** is of one of the kinds. -/
theorem Opened.regions_kind : Kind (entryByte K m S bl pg pgt n) (E.s.regions (E.c rt stop)) := by
  intro r hr
  have hr' := E.regions_perm.subset hr
  refine ⟨(E.regions_disj P hS).1 r hr, ?_, ?_⟩
  · rcases List.mem_append.1 hr' with hr' | hr'
    · rcases List.mem_append.1 hr' with hr' | hr'
      · rcases List.mem_append.1 hr' with hr' | hr'
        · exact (E.frame_kind P hS r hr').2.1
        · exact (E.objL_kind P r hr').2.1
      · exact (E.gpow_kind r hr').2.1
    · exact (pre_pages_kind P r hr').2.1
  · intro q hq
    rcases List.mem_append.1 hr' with hr' | hr'
    · rcases List.mem_append.1 hr' with hr' | hr'
      · rcases List.mem_append.1 hr' with hr' | hr'
        · exact .inl ((E.frame_kind P hS r hr').2.2 q hq)
        · exact .inr (.inl ((E.objL_kind P r hr').2.2 q hq))
      · exact .inr (.inr (.inl ((E.gpow_kind r hr').2.2 q hq)))
    · exact .inr (.inr (.inr ((pre_pages_kind P r hr').2.2 q hq)))

include P in
/-- **A byte of one of the entry's kinds**: none of the runtime's or a GOT slot's. -/
theorem entryByte_ok {q : BitVec 64} (hq : entryByte K m S bl pg pgt n q) :
    ¬ σ.own q ∧ ¬ gotByte q := by
  rcases hq with hq | hq | hq | hq
  · exact ⟨(pre_scratch_ok P hq).2.1, (pre_scratch_ok P hq).2.2⟩
  · exact ⟨(pre_obj_ok P hq).1, (pre_obj_ok P hq).2.2.2.2.1⟩
  · exact ⟨(pre_reads_ok P hq).2.1, (pre_reads_ok P hq).2.2.2.1⟩
  · exact ⟨(pre_page_ok P hq).2.1, (pre_page_ok P hq).2.2.2.2.2.1⟩

/-- A region of the loop's blocks is a region of the objects'. -/
theorem Opened.blocks_objL {r : Region} (hr : r ∈ E.s.blocks) : r ∈ E.objL :=
  List.mem_append_right _ hr

/-- A fixed region but the frame is an object. -/
theorem Opened.fixed_objL {r : Region} (hr : r ∈ (E.c rt stop).fixedRegs.tail) : r ∈ E.objL := by
  simp only [Ctx.fixedRegs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [Opened.objL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hr with rfl | rfl | rfl <;> simp [Ctx.res, Ctx.ra, Ctx.la, Opened.c]

include P hS in
/-- **A byte of the fixed regions or the loop's blocks**: on the entry's stack (the frame), or an
object's. -/
theorem Opened.fixed_kind :
    Kind (fun q ↦ scratchRet m S q ∨ objByte m bl q) ((E.c rt stop).fixedRegs ++ E.s.blocks) := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact ((E.frame_kind P hS).mono fun _ h ↦ .inl h) _ List.mem_cons_self
    · exact ((E.objL_kind P).mono fun _ h ↦ .inr h) r (E.fixed_objL (rt := rt) (stop := stop) hr)
  · exact ((E.objL_kind P).mono fun _ h ↦ .inr h) r (E.blocks_objL hr)

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
