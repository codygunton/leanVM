module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the `Mem` between its stores

`walk::<Mem>` inlines `Machine::read(a)` in two stores: the cell's count and state and `counts`
first, then, for a cell not written, `a` pushed on the unwritten reads (after `grow_one` if the
`Vec` is full). Between them the `Mem` is `readMid x a`: the read's cells and `counts`, the
unwritten reads as before.

- `MemFullAt.agree_reads`: memory that agrees on the `Mem`'s footprint but the unwritten reads'
  header (`24`–`48`) and block holds the `Mem` with the reads the new header holds.
- `readMid_push`: the read is `readMid` with `a` pushed when the cell was not written.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (MemAt PagesAt LinksAt CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange AgreeAt.get wAgree0 wAgreeLit
  wAgreeOff vec_agree vecHdr_unique ctrlOff_of_dvd table_agree static_ctrl inRange_of_off
  not_both_off VecsAgree)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The `Mem` between the read's stores**: cell `a`'s count one more and its state `written`,
`counts` their maximum; the unwritten reads as before. -/
def readMid (x : ProverAsm.Model.Execute.Mem GPow) (a : Nat) : ProverAsm.Model.Execute.Mem GPow :=
  { (x.read a).2.2 with unwrittenReads := x.unwrittenReads }

/-- The read of a covered cell is `readMid` with `a` pushed if it was not written. -/
theorem readMid_push {x : ProverAsm.Model.Execute.Mem GPow} {a : Nat} (h : a < x.used) :
    (x.read a).2.2 = { readMid x a with unwrittenReads :=
      if (x.cells a).state = .written then x.unwrittenReads else x.unwrittenReads.push a } := by
  unfold readMid
  rw [read_of_lt h]

/-- `readMid` of a covered cell, field by field. -/
theorem readMid_eq {x : ProverAsm.Model.Execute.Mem GPow} {a : Nat} (h : a < x.used) :
    readMid x a = { x with
      cells := fun i ↦ if i = a then { x.cells a with state := .written, count := (x.cells a).count + 1 }
        else x.cells i
      counts := max x.counts ((x.cells a).count + 1) } := by
  unfold readMid
  rw [read_of_lt h]

section
variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : ProverAsm.Model.Execute.Mem GPow}

/-- The `Mem`'s blocks but the unwritten reads'. -/
def noRd (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow) : List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++
    h.lv ++ h.gh.blocks x.g

theorem blocks_perm_rd (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow) :
    List.Perm (h.blocks x) (h.rd.block 4 ++ noRd h x) := by
  unfold MemHdrs.blocks noRd
  rw [List.perm_iff_count]
  intro r
  simp only [List.count_append]
  omega

/-- **The `Mem` where memory agrees on its footprint but the unwritten reads'**: its header's
24 bytes at `24` and its block; the reads `rs` in the same header in `d'`. -/
theorem MemFullAt.agree_reads (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: h.blocks x, Apart h.ctrl 16 q.1 q.2)
    (hag : ∀ p, memFoot ma h x p → ¬ InRange (ma + 24#64) 24 p →
      ¬ InRegions (h.rd.block 4) p → d'.get? p = d.get? p)
    {rs : Array Nat} (hrd : MemReadsAt d' (ma + 24#64) h.rd rs) :
    MemFullAt d' ma h { x with unwrittenReads := rs } := by
  have hnwM : NoWrap ma memBytes := hD.1 _ List.mem_cons_self
  have hP : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((ma, memBytes) :: (h.rd.block 4 ++ noRd h x)) :=
    (List.Perm.cons _ (blocks_perm_rd h x)).pairwise hD.2 fun hab ↦ KeccakGkr.apart_symm hab
  have inB : ∀ {r}, r ∈ noRd h x → r ∈ (ma, memBytes) :: h.blocks x := fun hr ↦
    List.mem_cons_of_mem _ ((blocks_perm_rd h x).mem_iff.mpr (List.mem_append_right _ hr))
  have inRd : ∀ {r}, r ∈ h.rd.block 4 → r ∈ (ma, memBytes) :: h.blocks x := fun hr ↦
    List.mem_cons_of_mem _ ((blocks_perm_rd h x).mem_iff.mpr (List.mem_append_left _ hr))
  -- A byte of the `Mem`'s other blocks is not the reads' block's, nor the `Mem`'s bytes'.
  have notRd : ∀ r ∈ (ma, memBytes) :: noRd h x, ∀ p, InRange r.1 r.2 p →
      ¬ InRegions (h.rd.block 4) p := fun r hr p hp ⟨q, hq, hpq⟩ ↦ by
    have hap : Apart r.1 r.2 q.1 q.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (List.pairwise_cons.mp hP).1 q (List.mem_append_left _ hq)
      · exact KeccakGkr.apart_symm ((List.pairwise_append.mp (List.pairwise_cons.mp hP).2).2.2 q hq r hr)
    have hnwr : NoWrap r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hnwM
      · exact hD.1 r (inB hr)
    exact not_inRange_of_apart' hnwr (hD.1 q (inRd hq)) hap hp hpq
  have hw24 : ∀ {p}, InRange (ma + 24#64) 24 p → InRange ma memBytes p := fun hc ↦
    inRange_of_off (o := 24) (k := 24) hnwM (by decide) hc
  have agB : ∀ b ∈ noRd h x, AgreeAt d d' b.1 b.2 := fun b hb ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨b, inB hb, hp⟩) (fun hc ↦ not_inRange_of_apart' hnwM (hD.1 b (inB hb))
        ((List.pairwise_cons.mp hP).1 b (List.mem_append_right _ hb)) (hw24 hc) hp)
      (notRd b (List.mem_cons_of_mem _ hb) p hp)
  have agMo : ∀ {o n : Nat}, o + n ≤ memBytes → (o + n ≤ 24 ∨ 48 ≤ o) →
      AgreeAt d d' (ma + BitVec.ofNat 64 o) n := fun hle hsep ↦ AgreeAt.of_inRange fun p hp ↦ by
    have hp' : InRange ma memBytes p := inRange_of_off hnwM hle hp
    exact hag p (.inl ⟨_, List.mem_cons_self, hp'⟩)
      (not_both_off hnwM hle (by decide) (by omega) hp)
      (notRd _ List.mem_cons_self p hp')
  have agM0 : AgreeAt d d' ma 24 := by simpa using agMo (o := 0) (n := 24) (by decide) (by decide)
  have agM1 : AgreeAt d d' (ma + 48#64) 720 := agMo (o := 48) (n := 720) (by decide) (by decide)
  have hM48 : ∀ {o n v : Nat}, 48 ≤ o → o + n ≤ 768 → WordAt d (ma + BitVec.ofNat 64 o) n v →
      WordAt d' (ma + BitVec.ofNat 64 o) n v := fun h48 hon hw ↦
    ProverAsm.Runtime.WordAt.of_agree hw (agMo (by simp only [memBytes]; omega) (.inr h48))
  have hM := H.mem
  have pageAg : ∀ k < pageCells * x.pages, AgreeAt d d' (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    agB _ (by simp only [noRd, List.mem_append]; exact .inl (.inl (.inl (.inr (page_mem hk)))))
  -- The links' control bytes and full buckets.
  have tLinks : AgreeAt d d' h.ctrl (h.t.mask + 16) ∧
      ∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 →
        AgreeAt d d' (h.ctrl - BitVec.ofNat 64 (32 * (i + 1))) 32 :=
    table_agree (fun hm ↦ agB (h.ctrl - BitVec.ofNat 64 (32 * (h.t.mask + 1)),
        32 * (h.t.mask + 1) + h.t.mask + 1 + 16) (by
        simp [noRd, ProverAsm.Runtime.HashTable.block, hm, ctrlOff_of_dvd (show 32 % 16 = 0
          by decide)]))
      fun hm ↦ ⟨AgreeAt.of_inRange fun p hp ↦ hag p (.inr ⟨hm, hp⟩)
          (fun hc ↦ not_inRange_of_apart' (hE hm).1 hnwM (hEp hm _ List.mem_cons_self) hp (hw24 hc))
          (fun ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' (hE hm).1 (hD.1 q (inRd hq))
            (hEp hm q (inRd hq)) hp hpq),
        static_ctrl (hE hm).2 hM.links.hdr.ctrlBytes⟩
  obtain ⟨lvh, hlv, hlvh⟩ := H.linkVecs
  have hvecs : VecsAgree d d' h.ctrl h.t := fun i hi hf v hv ↦ by
    have hvv := vecHdr_unique (hlvh i hi hf).1 hv
    refine vec_agree (fun b hb ↦ agB b ?_) hv.2.2.2
    rw [← hvv] at hb
    simp only [noRd, List.mem_append, hlv, linkBlocks, List.mem_flatMap, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    exact .inl (.inr ⟨i, ⟨by omega, hf⟩, hb⟩)
  have hpt : AgreeAt d d' h.pt.ptr (8 * x.pages) :=
    vec_agree (fun b hb ↦ agB b (by simp [noRd, hb])) hM.pages.le
  have hL696 : AgreeAt d d' (ma + 696#64) 72 := agMo (o := 696) (n := 72) (by decide) (by decide)
  exact {
    mem := {
      pages := {
        hdr := ⟨wAgree0 hM.pages.hdr.1 agM0 (by decide), wAgreeLit 8 hM.pages.hdr.2 agM0 (by decide)⟩
        len := wAgreeLit 16 hM.pages.len agM0 (by decide)
        le := hM.pages.le
        ptr := fun i hi ↦ wAgreeOff (hM.pages.ptr i hi) hpt (by have hi' : i < x.pages := hi; omega)
        cell := fun k hk ↦ SegWalk.CellAt.agree (hM.pages.cell k hk) (cell_sub (pageAg k hk)) }
      links := SegWalk.LinksAt.agree hM.links (hL696.sub0 (by decide)) tLinks.1 tLinks.2 hvecs
      used := hM48 (o := 736) (by decide) (by decide) hM.used
      usedLe := hM.usedLe
      counts := hM48 (o := 760) (by decide) (by decide) hM.counts }
    fresh := H.fresh
    linkedLt := H.linkedLt
    linksGen := SegWalk.GenTableAt.agree H.linksGen
      (fun _ _ ↦ by simp [ProverAsm.Runtime.HashTable.enc32, ProverAsm.Runtime.HashTable.u32Bytes])
      (hL696.sub0 (by decide)) tLinks.1 tLinks.2
    ptCap := H.ptCap
    linkVecs := ⟨lvh, hlv, fun i hi hf ↦ ⟨SegWalk.VecHdrAt.agree (hlvh i hi hf).1
      ((tLinks.2 i hi hf).sub (o := 8) (by decide)), (hlvh i hi hf).2⟩⟩
    gpow := GPowAt.of_agree H.gpow fun p hp ↦ by
      rcases hp with hp | ⟨r, hr, hp⟩
      · exact (agM1.sub0 (by decide)).get hp
      · exact (agB r (by simp [noRd, hr])).get hp
    inv := H.inv
    reads := hrd }

end

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
