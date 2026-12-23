module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverAsm.Runtime.X64.Reserve

/-!
# `walk::<Mem>`'s inlined `Machine::put` (x86-64)

Every hint handler of `walk::<Mem>` inlines `Mem`'s `Machine::put` (`execute.rs:688`): the cell's
page from the page table, its state byte tested (`2`, written: the word compared, a difference a
call of `Mem::conflict`), the word's 24 bytes and the state `2` stored, a linked cell (`1`) then
`Mem::spread`; a cell at or past `used` first `Mem::grow`. This module states what the store does
to the `Mem`'s representation:

- `memFoot`: the bytes `MemFullAt` reads (the `Mem`'s 768 bytes, its blocks, the static empty group
  of an empty links' table);
- `MemFullAt.agree_cells`: memory that agrees on them but the pages, with every cell in place, holds
  the `Mem` with those cells;
- `MemFullAt.setCell`: memory changed only in one cell's 32 bytes, which hold `y`, holds
  `x.setCell c y`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun (MemAt PagesAt LinksAt CellAt cellAddr cellBytes pageCells
  linkBucket runBytes walkResBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange AgreeAt.get wAgree0 wAgreeLit
  wAgreeOff vec_agree vec_elem_agree vecHdr_unique ctrlOff_of_dvd table_agree static_ctrl
  inRange_of_off not_both_off VecsAgree)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The bytes a `Mem`'s representation reads** (`MemFullAt`): its 768 bytes, its blocks, and the
static empty group of an empty links' table. -/
def memFoot (ma : BitVec 64) (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow)
    (p : BitVec 64) : Prop :=
  InRegions ((ma, memBytes) :: h.blocks x) p ∨ (h.t.mask = 0 ∧ InRange h.ctrl 16 p)

/-- A `Mem`'s blocks but its pages. -/
def MemHdrs.rest (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow) : List Region :=
  h.pt.block 8 ++ ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++ h.lv ++ h.rd.block 4 ++
    h.gh.blocks x.g

end

public section
variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : ProverAsm.Model.Execute.Mem GPow}

/-- The blocks are the pages and the rest. -/
theorem MemHdrs.blocks_perm (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow) :
    List.Perm (h.blocks x) (pageRegs h.pg x.pages ++ h.rest x) := by
  unfold MemHdrs.blocks MemHdrs.rest
  simp only [List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

/-- **A page and a region of the `Mem` other than a page are apart.** -/
theorem pages_apart (hD : Disjoint ((ma, memBytes) :: h.blocks x)) {q r : Region}
    (hq : q ∈ pageRegs h.pg x.pages) (hr : r ∈ (ma, memBytes) :: h.rest x) :
    Apart q.1 q.2 r.1 r.2 := by
  have hP : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((ma, memBytes) :: (pageRegs h.pg x.pages ++ h.rest x)) :=
    (List.Perm.cons _ (h.blocks_perm x)).pairwise hD.2 fun hab ↦ apart_symm hab
  rcases List.mem_cons.mp hr with rfl | hr
  · exact apart_symm ((List.pairwise_cons.mp hP).1 q (List.mem_append_left _ hq))
  · exact List.pairwise_append.mp (List.pairwise_cons.mp hP).2 |>.2.2 q hq r hr

/-- Cell `k`'s 32 bytes lie in its page. -/
theorem cell_in_page {pg : Nat → BitVec 64} {k : Nat} {p : BitVec 64}
    (hnw : NoWrap (pg (k / pageCells)) pageBytes) (hp : InRange (cellAddr pg k) 32 p) :
    InRange (pg (k / pageCells)) pageBytes p :=
  inRange_of_off (o := cellBytes * (k % pageCells)) hnw (by
    unfold cellBytes pageBytes cellBytes pageCells
    have := Nat.mod_lt k (show 0 < 65536 by decide); omega) hp

/-- Cell `k`'s page is one of the `Mem`'s. -/
theorem page_mem {pg : Nat → BitVec 64} {n k : Nat} (hk : k < pageCells * n) :
    (pg (k / pageCells), pageBytes) ∈ pageRegs pg n :=
  List.mem_map.2 ⟨_, List.mem_range.2 (by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk), rfl⟩

/-- **The `Mem` where memory agrees on its footprint but its pages**, every cell of its pages in
place in `d'`: the `Mem` with those cells. -/
theorem MemFullAt.agree_cells (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    (hag : ∀ p, memFoot ma h x p → ¬ InRegions (pageRegs h.pg x.pages) p →
      ¬ InRange (ma + 760#64) 4 p → d'.get? p = d.get? p)
    {cells' : Nat → Cell}
    (hcells : ∀ k < pageCells * x.pages, CellAt d' (cellAddr h.pg k) (cells' k))
    (hfresh : ∀ k, pageCells * x.pages ≤ k → cells' k = Cell.unwritten)
    (hlinked : ∀ k, (cells' k).state = .linked → k < x.used)
    {cnt : Nat} (hcnt : WordAt d' (ma + 760#64) 4 cnt) :
    MemFullAt d' ma h { x with cells := cells', counts := cnt } := by
  have hnwM : NoWrap ma memBytes := hD.1 _ List.mem_cons_self
  have restB : ∀ {r}, r ∈ h.rest x → r ∈ h.blocks x := fun hr ↦
    (h.blocks_perm x).mem_iff.mpr (List.mem_append_right _ hr)
  have pageB : ∀ {q}, q ∈ pageRegs h.pg x.pages → q ∈ (ma, memBytes) :: h.blocks x := fun hq ↦
    List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq))
  -- A byte of a region of the `Mem` but its pages is not a page's.
  have notPage : ∀ r ∈ (ma, memBytes) :: h.rest x, ∀ p, InRange r.1 r.2 p →
      ¬ InRegions (pageRegs h.pg x.pages) p := fun r hr p hp ⟨q, hq, hpq⟩ ↦
    not_inRange_of_apart' (hD.1 q (pageB hq)) (hD.1 r (by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (restB hr))) (pages_apart hD hq hr) hpq hp
  have hc760 : ∀ {p}, InRange (ma + 760#64) 4 p → InRange ma memBytes p := fun hc ↦
    inRange_of_off (o := 760) (k := 4) hnwM (by decide) hc
  have agB : ∀ b ∈ h.rest x, AgreeAt d d' b.1 b.2 := fun b hb ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨b, List.mem_cons_of_mem _ (restB hb), hp⟩)
      (notPage b (List.mem_cons_of_mem _ hb) p hp) fun hc ↦
      not_inRange_of_apart' hnwM (hD.1 b (List.mem_cons_of_mem _ (restB hb)))
        ((List.pairwise_cons.mp hD.2).1 b (restB hb)) (hc760 hc) hp
  have agM : AgreeAt d d' ma 760 := AgreeAt.of_inRange fun p hp ↦ by
    have hp' : InRange ma memBytes p := inRange_of_off (o := 0) (k := 760) hnwM (by decide)
      (by simpa using hp)
    exact hag p (.inl ⟨_, List.mem_cons_self, hp'⟩) (notPage _ List.mem_cons_self p hp') fun hc ↦
      not_both_off (o := 0) (k := 760) (o' := 760) (k' := 4) hnwM (by decide) (by decide)
        (.inl le_rfl) (by simpa using hp) hc
  have hM := H.mem
  -- The links' control bytes and full buckets.
  have tLinks : AgreeAt d d' h.ctrl (h.t.mask + 16) ∧
      ∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 →
        AgreeAt d d' (h.ctrl - BitVec.ofNat 64 (32 * (i + 1))) 32 :=
    table_agree (fun hm ↦ agB (h.ctrl - BitVec.ofNat 64 (32 * (h.t.mask + 1)),
        32 * (h.t.mask + 1) + h.t.mask + 1 + 16) (by
        simp [MemHdrs.rest, ProverAsm.Runtime.HashTable.block, hm, ctrlOff_of_dvd (show 32 % 16 = 0
          by decide)]))
      fun hm ↦ ⟨AgreeAt.of_inRange fun p hp ↦ hag p (.inr ⟨hm, hp⟩)
          (fun ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' (hE hm).1 (hD.1 q (pageB hq))
            (hEp hm q (List.mem_cons_of_mem _ hq)) hp hpq)
          fun hc ↦ not_inRange_of_apart' (hE hm).1 hnwM (hEp hm _ List.mem_cons_self) hp (hc760 hc),
        static_ctrl (hE hm).2 hM.links.hdr.ctrlBytes⟩
  obtain ⟨lvh, hlv, hlvh⟩ := H.linkVecs
  have hvecs : VecsAgree d d' h.ctrl h.t := fun i hi hf v hv ↦ by
    have hvv := vecHdr_unique (hlvh i hi hf).1 hv
    refine vec_agree (fun b hb ↦ agB b ?_) hv.2.2.2
    rw [← hvv] at hb
    simp only [MemHdrs.rest, List.mem_append, hlv, linkBlocks, List.mem_flatMap, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    exact .inl (.inl (.inr ⟨i, ⟨by omega, hf⟩, hb⟩))
  have hpt : AgreeAt d d' h.pt.ptr (8 * x.pages) :=
    vec_agree (fun b hb ↦ agB b (by simp [MemHdrs.rest, hb])) hM.pages.le
  refine {
    mem := {
      pages := {
        hdr := ⟨wAgree0 hM.pages.hdr.1 agM (by decide), wAgreeLit 8 hM.pages.hdr.2 agM (by decide)⟩
        len := wAgreeLit 16 hM.pages.len agM (by decide)
        le := hM.pages.le
        ptr := fun i hi ↦ wAgreeOff (hM.pages.ptr i hi) hpt (by have hi' : i < x.pages := hi; omega)
        cell := hcells }
      links := SegWalk.LinksAt.agree hM.links (agM.sub (o := 696) (by decide)) tLinks.1 tLinks.2
        hvecs
      used := wAgreeLit 736 hM.used agM (by decide)
      usedLe := hM.usedLe
      counts := hcnt }
    fresh := hfresh
    linkedLt := hlinked
    linksGen := SegWalk.GenTableAt.agree H.linksGen
      (fun _ _ ↦ by simp [ProverAsm.Runtime.HashTable.enc32, ProverAsm.Runtime.HashTable.u32Bytes])
      (agM.sub (o := 696) (by decide)) tLinks.1 tLinks.2
    ptCap := H.ptCap
    linkVecs := ⟨lvh, hlv, fun i hi hf ↦ ⟨SegWalk.VecHdrAt.agree (hlvh i hi hf).1
      ((tLinks.2 i hi hf).sub (o := 8) (by decide)), (hlvh i hi hf).2⟩⟩
    gpow := GPowAt.of_agree H.gpow fun p hp ↦ by
      rcases hp with hp | ⟨r, hr, hp⟩
      · exact (agM.sub (o := 48) (by decide)).get hp
      · exact (agB r (by simp [MemHdrs.rest, hr])).get hp
    inv := H.inv
    reads := ⟨SegWalk.VecHdrAt.agree H.reads.1 (agM.sub (o := 24) (by decide)), fun i hi ↦
      wAgreeOff (o := 4 * i) (H.reads.2 i hi)
        (vec_agree (size := 4) (fun b hb ↦ agB b (by simp [MemHdrs.rest, hb])) H.reads.1.2.2.2)
        (by have hi' : i < x.unwrittenReads.size := hi; omega)⟩ }

/-- **One cell stored**: memory changed only in cell `c`'s 32 bytes, which hold `y`, holds the `Mem`
with cell `c` `y`. -/
theorem MemFullAt.setCell (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    {c : Nat} (hc : c < pageCells * x.pages)
    (hag : ∀ p, ¬ InRange (cellAddr h.pg c) 32 p → d'.get? p = d.get? p)
    {y : Cell} (hy : CellAt d' (cellAddr h.pg c) y) (hyl : y.state = .linked → c < x.used) :
    MemFullAt d' ma h (x.setCell c y) := by
  have hnwP : ∀ k < pageCells * x.pages, NoWrap (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    hD.1 _ (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ (page_mem hk))))
  have hnwM : NoWrap ma memBytes := hD.1 _ List.mem_cons_self
  have hcnt : WordAt d' (ma + 760#64) 4 x.counts := wAgree0 H.mem.counts (AgreeAt.of_inRange
    fun p hp ↦ hag p fun hc' ↦ not_inRange_of_apart' (hnwP c hc) hnwM
      (pages_apart hD (page_mem hc) List.mem_cons_self) (cell_in_page (hnwP c hc) hc')
      (inRange_of_off (o := 760) (k := 4) hnwM (by decide) hp)) le_rfl
  refine H.agree_cells hD hE hEp (fun p _ hp _ ↦ hag p fun hc' ↦ hp
    ⟨_, page_mem hc, cell_in_page (hnwP c hc) hc'⟩) (fun k hk' ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    hcnt
  rotate_left
  · have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte]
    exact H.fresh k hk
  · by_cases hkc : k = c
    · subst hkc; simp only [↓reduceIte] at hk; exact hyl hk
    · simp only [hkc, ↓reduceIte] at hk; exact H.linkedLt k hk
  by_cases hkc : k = c
  · subst hkc; simpa [ProverAsm.Model.Execute.Mem.setCell] using hy
  · simp only [hkc, ↓reduceIte]
    refine SegWalk.CellAt.agree (H.mem.pages.cell k hk') (AgreeAt.of_inRange fun p hp ↦
      hag p fun hpc ↦ ?_)
    -- Two cells' bytes: on two pages, the pages are apart; on one, their offsets are.
    by_cases hpg : k / pageCells = c / pageCells
    · have hnw := hnwP c hc
      unfold cellAddr at hp hpc
      rw [hpg] at hp
      refine not_both_off (o := cellBytes * (k % pageCells)) (k := 32)
        (o' := cellBytes * (c % pageCells)) (k' := 32) hnw ?_ ?_ ?_ hp hpc
      · unfold cellBytes pageBytes cellBytes pageCells
        have := Nat.mod_lt k (show 0 < 65536 by decide); omega
      · unfold cellBytes pageBytes cellBytes pageCells
        have := Nat.mod_lt c (show 0 < 65536 by decide); omega
      · have hm : k % pageCells ≠ c % pageCells := fun e ↦ hkc (by
          rw [← Nat.div_add_mod k pageCells, ← Nat.div_add_mod c pageCells, hpg, e])
        unfold cellBytes; omega
    · have hap : Apart (h.pg (k / pageCells)) pageBytes (h.pg (c / pageCells)) pageBytes := by
        have hP := (List.pairwise_append.mp ((h.blocks_perm x).pairwise
          (List.pairwise_cons.mp hD.2).2 fun hab ↦ apart_symm hab)).1
        unfold pageRegs at hP
        rw [List.pairwise_map] at hP
        have hk1 : k / pageCells < x.pages := by
          rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk'
        have hc1 : c / pageCells < x.pages := by
          rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hc
        have hget := List.pairwise_iff_getElem.mp hP
        rcases Nat.lt_or_gt_of_ne hpg with hlt | hlt
        · have := hget _ _ (by simpa using hk1) (by simpa using hc1) hlt
          simpa only [List.getElem_range] using this
        · have := hget _ _ (by simpa using hc1) (by simpa using hk1) hlt
          exact apart_symm (by simpa only [List.getElem_range] using this)
      exact not_inRange_of_apart' (hnwP k hk') (hnwP c hc) hap (cell_in_page (hnwP k hk') hp)
        (cell_in_page (hnwP c hc) hpc)

end


/-! ## The store's bytes -/

public section store
variable [Kraken.Labels] {env : NativeRustcX64.Sym.Env} {S : NativeRustcX64.Sym.SState}
  {m : MachineData}

open NativeRustcX64.Sym in
/-- **The store's bytes**: a walk's leaf whose newest writes to the cell (region `rc`, at `a`) are
the word's three lanes, loaded from the frame (region `0`, offsets `o0`, `o8`, `o16`), and the
state `2` at `28`, its count untouched: the cell holds the word, its count, written. -/
theorem Match.storeCell (hm : Match env S m) {rc : Nat} {a : BitVec 64}
    (hb : env.regions[rc]? = some (a, 32)) {o0 o8 o16 : Nat}
    (h0 : ∀ i < 8, findWrite rc (0 + i) S.mem = some (.load 0 o0 8, i))
    (h8 : ∀ i < 8, findWrite rc (8 + i) S.mem = some (.load 0 o8 8, i))
    (h16 : ∀ i < 8, findWrite rc (16 + i) S.mem = some (.load 0 o16 8, i))
    (hcnt : ∀ i < 4, findWrite rc (24 + i) S.mem = none)
    (hst : findWrite rc 28 S.mem = some (.lit 2, 0))
    {v : E} {x : Cell} (hx : CellAt env.mem0 a x)
    (hv0 : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 o0) 8 v.c0.lane.toNat)
    (hv8 : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 o8) 8 v.c1.lane.toNat)
    (hv16 : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 o16) 8 v.c2.lane.toNat) :
    CellAt m.dmem a { x with word := v, state := .written } := by
  have lane : ∀ {o : Nat} {k : K} (hw : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 o) 8 k.lane.toNat)
      {off : Nat} (hoff : off + 8 ≤ 32)
      (hf : ∀ i < 8, findWrite rc (off + i) S.mem = some (.load 0 o 8, i)),
      WordAt m.dmem (a + BitVec.ofNat 64 off) 8 k.lane.toNat := by
    intro o k hw off hoff hf
    have hB := hm.bytesAt_write hb hoff hf
    have hl : (Sym.load 0 o 8).eval env = BitVec.ofNat 64 k.lane.toNat :=
      ProverAsm.Runtime.X64.Reserve.load_wordAt hw
    rw [hl] at hB
    have := ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes (a := a + BitVec.ofNat 64 off)
      (x := BitVec.ofNat 64 k.lane.toNat) fun i hi ↦ by
        have := hB i (by simpa using hi)
        simpa using this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k.lane.toNat_lt] at this
  have h00 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨?_, lane hv8 (by decide) h8, lane hv16 (by decide) h16, ?_, ?_⟩
  · have := lane hv0 (off := 0) (by decide) h0
    rwa [h00] at this
  · refine ProverAsm.Runtime.WordAt.of_agree hx.count fun i hi ↦ ?_
    rw [addr_add, hm.mem rc a 32 hb (24 + i) (by omega)]
    unfold memByte
    rw [hcnt i hi]
  · have h28 : m.dmem.get? (a + 28#64) = some 2 := by
      have := hm.mem rc a 32 hb 28 (by decide)
      unfold memByte at this
      rw [hst] at this
      rw [this]
      simp [Sym.eval, Sym.byteOf]
    exact SegWalk.wordAt1_of h28

end store


/-! ## The `Mem`'s regions among the loop's -/

public section loop
variable [Host] {c : Ctx} {s : LS} {d : DataMem}

/-- The loop's regions but the `Mem`'s. -/
def LS.otherRegs (c : Ctx) (s : LS) : List Region :=
  [c.frameReg, (c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++ s.otherBlocks

omit [Host] in
/-- The loop's regions are the `Mem`'s and the others. -/
theorem LS.regions_perm (c : Ctx) (s : LS) :
    List.Perm (s.regions c) (((c.ma, memBytes) :: s.hm.blocks s.mem) ++ LS.otherRegs c s) := by
  rw [LS.regions, LS.blocks_eq]
  exact List.perm_iff_count.mpr fun a ↦ by
    simp only [Ctx.fixedRegs, LS.otherRegs, List.count_append, List.count_cons, List.cons_append,
      List.nil_append]
    omega

/-- **A region of the `Mem` and another of the loop's are apart.** -/
theorem Held.mem_other_apart (H : Held c s d) {x o : Region}
    (hx : x ∈ (c.ma, memBytes) :: s.hm.blocks s.mem) (ho : o ∈ LS.otherRegs c s) :
    Apart x.1 x.2 o.1 o.2 :=
  (List.pairwise_append.mp ((LS.regions_perm c s).pairwise H.disj.2 fun h ↦ Hints.apart_symm h)).2.2
    x hx o ho

omit [Host] in
/-- A region of the `Mem` is one of the loop's. -/
theorem LS.mem_regions_of_mem {x : Region} (hx : x ∈ (c.ma, memBytes) :: s.hm.blocks s.mem) :
    x ∈ s.regions c :=
  (LS.regions_perm c s).mem_iff.mpr (List.mem_append_left _ hx)

omit [Host] in
/-- Another region is one of the loop's. -/
theorem LS.mem_regions_of_other {o : Region} (ho : o ∈ LS.otherRegs c s) : o ∈ s.regions c :=
  (LS.regions_perm c s).mem_iff.mpr (List.mem_append_right _ ho)

/-- **What `Held` reads besides the `Mem` is off the `Mem`'s regions.** -/
theorem Held.readsX_not_mem (H : Held c s d) {p : BitVec 64} (hp : HeldReadsX c s p) :
    ¬ InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := by
  rintro ⟨x, hx, hpx⟩
  have hxR := LS.mem_regions_of_mem hx
  have hnwx := H.disj.1 x hxR
  have other : ∀ o ∈ LS.otherRegs c s, ¬ InRange o.1 o.2 p := fun o ho hpo ↦
    not_inRange_of_apart' hnwx (H.disj.1 o (LS.mem_regions_of_other ho)) (H.mem_other_apart hx ho)
      hpx hpo
  have hfr : c.frameReg ∈ LS.otherRegs c s := List.mem_append_left _ List.mem_cons_self
  have slot : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → InRange (c.slot o) n p → False := by
    intro o n hon hp'
    have e := c.slot_add o 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e
    exact other _ hfr (Hints.inRange_sub (o := o + 8) hon (e ▸ hp'))
  unfold HeldReadsX at hp
  rcases hp with hp | hp | hp | hp | hp | hp | ⟨hm0, hp⟩ | hp | hp | ⟨q, hq, hp⟩ | hp
  · exact slot (o := 92) (n := 4) (by decide) hp
  · exact slot (o := 956) (n := 4) (by decide) hp
  · have hle : 1488 + 8 + 192 ≤ frameBytes := by unfold frameBytes walkFrame; omega
    have hr : c.rows = c.slot 1488 := rfl
    rw [hr] at hp
    exact slot hle hp
  · exact other (c.ra, runBytes) (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) hp
  · exact other (c.la, 24) (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hp
  · obtain ⟨b, hb, hpb⟩ := hp
    exact other b (List.mem_append_right _ hb) hpb
  · have hl := H.mem.mem.links.hdr
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hl.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, -, -, -, hap⟩ := H.empty.1 s.hm.ctrl hl.ptr hmask
    exact not_inRange_of_apart' hnw hnwx (hap x hxR) hp hpx
  · exact H.reads p ⟨x, hxR, hpx⟩ hp
  · obtain ⟨hT, hTb⟩ := H.offTable x hxR
    rcases hp with hp | ⟨hb, htb, b, hbm, hp⟩
    · exact not_inRange_of_apart' hnwx H.table.2.1 hT hpx hp
    · have hT := H.table.2.2.2.2
      rw [htb] at hT
      exact not_inRange_of_apart' hnwx (hT.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hbm))
        (hTb hb htb b hbm) hpx hp
  · exact not_inRange_of_apart' hnwx (H.roOk q hq).2.1 (H.ro x hxR q hq) hpx hp
  · exact H.err_off hxR hpx hp


/-- What `Held` reads besides the `Mem` is among what it reads. -/
theorem heldReadsX_sub {p : BitVec 64} (hp : HeldReadsX c s p) : HeldReads c s p := by
  unfold HeldReadsX at hp
  unfold HeldReads
  rcases hp with hp | hp | hp | hp | hp | ⟨b, hb, hpb⟩ | ⟨hm0, hp⟩ | hp | hp | hp | hp
  · exact .inl hp
  · exact .inr (.inl hp)
  · exact .inr (.inr (.inl hp))
  · exact .inr (.inr (.inr (.inr (.inl hp))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, by
      rw [LS.blocks_eq]; exact List.mem_append_right _ hb, hpb⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hp))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))))

/-- A byte of the `Mem`'s regions is in none of the frame's locals. -/
theorem Held.mem_not_slot (H : Held c s d) {p : BitVec 64}
    (hp : InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p) : ¬ slotBytes c p := by
  intro hs
  obtain ⟨x, hx, hpx⟩ := hp
  have hnwF : NoWrap (c.R - 8#64) frameBytes := H.disj.1 c.frameReg (List.mem_append_left _
    List.mem_cons_self)
  obtain ⟨r, hr, h1, h2⟩ := local_range (hl := false) hnwF (.inl hs)
  have hle := localRanges_le false r hr
  have hpf : InRange (c.R - 8#64) frameBytes p := by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF]; omega
  exact not_inRange_of_apart' (H.disj.1 x (LS.mem_regions_of_mem hx)) hnwF
    (H.mem_other_apart hx (List.mem_append_left _ List.mem_cons_self)) hpx hpf

/-- **The loop's state with a new `Mem` value** in the same blocks: memory changed only in frame
bytes off what `Held` reads and off the locals, and in the `Mem`'s regions, which hold `x`. -/
theorem On.of_mem {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∨
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p)
    {x : ProverAsm.Model.Execute.Mem GPow} (hM : MemFullAt m'.dmem c.ma s.hm x)
    (hb : s.hm.blocks x = s.hm.blocks s.mem)
    (hprog : ∀ p, InRange (c.ma + 728#64) 8 p → m'.dmem.get? p = m.dmem.get? p) :
    On c { s with mem := x } L m' := by
  have H := h.held
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hreg : ∀ p, W p → InRegions (s.regions c) p := fun p hw ↦ by
    rcases hW p hw with ⟨hf, -⟩ | ⟨x, hx, hpx⟩
    · exact ⟨_, hfrR, hf⟩
    · exact ⟨x, LS.mem_regions_of_mem hx, hpx⟩
  have hf := h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hreg p hw)
  -- A range apart from the loop's regions agrees.
  have hfr : ∀ (a : BitVec 64) (n : Nat), (∀ r ∈ s.regions c, Apart a n r.1 r.2) → NoWrap a n →
      ∀ p, InRange a n p → m'.dmem.get? p = m.dmem.get? p := fun a n hap hnw p hp ↦
    hs p fun hw ↦ by
      obtain ⟨r, hr', hpr⟩ := hreg p hw
      exact not_inRange_of_apart' hnw (H.disj.1 r hr') (hap r hr') hp hpr
  -- The blocks are off the callees' stack.
  have hG : ∀ p, InRegions s.blocks p → ¬ scratchRet m (c.S + 8) p := by
    rintro p ⟨b, hbm, hpb⟩ hsc
    have hT := h.rt.1
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hT.1 hT.2.1, h.rsp] at hsc
    have hbR : b ∈ s.regions c := List.mem_append_right _ hbm
    have hnwb := H.disj.1 b hbR
    have hap1 := H.stack.1 b (List.mem_append_left _ hbm)
    have hap2 := H.disj.2
    have hapF : Apart b.1 b.2 c.frameReg.1 c.frameReg.2 := by
      have := (List.pairwise_cons.mp (show List.Pairwise _ (c.frameReg :: (c.fixedRegs.tail ++
        s.blocks)) from hap2)).1 b (List.mem_append_right _ hbm)
      exact Hints.apart_symm this
    have hnwF : NoWrap (c.R - 8#64) frameBytes := H.disj.1 c.frameReg hfrR
    unfold NoWrap at hnwb hnwF
    unfold Apart at hap1 hapF
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwb] at hpb
    have hS : c.S + 8 ≤ c.R.toNat := by rw [← h.rsp]; exact hT.1
    have e1 : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS
    have e2 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    simp only [Ctx.frameReg] at hapF hnwF
    rw [e1] at hap1
    rw [e2] at hapF hnwF
    have : frameBytes = walkFrame + 8 := rfl
    have : walkFrame = 2688 := rfl
    omega
  obtain ⟨hc, hv, hvo, hco⟩ := h.consts
  refine ⟨hrsp, h.align, hdf, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hf hr (le_refl _) hG,
    ⟨?_, ?_, ?_, hco⟩, ?_, H.of_mem hk hM hb hprog fun p hp ↦ hs p fun hw ↦ ?_,
    h.slots.of_agree fun p hp ↦ hs p fun hw ↦ ?_⟩
  · exact Hints.HintsConsts.of_agree hc (fun p hp ↦ by
      rcases hp with ⟨l, hl, hp⟩ | hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).1 l hl) (hc.1 l hl).2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).2) hc.2.2.1 p hp)
      h.rt.1.1 (by rw [hr]; exact h.rt.1.1) (by rw [hr]) (by rw [hr])
  · exact ⟨hv.1.of_agree fun i hi ↦ hfr _ _ (fun r hr ↦ H.vtable r hr) hv.2 _
      (Hints.inRange_off0 hi), hv.2⟩
  · unfold Hints.VtableOffStack Hints.ConstArea; rw [hr]; exact hvo
  · unfold Hints.TableOffStack Hints.TableBlocksOffStack; rw [hr]; exact h.tableOff
  · rcases hW p hw with ⟨-, hn, -⟩ | hmr
    · exact hn (heldReadsX_sub hp)
    · exact H.readsX_not_mem hp hmr
  · rcases hW p hw with ⟨-, -, hn⟩ | hmr
    · exact hn hp
    · exact H.mem_not_slot hmr hp

end loop

end ProverX64V3Clmul.Execute.WalkMem
