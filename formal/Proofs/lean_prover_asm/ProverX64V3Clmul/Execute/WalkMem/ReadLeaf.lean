module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell
public import ProverX64V3Clmul.Execute.WalkMem.E2.Store
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the cell's store, from any leaf

`walk::<Mem>` inlines `Machine::read(a)` of a covered cell (`execute.rs:674`) in two stores: the
cell's count one more (`u32` at `24`), its state `written` (`2`, the byte at `28`) and `counts`
their maximum (`u32` at the `Mem`'s `760`) first; then, for a cell not written, `a` pushed on the
unwritten reads. Between them the `Mem` is `readMid x a` (`read_eq_readMid`).

- `MemFullAt.readMid`: memory changed, on what `MemFullAt` reads, only in the cell's count and
  state and in `counts`, which hold the new values, holds `readMid x a`.
- `MemFullAt.agree_reads`: memory that agrees on the `Mem`'s footprint but the unwritten reads'
  header (`24`–`48`) and block holds the `Mem` with the reads the new header holds (the second
  store's push).
- `On.read_leaf`: a leaf of any walk from `E3.cellEx`'s environment (regions `5`, the page's
  entry, and `6`, the cell) that made the first store and spilled only frame bytes off what `Held`
  reads and off the fixed locals (`slotFree`: the iteration's locals an op handler may reuse)
  holds the loop with the `Mem` `readMid`. The handlers'
  reads (`Xor`/`Mul`'s two, `Jump`'s three, `Deref`'s) each give their leaf's facts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells stateCode)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree0 wAgreeLit)
open ProverX64V3Clmul.Hints (inRange_sub)

@[expose] public section

/-! ## The model -/

/-- **The `Mem` between the read's stores**: cell `a`'s count one more and its state `written`,
`counts` their maximum; the unwritten reads as before. -/
def readMid (x : Mem GPow) (a : Nat) : Mem GPow :=
  { (x.read a).2.2 with unwrittenReads := x.unwrittenReads }

section
variable {x : Mem GPow} {a : Nat}

/-- `readMid` of a covered cell, field by field. -/
theorem readMid_of_lt (h : a < x.used) :
    readMid x a = { x with
      cells := fun i ↦ if i = a then { x.cells a with state := .written, count := (x.cells a).count + 1 }
        else x.cells i
      counts := max x.counts ((x.cells a).count + 1) } := by
  unfold readMid
  rw [read_of_lt h]

/-- **The read of a covered cell** is `readMid` with `a` pushed if it was not written. -/
theorem read_eq_readMid (h : a < x.used) :
    (x.read a).2.2 = { readMid x a with unwrittenReads :=
      if (x.cells a).state = .written then x.unwrittenReads else x.unwrittenReads.push a } := by
  unfold readMid
  rw [read_of_lt h]

/-- `readMid` keeps the pages and the g-powers, so the `Mem`'s blocks. -/
theorem blocks_readMid (hm : MemHdrs) (h : a < x.used) : hm.blocks (readMid x a) = hm.blocks x := by
  rw [readMid_of_lt h]
  rfl

end

/-! ## In memory -/

section
variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- **One cell read, its first store**: memory changed, on what `MemFullAt` reads (`memFoot`), only
in cell `c`'s count and state and in the `Mem`'s largest count, which hold the new values, holds
`readMid x c`. -/
theorem MemFullAt.readMid (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    {c : Nat} (hc : c < x.used)
    (hag : ∀ p, memFoot ma h x p → ¬ InRange (cellAddr h.pg c + 24#64) 5 p →
      ¬ InRange (ma + 760#64) 4 p → d'.get? p = d.get? p)
    (hw : WordAt d' (cellAddr h.pg c + 24#64) 4 ((x.cells c).count + 1))
    (hst : WordAt d' (cellAddr h.pg c + 28#64) 1 2)
    (hmax : WordAt d' (ma + 760#64) 4 (max x.counts ((x.cells c).count + 1))) :
    MemFullAt d' ma h (WalkMem.readMid x c) := by
  have hcp : c < pageCells * x.pages := Nat.lt_of_lt_of_le hc H.mem.usedLe
  have hnwP : ∀ k < pageCells * x.pages, NoWrap (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    hD.1 _ (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ (page_mem hk))))
  have hcntIn : ∀ p, InRange (cellAddr h.pg c + 24#64) 5 p → InRange (cellAddr h.pg c) 32 p :=
    fun p hp ↦ inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (ma + 760#64) 4 p → InRange ma memBytes p :=
    fun p hp ↦ inRange_sub (o := 760) (by decide) hp
  -- A byte of a cell is the `Mem`'s footprint.
  have hfoot : ∀ k < pageCells * x.pages, ∀ p, InRange (cellAddr h.pg k) 32 p → memFoot ma h x p :=
    fun k hk p hp ↦ by
      obtain ⟨q, hq, hpq⟩ := cell_inPages hD hk hp
      exact .inl ⟨q, List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
        (List.mem_append_left _ hq)), hpq⟩
  -- A byte of a cell other than `c`, or of `c` off its count and state, kept.
  have hcell : ∀ k < pageCells * x.pages, ∀ p, InRange (cellAddr h.pg k) 32 p →
      (k = c → ¬ InRange (cellAddr h.pg c + 24#64) 5 p) → d'.get? p = d.get? p := by
    intro k hk p hp hkc
    refine hag p (hfoot k hk p hp) (fun h1 ↦ ?_)
      (fun h2 ↦ page_not_mem hD (cell_inPages hD hk hp) (hmaxIn p h2))
    by_cases he : k = c
    · exact hkc he h1
    · have hap := cells_apart (hm := h) (x := x) (pages_disjoint hD) hk hcp he
      exact KeccakGkr.not_inRange_of_apart' (cellAddr_noWrap (hnwP k hk) hk)
        (cellAddr_noWrap (hnwP c hcp) hcp) hap hp (hcntIn p h1)
  rw [readMid_of_lt hc]
  refine H.agree_cells hD hE hEp (fun p hf hp h2 ↦ hag p hf (fun h1 ↦ hp (cell_inPages hD hcp
    (hcntIn p h1))) h2) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) hmax
  · by_cases he : k = c
    · subst he
      have hy := H.mem.pages.cell k hk
      have ha : AgreeAt d d' (cellAddr h.pg k) 24 := AgreeAt.of_inRange fun p hp ↦
        hcell k hk p (inRange_mono (by decide) hp) fun _ h1 ↦ by
          have hnw := cellAddr_noWrap (hnwP k hk) hk
          rw [inRange_off_iff (M := 32) hnw (by decide)] at h1
          have hnw24 : NoWrap (cellAddr h.pg k) 24 := by unfold NoWrap at hnw ⊢; omega
          have := (inRange_nw_iff hnw24).mp hp
          omega
      simp only [↓reduceIte]
      exact ⟨wAgree0 hy.c0 ha (by decide), wAgreeLit 8 hy.c1 ha (by decide),
        wAgreeLit 16 hy.c2 ha (by decide), hw, hst⟩
    · simp only [he, ↓reduceIte]
      exact SegWalk.CellAt.agree (H.mem.pages.cell k hk)
        (AgreeAt.of_inRange fun p hp ↦ hcell k hk p hp fun h' ↦ absurd h' he)
  · have := H.fresh k hk
    have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte, this]
  · by_cases he : k = c
    · subst he
      simp only [↓reduceIte] at hk
      exact absurd hk (by decide)
    · simp only [he, ↓reduceIte] at hk; exact H.linkedLt k hk

end

/-! ## The unwritten reads' header and block -/

section
open ProverX64V3Clmul.Execute.SegRun (MemAt PagesAt LinksAt)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt.get wAgreeOff vec_agree vecHdr_unique ctrlOff_of_dvd
  table_agree static_ctrl inRange_of_off not_both_off VecsAgree)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints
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

/-! ## From a walk's leaf -/

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The read's first store, from a leaf**: from the loop at `s` at `m`, the cell `a` below `used`
(its count below `u32::MAX`), a leaf of a walk from `E3.cellEx`'s environment, RSP back at `R`,
whose writes lie in frame ranges `lim` (off what `Held` reads and off the fixed locals: `slotFree`;
the iteration's locals an op handler may reuse) and in the cell's count and state and `counts`:
the count `tc` (one more, as `htc` evaluates it), the state `2`, `counts` `tm` (their maximum,
`htm`, in the walk's environment). The loop holds the `Mem` `readMid`; a step; the fixed locals
kept; the frame off `lim` kept. -/
theorem On.read_leaf {m m' : MachineData} (h : On c s L m) {a : Nat} (ha : a < s.mem.used)
    (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m (E3.cellEx s.hm a) [5] ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S (lim ++ [(2, 760, 764), (6, 24, 29)]) = true)
    (hok : slotFree [5] lim = true) (hfr : lim.all (fun q ↦ q.1 == 0) = true)
    {tc tm : Sym}
    (hwc : ∀ i < 4, findWrite 6 (24 + i) S.mem = some (tc, i))
    (htc : ∀ {env : Env} {u : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      tc.eval env = BitVec.ofNat 64 (u + 1))
    (hst : findWrite 6 28 S.mem = some (.lit 2, 0))
    (hwm : ∀ i < 4, findWrite 2 (760 + i) S.mem = some (tm, i))
    (htm : ∀ {u v : Nat}, (c.env m (E3.cellEx s.hm a) [5] ret).load 6 24 4 = BitVec.ofNat 64 u →
      u + 1 < 2 ^ 32 → (c.env m (E3.cellEx s.hm a) [5] ret).load 2 760 4 = BitVec.ofNat 64 v →
      v < 2 ^ 32 → tm.eval (c.env m (E3.cellEx s.hm a) [5] ret) = BitVec.ofNat 64 (max v (u + 1))) :
    On c { s with mem := readMid s.mem a } L m' ∧
      Step c s { s with mem := readMid s.mem a } [] m m' ∧ KeepsSlots c m m' ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW (c.env m (E3.cellEx s.hm a) [5] ret) lim p →
        m'.dmem.get? p = m.dmem.get? p := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le ha H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  set env := c.env m (E3.cellEx s.hm a) [5] ret with henv
  have hwf : env.WFRo := E3.On.cell_wf h hpg ret
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a [5] ret
  have hb0r : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2r : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hb6r : env.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  have hcell := H.mem.mem.pages.cell a hpg
  have hcnt4 : env.load 6 24 4 = BitVec.ofNat 64 (s.mem.cells a).count := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.count
  have hcs32 : s.mem.counts < 2 ^ 32 := E1.wordAt_lt H.mem.mem.counts
  have hmax4 : env.load 2 760 4 = BitVec.ofNat 64 s.mem.counts := E3.mem_load (o := 760) H.mem.mem.counts
  have hnw := h.frame_noWrap
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hnwPg := (H.live _ (E3.page_block hpg)).2.2
  have hnwC : NoWrap (cellAddr s.hm.pg a) 32 := hwf.noWrap 6 _ _ hb6r
  have hs := hm.sameOutside_within hwf hww
  -- The three words written.
  have hwc' : WordAt m'.dmem (cellAddr s.hm.pg a + 24#64) 4 ((s.mem.cells a).count + 1) := by
    have := E3.wordAt_of_write hm hb6r (o := 24) (n := 4) (by decide) hwc (by
      rw [htc hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [htc hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)] at this
  have hst' : WordAt m'.dmem (cellAddr s.hm.pg a + 28#64) 1 2 := by
    have := E3.wordAt_of_write hm hb6r (o := 28) (n := 1) (v := .lit 2) (by decide)
      (fun i hi ↦ by obtain rfl : i = 0 := by omega
                     exact hst) (by show (BitVec.ofNat 64 2).toNat < 256 ^ 1; decide)
    simpa [Sym.eval] using this
  have hwm' : WordAt m'.dmem (c.ma + 760#64) 4 (max s.mem.counts ((s.mem.cells a).count + 1)) := by
    have hlt : max s.mem.counts ((s.mem.cells a).count + 1) < 2 ^ 32 := by omega
    have := E3.wordAt_of_write hm hb2r (o := 760) (n := 4) (by decide) hwm (by
      rw [htm hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [htm hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)] at this
  -- The frame ranges of `lim`.
  have hspill := h.spills_okS (ex := E3.cellEx s.hm a) (ret := ret) hok
  have hlimF : ∀ p, limW env lim p → InRange (c.R - 8#64) frameBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    have hq0 : q.1 = 0 := by
      have := List.all_eq_true.mp hfr q hq
      simpa using this
    have hqF : q.2.2 ≤ frameBytes := by
      simp only [slotFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hok
      rcases hok.2 q hq with ⟨⟨-, hF⟩, -⟩ | ⟨⟨h2', -⟩, -⟩
      · exact hF
      · omega
    rw [hq0, hb0r, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
    omega
  -- A written byte: a spill, or the `Mem`'s (`counts`, or the cell's count and state).
  have hcellIn : ∀ p, InRange (cellAddr s.hm.pg a + 24#64) 5 p → InRange (cellAddr s.hm.pg a) 32 p :=
    fun p hp ↦ inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (c.ma + 760#64) 4 p → InRange c.ma memBytes p :=
    fun p hp ↦ inRange_sub (o := 760) (by decide) hp
  have hinW : ∀ p, limW env (lim ++ [(2, 760, 764), (6, 24, 29)]) p →
      limW env lim p ∨ InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a + 24#64) 5 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb2r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right; left
      have hnwM' := hnwM
      unfold NoWrap at hnwM'
      have hM : memBytes = 768 := rfl
      have ht : (c.ma + 760#64).toNat = c.ma.toNat + 760 :=
        KeccakGkr.toNat_add_of_lt (i := 760) (by omega)
      simp only at h1 h2
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right; right
      have hnwC' := hnwC
      unfold NoWrap at hnwC'
      have ht : (cellAddr s.hm.pg a + 24#64).toNat = (cellAddr s.hm.pg a).toNat + 24 :=
        KeccakGkr.toNat_add_of_lt (i := 24) (by omega)
      simp only at h1 h2
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
  have hInM : ∀ p, InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a + 24#64) 5 p →
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := by
    rintro p (h1 | h1)
    · exact ⟨_, List.mem_cons_self, hmaxIn p h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (mem_blocks_page hpgi), cell_in_page hnwPg (hcellIn p h1)⟩
  -- The frame is apart from the `Mem`'s regions and from the empty links' group.
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ :=
    List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  have hFo : c.frameReg ∈ others c s := by simp [others]
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have frameNotM : ∀ p, InRange (c.R - 8#64) frameBytes p →
      ¬ InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := by
    rintro p hp ⟨r, hr, hpr⟩
    exact not_inRange_of_apart (hcross _ hFo _ hr) hnw
      (H.disj.1 r ((regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr))) hp hpr
  have frameNotFoot : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ memFoot c.ma s.hm s.mem p := by
    rintro p hp (hpM | ⟨hm0, hpc⟩)
    · exact frameNotM p hp hpM
    · have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hmask := H.mem.mem.links.hdr.mask
      rw [e, hm0] at hmask
      obtain ⟨hnwE, -, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact not_inRange_of_apart (hapE _ hFr) hnwE hnw hpc hp
  -- **The `Mem`.**
  have e704 : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEG : (s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧ BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF)) ∧
      (s.hm.t.mask = 0 → ∀ q ∈ (c.ma, memBytes) :: pageRegs s.hm.pg s.mem.pages,
        Apart s.hm.ctrl 16 q.1 q.2) := by
    refine ⟨fun hm0 ↦ ?_, fun hm0 q hq ↦ ?_⟩
    · have hmask := H.mem.mem.links.hdr.mask
      rw [e704, hm0] at hmask
      obtain ⟨hnwE, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact ⟨hnwE, hbt⟩
    · have hmask := H.mem.mem.links.hdr.mask
      rw [e704, hm0] at hmask
      obtain ⟨-, -, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      apply hapE
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
      · exact List.mem_append_right _ (LS.mem_blocks.1
          ((s.hm.blocks_perm s.mem).mem_iff.mpr (List.mem_append_left _ hq)))
  have hM : MemFullAt m'.dmem c.ma s.hm (readMid s.mem a) :=
    H.mem.readMid H.memHeld.disj hEG.1 hEG.2 ha (fun p hf h1 h2 ↦ hs p fun hw ↦ by
      rcases hinW p hw with hw | hw | hw
      · exact frameNotFoot p (hlimF p hw) hf
      · exact h2 hw
      · exact h1 hw) hwc' hst' hwm'
  have hblk := blocks_readMid s.hm (x := s.mem) ha
  have hk1 : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hrsp1 : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0r 8).trans (BitVec.sub_add_cancel _ _)
  have hdf1 : m'.df = false := hm.df.trans h.df
  have hW : ∀ p, limW env (lim ++ [(2, 760, 764), (6, 24, 29)]) p →
      (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∨
        InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := fun p hw ↦ by
    rcases hinW p hw with hw | hw
    · exact .inl ⟨hlimF p hw, (hspill p hw).2⟩
    · exact .inr (hInM p hw)
  have hon1 := On.of_mem h hrsp1 hdf1 hk1 hs hW hM hblk fun p hp ↦ hs p fun hw ↦ by
    have hpM : InRange c.ma memBytes p := inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp
    rcases hinW p hw with hw | hw | hw
    · exact frameNotM p (hlimF p hw) ⟨_, List.mem_cons_self, hpM⟩
    · exact SegWalk.not_both_off hnwM (o := 728) (k := 8) (o' := 760) (k' := 4) (by decide)
        (by decide) (by decide) hp hw
    · exact page_not_mem H.memHeld.disj
        ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hpgi, rfl⟩, cell_in_page hnwPg (hcellIn p hw)⟩
        hpM
  have hstep1 := Step.of_mem h hk1 hs (fun p hw ↦ by
    rcases hW p hw with ⟨hf, -⟩ | ⟨r, hr, hpr⟩
    · exact ⟨_, hFr, hf⟩
    · exact ⟨r, (regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr), hpr⟩) hblk
  have hframe : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW env lim p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp hnl ↦ hs p fun hw ↦ by
    rcases hinW p hw with hw | hw
    · exact hnl hw
    · exact frameNotM p hp (hInM p hw)
  refine ⟨hon1, hstep1, fun p hp ↦ hs p fun hw ↦ ?_, hframe⟩
  rcases hinW p hw with hw | hw
  · exact (hspill p hw).2.2 hp
  · have hnw' := hnw
    have hpF : InRange (c.R - 8#64) frameBytes p := by
      have := E3.local_above (hl := false) hnw (.inl hp)
      obtain ⟨hS8, hR⟩ := h.stackN
      have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      unfold NoWrap at hnw'
      have hF : frameBytes = 2696 := rfl
      have hWk : walkFrame = 2688 := rfl
      rw [Runtime.inRange_iff (by omega)] at this
      rw [Runtime.inRange_iff hnw']; omega
    exact frameNotM p hpF (hInM p hw)

end

end ProverX64V3Clmul.Execute.WalkMem
