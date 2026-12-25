module

public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Model

/-!
# A segment's machine after a write to a cell's slot (x86-64)

`Segment::slot`'s cell is either an own cell, in place in memory's pages, or an overlay cell, in
its bucket of the overlay table (`Segment::over`'s result, `RAX`: the bucket's `8`). The code writes
it in place: `read` and `bump` its count, `store` its word and state. `SegMem.setSlot` is that write
in the model.

- `SegFullAt.of_over`: the segment in full with a new overlay, where memory agrees on the segment,
  its other blocks and the empty tables' static groups; `SegFullAt.agree`, with the old;
- `SegHeld.of_full`: the machine from its segment in full in tables of the same blocks;
- `cell_apart`: two cells of the pages are apart;
- `SegHeld.of_pages`: the machine where memory agrees but in the pages, the pages holding the new
  cells;
- `SegHeld.setOwn`: an own cell's 32 bytes rewritten, the machine `s.setSlot c x`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverAsm.Model.Segments (Segment SegMem Over)
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}
omit [Kraken.Labels] in
/-- The segment's blocks before the overlay's. -/
def overBefore (h : SegHdrs) : List Region :=
  h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x

omit [Kraken.Labels] in
/-- The overlay's block (none for the empty table). -/
abbrev overBlock (h : SegHdrs) : List Region := HashTable.block 48 h.x.overCtrl h.x.over.mask

omit [Kraken.Labels] in
/-- The segment's blocks after the overlay's. -/
def overAfter (h : SegHdrs) : List Region :=
  HashTable.block 32 h.x.linkCtrl h.x.links.mask ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv

omit [Kraken.Labels] in
theorem blocks_over (h : SegHdrs) : h.blocks = overBefore h ++ overBlock h ++ overAfter h := by
  simp [SegHdrs.blocks, overBefore, overAfter, List.append_assoc]

omit [Kraken.Labels] in
/-- An allocated table's block, of buckets a multiple of 16 bytes. -/
theorem block_of_dvd {size : Nat} {ctrl : BitVec 64} {mask : Nat} (h16 : size % 16 = 0)
    (hm : mask ≠ 0) : HashTable.block size ctrl mask =
      [(ctrl - BitVec.ofNat 64 (size * (mask + 1)), size * (mask + 1) + mask + 1 + 16)] := by
  simp [HashTable.block, hm, ctrlOff_of_dvd h16]

/-- **The segment in full with a new overlay**: memory that agrees on the segment's bytes, its
blocks but the overlay's and the empty tables' static groups, holding the overlay `t` (both
models) of the map `ov`. -/
theorem SegFullAt.of_over (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hS : AgreeAt d d' sa segBytes) (hB : ∀ b ∈ overBefore h ++ overAfter h, AgreeAt d d' b.1 b.2)
    (hE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16) {t : ProverAsm.Model.Segments.RawTable Over}
    {ov : Nat → Option Over} (hO : OverTableAt d' (sa + 120#64) h.x.overCtrl t ov)
    (hOG : GenTableAt 48 encOver ProverAsm.Model.Segments.foldHash id d' (sa + 120#64)
      h.x.overCtrl t) :
    SegFullAt d' sa { h with x.over := t } { s.seg with overlay := ov } pgt ga n := by
  have agS : ∀ o k, o + k ≤ segBytes → AgreeAt d d' (sa + BitVec.ofNat 64 o) k :=
    fun o k hok ↦ hS.sub hok
  have agS0 : ∀ k, k ≤ segBytes → AgreeAt d d' sa k := fun k hk ↦ hS.sub0 hk
  have hEb := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈ overBefore h ++ overAfter h) →
      (t.mask = 0 → ctrl ∈ emptyCtrls h) →
      (∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) →
      AgreeAt d d' ctrl (t.mask + 16) ∧
        ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
          AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size :=
    fun size ctrl t hb he hc ↦ table_agree (fun hm ↦ hB _ (hb hm)) fun hm ↦
      ⟨hE ctrl (he hm), static_ctrl (hEb ctrl (he hm)) hc⟩
  have hF := H.full
  have hA := hF.seg
  have tSeeds := tab 40 h.x.seedCtrl h.x.seeds
    (fun hm ↦ by simp [overBefore, seedBlock, hm, cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tLinks := tab 32 h.x.linkCtrl h.x.links
    (fun hm ↦ by simp [overAfter, block_of_dvd (show 32 % 16 = 0 by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.links.hdr.ctrlBytes
  obtain ⟨hcg, -⟩ := hF.cache
  have tCache := tab 16 h.cx.ctrl (⟨h.cx.t.mask, h.cx.t.items, h.cx.t.ctrl, fun _ ↦ 0, fun _ ↦ ()⟩ :
      ProverAsm.Model.Segments.RawTable Unit)
    (fun hm ↦ by simp [overAfter, block_of_dvd (show 16 % 16 = 0 by decide) hm])
    (fun hm ↦ by dsimp only at hm; simp [emptyCtrls, hm]) hcg.ctrlBytes
  have inB : ∀ {b : Region}, b ∈ overBefore h ++ overAfter h → AgreeAt d d' b.1 b.2 :=
    fun hb ↦ hB _ hb
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf v hv ↦ by
    obtain ⟨v', hv', hin⟩ := hF.linkVecs.mem i hi hf
    rw [vecHdr_unique hv' hv] at hin
    exact vec_agree (fun b hb ↦ hB b (by simp [overAfter, hin b hb])) hv.2.2.2
  have hSc := Scalars.of_full hF
  exact {
    seg := {
      events := VecHdrAt.agree hA.events (agS0 24 (by decide))
      event := fun i hi ↦ EventAt.agree (hA.event i hi) (vec_elem_agree (fun b hb ↦ inB (by
        simp [overBefore, hb])) hA.events.2.2.2 hi)
      fixups := VecHdrAt.agree hA.fixups (agS 24 24 (by decide))
      fixup := fun i hi ↦ FixupAt.agree (hA.fixup i hi) (vec_elem_agree (fun b hb ↦ inB (by
        simp [overBefore, hb])) hA.fixups.2.2.2 hi)
      pending := VecHdrAt.agree hA.pending (agS 48 24 (by decide))
      seeds := CellTableAt.agree hA.seeds (agS 88 32 (by decide)) tSeeds.1 tSeeds.2
      overlay := hO
      links := LinksAt.agree hA.links (agS 152 32 (by decide)) tLinks.1 tLinks.2 hvecs
      own := ⟨WordAt.of_agree hA.own.1 (agS 224 4 (by decide)),
        WordAt.of_agree hA.own.2.1 (agS 228 4 (by decide)),
        WordAt.of_agree hA.own.2.2.1 (agS 232 4 (by decide)),
        WordAt.of_agree hA.own.2.2.2 (agS 236 4 (by decide))⟩
      next := ⟨WordAt.of_agree hA.next.1 (agS 240 4 (by decide)),
        WordAt.of_agree hA.next.2 (agS 244 4 (by decide))⟩
      used := WordAt.of_agree hSc.used (agS 248 8 (by decide))
      parLo := WordAt.of_agree hSc.parLo (agS 256 4 (by decide))
      counts := WordAt.of_agree hSc.counts (agS 260 4 (by decide))
      abandoned := WordAt.of_agree hSc.abandoned (agS 264 1 (by decide)) }
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide)) tSeeds.1 tSeeds.2
    overGen := hOG
    linksGen := GenTableAt.agree hF.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes]) (agS 152 32 (by decide))
      tLinks.1 tLinks.2
    cache := CacheAt.agree hF.cache (agS 192 32 (by decide)) tCache.1 tCache.2
    pending := PendingAt.agree hF.pending (vec_agree (fun b hb ↦ inB (by
      simp [overBefore, hb])) hA.pending.2.2.2)
    nbump := WordAt.of_agree hSc.nbump (agS 265 1 (by decide))
    linkVecs := LinkVecsIn.agree hF.linkVecs fun i hi hf ↦ (tLinks.2 i hi hf).sub (o := 8) (by decide)
    pages := ⟨WordAt.of_agree hF.pages.1 (agS 72 8 (by decide)),
      WordAt.of_agree hF.pages.2 (agS 80 8 (by decide))⟩
    g := WordAt.of_agree hF.g (agS 184 8 (by decide)) }

/-- **The segment in full where memory agrees** on the segment's bytes, its blocks and the empty
tables' static groups. -/
theorem SegFullAt.agree (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hS : AgreeAt d d' sa segBytes) (hB : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2)
    (hE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16) : SegFullAt d' sa h s.seg pgt ga n := by
  have hO := H.full.seg.overlay
  have tOver := table_agree (size := 48) (ctrl := h.x.overCtrl) (mask := h.x.over.mask) (ctrlB := h.x.over.ctrl)
    (fun hm ↦ hB _ (show (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
        48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈ h.blocks by
      rw [blocks_over, overBlock, block_of_dvd (show 48 % 16 = 0 by decide) hm]; simp))
    fun hm ↦ ⟨hE h.x.overCtrl (by simp [emptyCtrls, hm]),
      static_ctrl (H.empty h.x.overCtrl (by simp [emptyCtrls, hm])).2.2.2.2.2.2 hO.hdr.ctrlBytes⟩
  have hagO : AgreeAt d d' (sa + 120#64) 32 := hS.sub (o := 120) (by decide)
  exact SegFullAt.of_over H hS (fun b hb ↦ hB b (by
      rw [blocks_over]; simp only [List.mem_append] at hb ⊢; tauto)) hE
    (OverTableAt.agree hO hagO tOver.1 tOver.2)
    (GenTableAt.agree H.full.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes]) hagO
      tOver.1 tOver.2)

/-! ## Pages and cells -/

omit [Kraken.Labels] in
/-- The pages' regions are among the machine's. -/
theorem pageRegs_sublist (t : GPow) :
    List.Sublist (pageRegs pg n) (segRegions sa ga pgt n pg h gh t) := by
  unfold segRegions
  exact (((((List.Sublist.refl _).cons _).cons _).cons _).trans
    (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)

omit [Kraken.Labels] in
theorem page_mem {i : Nat} (hi : i < n) (t : GPow) :
    (pg i, cellBytes * pageCells) ∈ segRegions sa ga pgt n pg h gh t :=
  (pageRegs_sublist t).subset (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- **Two pages are apart.** -/
theorem SegHeld.pages_apart (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i j : Nat} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) :
    Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells) := by
  have hp := (H.disj.2.sublist (pageRegs_sublist s.mem.g))
  unfold pageRegs at hp
  rw [List.pairwise_map, List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := hp i j (by simp [hi]) (by simp [hj]) hlt
    simp only [List.getElem_range] at this
    exact this
  · have := hp j i (by simp [hj]) (by simp [hi]) hlt
    simp only [List.getElem_range] at this
    exact Hints.apart_symm this

/-- A cell's address, from its page's. -/
theorem cellAddr_toNat (H : SegHeld σ d sa h s pg pgt ga n gh tb) {k : Nat}
    (hk : k < pageCells * n) :
    (cellAddr pg k).toNat = (pg (k / pageCells)).toNat + cellBytes * (k % pageCells) ∧
      (pg (k / pageCells)).toNat + cellBytes * pageCells ≤ 2 ^ 64 ∧ k / pageCells < n := by
  have hj : k / pageCells < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hk
  have hnw : NoWrap (pg (k / pageCells)) (cellBytes * pageCells) := H.disj.1 _ (page_mem hj _)
  have hm := Nat.mod_lt k (show 0 < pageCells by decide)
  unfold NoWrap at hnw
  refine ⟨?_, hnw, hj⟩
  unfold cellAddr
  have : cellBytes * (k % pageCells) < cellBytes * pageCells := by unfold cellBytes; omega
  rw [toNat_add_of_lt (by omega)]

/-- **Two cells of the pages are apart.** -/
theorem SegHeld.cell_apart (H : SegHeld σ d sa h s pg pgt ga n gh tb) {k c : Nat}
    (hk : k < pageCells * n) (hc : c < pageCells * n) (hne : k ≠ c) :
    Apart (cellAddr pg k) cellBytes (cellAddr pg c) cellBytes := by
  obtain ⟨ek, nk, hjk⟩ := cellAddr_toNat H hk
  obtain ⟨ec, nc, hjc⟩ := cellAddr_toNat H hc
  have mk := Nat.mod_lt k (show 0 < pageCells by decide)
  have mc := Nat.mod_lt c (show 0 < pageCells by decide)
  have dk := Nat.div_add_mod k pageCells
  have dc := Nat.div_add_mod c pageCells
  unfold Apart
  rw [ek, ec]
  by_cases hp : k / pageCells = c / pageCells
  · rw [hp]
    have : k % pageCells ≠ c % pageCells := fun e ↦ hne (by rw [← dk, ← dc, hp, e])
    unfold cellBytes; omega
  · have := H.pages_apart hjk hjc hp
    unfold Apart at this
    unfold cellBytes at *; omega

/-- **The machine from its segment in full**: memory kept, agreeing on the page table, the g-power
table and its blocks, `TABLE`'s memory and the static groups; the segment `s'.seg` in full in the
tables `h'`, of the same blocks and static groups; the cells the segment reads holding `s'`'s
memory's, of the same pages and g-power table. -/
theorem SegHeld.of_full {h' : SegHdrs} (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hcaps : h'.x.CapsOk) (hk : Kept d d')
    (hb : h'.blocks = h.blocks) (he : emptyCtrls h' = emptyCtrls h)
    (hag : ∀ p, (InRange pgt (8 * n) p ∨ InRange ga gpowBytes p ∨
      InRegions (gh.blocks s.mem.g) p ∨ TableMem tb p ∨ ∃ c ∈ emptyCtrls h, InRange c 16 p) →
      d'.get? p = d.get? p)
    (full : SegFullAt d' sa h' s'.seg pgt ga n) (hpages : s'.mem.pages = s.mem.pages)
    (hg : s'.mem.g = s.mem.g)
    (hcells : ∀ k < pageCells * n, segReads s'.seg k = true →
      CellAt d' (cellAddr pg k) (s'.mem.cells k)) :
    SegHeld σ d' sa h' s' pg pgt ga n gh tb := by
  have hR : segRegions sa ga pgt n pg h' gh s'.mem.g = segRegions sa ga pgt n pg h gh s.mem.g := by
    simp only [segRegions, hb, hg]
  have hpgt : AgreeAt d d' pgt (8 * n) := AgreeAt.of_inRange fun p hp ↦ hag p (.inl hp)
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (.inr (.inr (.inr (.inr ⟨c, hc, hp⟩))))
  exact {
    full := full
    pageCount := by rw [hpages]; exact H.pageCount
    page := fun i hi ↦ wAgreeOff (o := 8 * i) (H.page i hi) hpgt (by omega)
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    cells := hcells
    live := by
      rw [hb]
      exact fun b hb' ↦ ⟨(H.live b hb').1, fun i hi ↦ hk _ ((H.live b hb').2.1 i hi),
        (H.live b hb').2.2⟩
    gpow := by
      rw [hg]
      exact GPowAt.of_agree H.gpow fun p hp ↦ by
        rcases hp with hp | hp
        · exact hag p (.inr (.inl hp))
        · exact hag p (.inr (.inr (.inl hp)))
    inv := by rw [hg]; exact H.inv
    gLive := by
      rw [hg]
      exact fun b hb' ↦ ⟨(H.gLive b hb').1, fun i hi ↦ hk _ ((H.gLive b hb').2.1 i hi),
        (H.gLive b hb').2.2⟩
    table := DlogTableAt.of_agree H.table hk fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp))))
    disj := by rw [hR]; exact H.disj
    notOwned := by rw [hR]; exact H.notOwned
    got := by rw [hR]; exact H.got
    offTable := by rw [hR]; exact H.offTable
    vtable := by rw [hR]; exact H.vtable
    empty := fun c hc ↦ by
      rw [he] at hc
      obtain ⟨hnw, hm, ho, hgt, hap, hot, hby⟩ := H.empty c hc
      exact ⟨hnw, fun i hi ↦ hk _ (hm i hi), ho, hgt, by rw [hR]; exact hap, hot,
        BytesAt.agree hby (by simpa using agE c hc)⟩
    pos := by rw [hb]; exact H.pos
    caps := hcaps
    pagesPos := H.pagesPos
    consts := by rw [hR]; exact H.consts
    vtableOff := H.vtableOff }

/-- **The machine where memory agrees but in the pages**, the pages holding the new machine's
cells that the segment reads; its segment, page count and g-power table the old. -/
theorem SegHeld.of_pages (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRegions (pageRegs pg n) p →
      d'.get? p = d.get? p)
    (hseg : s'.seg = s.seg) (hpages : s'.mem.pages = s.mem.pages) (hg : s'.mem.g = s.mem.g)
    (hcells : ∀ k < pageCells * n, segReads s.seg k = true →
      CellAt d' (cellAddr pg k) (s'.mem.cells k)) :
    SegHeld σ d' sa h s' pg pgt ga n gh tb := by
  have hdisj := H.disj
  have pagesNW : ∀ q ∈ pageRegs pg n, NoWrap q.1 q.2 := fun q hq ↦
    hdisj.1 q ((pageRegs_sublist s.mem.g).subset hq)
  -- A region of the machine apart from every page agrees.
  have agR : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, (∀ q ∈ pageRegs pg n,
      Apart x.1 x.2 q.1 q.2) → AgreeAt d d' x.1 x.2 := fun x hx hap ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨x, hx, hp⟩)
      (not_inRegions_of_apart (hdisj.1 x hx) pagesNW hap hp)
  -- The regions other than the pages are apart from them.
  have hR : segRegions sa ga pgt n pg h gh s.mem.g =
      [(sa, segBytes), (ga, gpowBytes), (pgt, 8 * n)] ++ pageRegs pg n ++ (h.blocks ++ gh.blocks s.mem.g) := by
    simp [segRegions, List.append_assoc]
  have hpw := hdisj.2
  rw [hR] at hpw
  simp only [List.pairwise_append, List.mem_append] at hpw
  obtain ⟨⟨-, -, hFP⟩, -, hFPQ⟩ := hpw
  have restP : ∀ x, x ∈ [(sa, segBytes), (ga, gpowBytes), (pgt, 8 * n)] ∨
      x ∈ h.blocks ++ gh.blocks s.mem.g → ∀ q ∈ pageRegs pg n, Apart x.1 x.2 q.1 q.2 := by
    rintro x (hx | hx) q hq
    · exact hFP x hx q hq
    · exact Hints.apart_symm (hFPQ q (.inr hq) x (List.mem_append.1 hx))
  have memR : ∀ x, x ∈ [(sa, segBytes), (ga, gpowBytes), (pgt, 8 * n)] ∨
      x ∈ h.blocks ++ gh.blocks s.mem.g → x ∈ segRegions sa ga pgt n pg h gh s.mem.g :=
    fun x hx ↦ by rw [hR]; simp only [List.mem_append] at hx ⊢; tauto
  have agX : ∀ x, x ∈ [(sa, segBytes), (ga, gpowBytes), (pgt, 8 * n)] ∨
      x ∈ h.blocks ++ gh.blocks s.mem.g → AgreeAt d d' x.1 x.2 := fun x hx ↦
    agR x (memR x hx) (restP x hx)
  have agS : AgreeAt d d' sa segBytes := agX (sa, segBytes) (.inl (by simp))
  have agB : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2 := fun b hb ↦
    agX b (.inr (List.mem_append_left _ hb))
  -- The empty groups and `TABLE` are apart from the pages.
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
    exact AgreeAt.of_inRange fun p hp ↦ hag p (.inr (.inr ⟨c, hc, hp⟩))
      (not_inRegions_of_apart (x := (c, 16)) hnw pagesNW
        (fun q hq ↦ hap q ((pageRegs_sublist _).subset hq)) hp)
  have hT := H.table
  have agT : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨x, hxnw, hxS, hpx⟩ : ∃ x : Region, NoWrap x.1 x.2 ∧
        (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 x.1 x.2) ∧
          InRange x.1 x.2 p := by
      rcases hp with hp | ⟨y, rfl, b, hb, hpb⟩
      · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, fun r hr ↦ (H.offTable r hr).1, hp⟩
      · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb),
          fun r hr ↦ (H.offTable r hr).2 y rfl b hb, hpb⟩
    exact hag p (.inr (.inl hp)) (not_inRegions_of_apart hxnw pagesNW
      (fun q hq ↦ Hints.apart_symm (hxS q ((pageRegs_sublist _).subset hq))) hpx)
  have full := SegFullAt.agree H agS agB agE
  have hpgt := agX (pgt, 8 * n) (.inl (by simp))
  have hga := agX (ga, gpowBytes) (.inl (by simp))
  refine H.of_full H.caps hk rfl rfl (fun p hp ↦ ?_) (by rw [hseg]; exact full) hpages hg
    fun k hk' hr ↦ hcells k hk' (by rwa [hseg] at hr)
  rcases hp with hp | hp | ⟨r, hr, hp⟩ | hp | ⟨c, hc, hp⟩
  · exact hpgt.get hp
  · exact hga.get hp
  · exact (agX r (.inr (List.mem_append_right _ hr))).get hp
  · exact agT p hp
  · exact (agE c hc).get hp

/-- **An own cell's 32 bytes rewritten**: memory changed on the footprint only in cell `c`'s bytes,
which hold `x`; the machine `s.setSlot c x`. -/
theorem SegHeld.setOwn (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    {x : ProverAsm.Model.Execute.Cell} (hc : s.own c = true) (hcn : c < pageCells * n)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (cellAddr pg c) cellBytes p →
      d'.get? p = d.get? p)
    (hx : CellAt d' (cellAddr pg c) x) :
    SegHeld σ d' sa h (s.setSlot c x) pg pgt ga n gh tb := by
  have hset : s.setSlot c x = { s with mem := s.mem.setCell c x } := by
    simp [SegMem.setSlot, hc]
  obtain ⟨-, hnw, hj⟩ := cellAddr_toNat H hcn
  have hcellIn : ∀ p, InRange (cellAddr pg c) cellBytes p → InRegions (pageRegs pg n) p :=
    fun p hp ↦ ⟨_, List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩,
      inRange_of_off (H.disj.1 _ (page_mem hj s.mem.g)) (o := cellBytes * (c % pageCells))
        (k := cellBytes) (by
          have := Nat.mod_lt c (show 0 < pageCells by decide)
          unfold cellBytes; omega) hp⟩
  rw [hset]
  refine H.of_pages hk (fun p hp hnp ↦ hag p hp fun hq ↦ hnp (hcellIn p hq)) rfl rfl rfl
    fun k hk' hr ↦ ?_
  show CellAt d' (cellAddr pg k) (if k = c then x else s.mem.cells k)
  by_cases hkc : k = c
  · subst hkc; simpa using hx
  · simp only [hkc, ↓reduceIte]
    have hap := H.cell_apart hk' hcn hkc
    have hnwk : NoWrap (cellAddr pg k) cellBytes := by
      obtain ⟨ek, nk, -⟩ := cellAddr_toNat H hk'
      have := Nat.mod_lt k (show 0 < pageCells by decide)
      unfold NoWrap; rw [ek]; unfold cellBytes at *; omega
    have hnwc : NoWrap (cellAddr pg c) cellBytes := by
      obtain ⟨ec, nc, -⟩ := cellAddr_toNat H hcn
      have := Nat.mod_lt c (show 0 < pageCells by decide)
      unfold NoWrap; rw [ec]; unfold cellBytes at *; omega
    refine CellAt.agree (H.cells k hk' hr) (AgreeAt.of_inRange fun p hp ↦ hag p ?_
      (not_inRange_of_apart' hnwk hnwc hap hp))
    obtain ⟨-, -, hjk⟩ := cellAddr_toNat H hk'
    exact .inl ⟨_, page_mem hjk s.mem.g, inRange_of_off (H.disj.1 _ (page_mem hjk s.mem.g))
      (o := cellBytes * (k % pageCells)) (k := cellBytes) (by
        have := Nat.mod_lt k (show 0 < pageCells by decide)
        unfold cellBytes; omega) hp⟩

end

end

end ProverX64V3Clmul.Execute.SegWalk
