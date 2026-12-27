module

public import ProverX64V3Clmul.Execute.SegWalk.Swap

/-!
# A segment's machine after its cache insert (x86-64)

`SegMem.gNote`'s covered branch inserts the exponent of a g-power into the segment's cache
(`HashMap<u64, u32>` at `192`), by `HashMap::insert`'s contract (`CacheInsertSpec`). The call writes
the cache's header and its old block, and may swap the block for a new one.

`SegFullAt.of_cacheInsert`: the segment in full where memory agrees but in the cache's header and
old block, with the new cache. With `SegHeld.swap` (`Execute/SegWalk/Swap.lean`) it gives the
machine after the insert.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' apart_of_pairwise)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- The segment's blocks before the cache's. -/
def blocksBeforeCache (h : SegHdrs) : List Region :=
  h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x ++
    HashTable.block 48 h.x.overCtrl h.x.over.mask ++ HashTable.block 32 h.x.linkCtrl h.x.links.mask

/-- The cache's block. -/
abbrev cacheBlock (h : SegHdrs) : List Region := HashTable.block 16 h.cx.ctrl h.cx.t.mask

theorem blocks_cache (h : SegHdrs) : h.blocks = blocksBeforeCache h ++ cacheBlock h ++ h.lv := by
  simp [SegHdrs.blocks, blocksBeforeCache, List.append_assoc]

/-- The machine's fixed regions: the segment, the g-power table, the page pointers, the pages. -/
def fixedRegs (sa ga pgt : BitVec 64) (n : Nat) (pg : Nat → BitVec 64) : List Region :=
  (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- The regions are the fixed ones, the blocks `A ++ o ++ C`, the g-power table's. -/
theorem segRegions_split {A o C : List Region} (hb : h.blocks = A ++ o ++ C) (t : GPow) :
    segRegions sa ga pgt n pg h gh t = (fixedRegs sa ga pgt n pg ++ A) ++ o ++ (C ++ gh.blocks t) := by
  simp [segRegions, fixedRegs, hb, List.append_assoc]

/-- **The other regions are apart from the blocks `o`.** -/
theorem SegHeld.rest_apart (H : SegHeld σ d sa h s pg pgt ga n gh tb) {A o C : List Region}
    (hb : h.blocks = A ++ o ++ C) :
    ∀ x ∈ (fixedRegs sa ga pgt n pg ++ A) ++ (C ++ gh.blocks s.mem.g), ∀ q ∈ o,
      Apart x.1 x.2 q.1 q.2 := by
  have hdisj := H.disj
  rw [segRegions_split hb] at hdisj
  have hpw := hdisj.2
  simp only [List.pairwise_append, List.mem_append] at hpw
  obtain ⟨⟨-, -, hPo⟩, -, hPoQ⟩ := hpw
  intro x hx q hq
  simp only [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hPo x (by simpa using hx) q hq
  · exact Hints.apart_symm (hPoQ q (.inr hq) x (by simpa using hx))

/-- **The segment in full after the cache's insert**: memory that agrees on the footprint but the
cache's header and old block, with the new cache `cx'` holding `c'`. -/
theorem SegFullAt.of_cacheInsert (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 192#64) 32 p →
      ¬ InRegions (cacheBlock h) p → d'.get? p = d.get? p)
    {cx' : CacheHdr} {c' : K → Option Nat} (hcache : CacheAt d' (sa + 192#64) cx' c') :
    SegFullAt d' sa { h with cx := cx' } { s.seg with cache := c' } pgt ga n := by
  have hdisj := H.disj
  have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
  have hb := blocks_cache h
  have hrest := H.rest_apart hb
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have oNW : ∀ q ∈ cacheBlock h, NoWrap q.1 q.2 := fun q hq ↦
    hdisj.1 q (by rw [hR]; simp [hq])
  have hhdr : ∀ p, InRange (sa + 192#64) 32 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 192) (k := 32) hnwS (by decide) hp
  -- A region of the rest agrees, but for the segment's cache header.
  have agR : ∀ x ∈ (fixedRegs sa ga pgt n pg ++ blocksBeforeCache h) ++ (h.lv ++ gh.blocks s.mem.g),
      x ≠ (sa, segBytes) → Apart sa segBytes x.1 x.2 → AgreeAt d d' x.1 x.2 := by
    intro x hx _ hapS
    have hxR : x ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
      rw [hR]; simp only [List.mem_append] at hx ⊢; tauto
    refine AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨x, hxR, hp⟩) (fun hh ↦ ?_)
      (not_inRegions_of_apart (hdisj.1 x hxR) oNW (hrest x hx) hp)
    exact not_inRange_of_apart' (hdisj.1 x hxR) hnwS (Hints.apart_symm hapS) hp (hhdr p hh)
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  have agB : ∀ b ∈ blocksBeforeCache h ++ h.lv, AgreeAt d d' b.1 b.2 := by
    intro b hbm
    simp only [List.mem_append] at hbm
    have hbh : b ∈ h.blocks := by rw [hb]; simp only [List.mem_append]; tauto
    refine agR b (by simp only [List.mem_append]; tauto) (fun e ↦ ?_) (hapS b (by simp [hbh]))
    have := hapS b (by simp [hbh])
    rw [e] at this
    dsimp only at this; unfold Apart segBytes at this; omega
  -- The segment's bytes but the cache's header.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 192 ∨ 224 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦
    AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨(sa, segBytes), List.mem_cons_self, inRange_of_off hnwS hok hp⟩)
        (not_both_off hnwS (o := o) (o' := 192) (k' := 32) hok (by decide) (by omega) hp)
        fun ho ↦ not_inRegions_of_apart (o := cacheBlock h) hnwS oNW
          (fun q hq ↦ hrest (sa, segBytes) (by simp [fixedRegs]) q hq)
          (inRange_of_off hnwS hok hp) ho
  have agS0 : ∀ k, k ≤ 192 → AgreeAt d d' sa k := fun k hk' ↦ by
    have := agS 0 k (by unfold segBytes; omega) (.inl (by omega))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  -- The static groups of the other tables.
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦ AgreeAt.of_inRange fun p hp ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
    refine hag p (.inr (.inr ⟨c, hc, hp⟩)) (fun hh ↦ ?_) fun ⟨q, hq, hpq⟩ ↦ ?_
    · exact not_inRange_of_apart' hnw hnwS (hap _ List.mem_cons_self) hp (hhdr p hh)
    · exact not_inRange_of_apart' hnw (oNW q hq) (hap q (by rw [hR]; simp [hq])) hp hpq
  have hE := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈ blocksBeforeCache h ++ h.lv) →
      (t.mask = 0 → ctrl ∈ emptyCtrls h) →
      (∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) →
      AgreeAt d d' ctrl (t.mask + 16) ∧
        ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
          AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size :=
    fun size ctrl t hb' he hc ↦ table_agree (fun hm ↦ agB _ (hb' hm)) fun hm ↦
      ⟨agE ctrl (he hm), static_ctrl (hE ctrl (he hm)) hc⟩
  have hblk : ∀ size ctrl mask, size % 16 = 0 → mask ≠ 0 →
      HashTable.block size ctrl mask = [(ctrl - BitVec.ofNat 64 (size * (mask + 1)),
        size * (mask + 1) + mask + 1 + 16)] := fun size ctrl mask h16 hm ↦ by
    simp [HashTable.block, hm, ctrlOff_of_dvd h16]
  have hF := H.full
  have hA := hF.seg
  have tSeeds := tab 40 h.x.seedCtrl h.x.seeds
    (fun hm ↦ by simp [blocksBeforeCache, seedBlock, hm, Args.cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tOver := tab 48 h.x.overCtrl h.x.over
    (fun hm ↦ by simp [blocksBeforeCache, hblk 48 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.overlay.hdr.ctrlBytes
  have tLinks := tab 32 h.x.linkCtrl h.x.links
    (fun hm ↦ by simp [blocksBeforeCache, hblk 32 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.links.hdr.ctrlBytes
  have inB : ∀ {b : Region}, b ∈ blocksBeforeCache h → AgreeAt d d' b.1 b.2 := fun hb' ↦
    agB _ (by simp [hb'])
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf v hv ↦ by
    obtain ⟨v', hv', hin⟩ := hF.linkVecs.mem i hi hf
    rw [vecHdr_unique hv' hv] at hin
    exact vec_agree (fun b hb' ↦ agB b (by simp [hin b hb'])) hv.2.2.2
  have hS := Scalars.of_full hF
  exact {
    seg := {
      events := VecHdrAt.agree hA.events (agS0 24 (by decide))
      event := fun i hi ↦ EventAt.agree (hA.event i hi) (vec_elem_agree (fun b hb' ↦ inB (by
        simp [blocksBeforeCache, hb'])) hA.events.2.2.2 hi)
      fixups := VecHdrAt.agree hA.fixups (agS 24 24 (by decide) (by decide))
      fixup := fun i hi ↦ FixupAt.agree (hA.fixup i hi) (vec_elem_agree (fun b hb' ↦ inB (by
        simp [blocksBeforeCache, hb'])) hA.fixups.2.2.2 hi)
      pending := VecHdrAt.agree hA.pending (agS 48 24 (by decide) (by decide))
      seeds := CellTableAt.agree hA.seeds (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
      overlay := OverTableAt.agree hA.overlay (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
      links := LinksAt.agree hA.links (agS 152 32 (by decide) (by decide)) tLinks.1 tLinks.2 hvecs
      own := ⟨WordAt.of_agree hA.own.1 (agS 224 4 (by decide) (by decide)),
        WordAt.of_agree hA.own.2.1 (agS 228 4 (by decide) (by decide)),
        WordAt.of_agree hA.own.2.2.1 (agS 232 4 (by decide) (by decide)),
        WordAt.of_agree hA.own.2.2.2 (agS 236 4 (by decide) (by decide))⟩
      next := ⟨WordAt.of_agree hA.next.1 (agS 240 4 (by decide) (by decide)),
        WordAt.of_agree hA.next.2 (agS 244 4 (by decide) (by decide))⟩
      used := WordAt.of_agree hS.used (agS 248 8 (by decide) (by decide))
      parLo := WordAt.of_agree hS.parLo (agS 256 4 (by decide) (by decide))
      counts := WordAt.of_agree hS.counts (agS 260 4 (by decide) (by decide))
      abandoned := WordAt.of_agree hS.abandoned (agS 264 1 (by decide) (by decide)) }
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
    overGen := GenTableAt.agree hF.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
      (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
    linksGen := GenTableAt.agree hF.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes]) (agS 152 32 (by decide) (by decide))
      tLinks.1 tLinks.2
    cache := hcache
    pending := PendingAt.agree hF.pending (vec_agree (fun b hb' ↦ inB (by
      simp [blocksBeforeCache, hb'])) hA.pending.2.2.2)
    nbump := WordAt.of_agree hS.nbump (agS 265 1 (by decide) (by decide))
    linkVecs := LinkVecsIn.agree hF.linkVecs fun i hi hf ↦ (tLinks.2 i hi hf).sub (o := 8) (by decide)
    pages := ⟨WordAt.of_agree hF.pages.1 (agS 72 8 (by decide) (by decide)),
      WordAt.of_agree hF.pages.2 (agS 80 8 (by decide) (by decide))⟩
    g := WordAt.of_agree hF.g (agS 184 8 (by decide) (by decide)) }


end

end

end ProverX64V3Clmul.Execute.SegWalk
