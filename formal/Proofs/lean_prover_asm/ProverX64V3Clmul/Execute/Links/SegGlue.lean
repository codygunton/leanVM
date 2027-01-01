module

public import ProverX64V3Clmul.Execute.Links.Push
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Writes

/-!
# `Segment::link` (x86-64): the links of a segment's machine

- `SegOn.links`: on a segment's machine the links are held (`LH`), the frame and the callees' stack
  the machine's stack (`SegOn.geo`).
- `SegFullAt.of_links`: the segment in full with new links.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Runtime.HashTable (foldHash32 enc32 linksPoolLabel)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock)
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome toNat_sub_of_le)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The segment's blocks before the links' table's. -/
def linksBefore (h : SegHdrs) : List Region :=
  h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x ++
    HashTable.block 48 h.x.overCtrl h.x.over.mask

/-- The tables with the links `t` at `ctrl`, their `Vec`s' blocks `lv`. -/
def setLinksH (h : SegHdrs) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable (List Nat))
    (lv : List Region) : SegHdrs :=
  { h with x := { h.x with linkCtrl := ctrl, links := t }, lv := lv }

/-- The machine with the segment's links `ls`. -/
def setLinksS (s : SegMem GPow) (ls : Nat → List Nat) : SegMem GPow :=
  { s with seg := { s.seg with links := ls } }

end

public section

theorem blocks_links (h : SegHdrs) : h.blocks = linksBefore h ++
    (HashTable.block 32 h.x.linkCtrl h.x.links.mask ++
      HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv) ++ [] := by
  simp [SegHdrs.blocks, linksBefore, List.append_assoc]

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {d d' : DataMem}
  {sa F : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m m' : MachineData}

/-- **The segment in full with new links**: memory that agrees on the segment's bytes but the links'
header, on its blocks but the links' and on the other empty tables' static groups. -/
theorem SegFullAt.of_links (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 152 ∨ 184 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k)
    (hB : ∀ b ∈ linksBefore h ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask, AgreeAt d d' b.1 b.2)
    (hE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16) {ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable (List Nat)} {lv : List Region} {ls : Nat → List Nat}
    (hL : LinksAt d' (sa + 152#64) ctrl t ls)
    (hG : GenTableAt 32 enc32 foldHash32 UInt32.toNat d' (sa + 152#64) ctrl t)
    (hV : LinkVecsIn d' (setLinksH h ctrl t lv).x lv) :
    SegFullAt d' sa (setLinksH h ctrl t lv) (setLinksS s ls).seg pgt ga n := by
  have agS0 : ∀ k, k ≤ 152 → AgreeAt d d' sa k := fun k hk ↦ by
    have := agS 0 k (by unfold segBytes; omega) (.inl (by omega))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hEb := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈
          linksBefore h ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask) →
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
    (fun hm ↦ by simp [linksBefore, seedBlock, hm, cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tOver := tab 48 h.x.overCtrl h.x.over
    (fun hm ↦ by simp [linksBefore, block_of_dvd (show 48 % 16 = 0 by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.overlay.hdr.ctrlBytes
  obtain ⟨hcg, -⟩ := hF.cache
  have tCache := tab 16 h.cx.ctrl (⟨h.cx.t.mask, h.cx.t.items, h.cx.t.ctrl, fun _ ↦ 0, fun _ ↦ ()⟩ :
      ProverAsm.Model.Segments.RawTable Unit)
    (fun hm ↦ by simp [block_of_dvd (show 16 % 16 = 0 by decide) hm])
    (fun hm ↦ by dsimp only at hm; simp [emptyCtrls, hm]) hcg.ctrlBytes
  have inB : ∀ {b : Region}, b ∈ linksBefore h → AgreeAt d d' b.1 b.2 :=
    fun hb ↦ hB _ (List.mem_append_left _ hb)
  have hSc := Scalars.of_full hF
  exact {
    seg := {
      events := VecHdrAt.agree hA.events (agS0 24 (by decide))
      event := fun i hi ↦ EventAt.agree (hA.event i hi) (vec_elem_agree (fun b hb ↦ inB (by
        simp [linksBefore, hb])) hA.events.2.2.2 hi)
      fixups := VecHdrAt.agree hA.fixups (agS 24 24 (by decide) (by decide))
      fixup := fun i hi ↦ FixupAt.agree (hA.fixup i hi) (vec_elem_agree (fun b hb ↦ inB (by
        simp [linksBefore, hb])) hA.fixups.2.2.2 hi)
      pending := VecHdrAt.agree hA.pending (agS 48 24 (by decide) (by decide))
      seeds := CellTableAt.agree hA.seeds (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
      overlay := OverTableAt.agree hA.overlay (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
      links := hL
      own := ⟨WordAt.of_agree hA.own.1 (agS 224 4 (by decide) (by decide)),
        WordAt.of_agree hA.own.2.1 (agS 228 4 (by decide) (by decide)),
        WordAt.of_agree hA.own.2.2.1 (agS 232 4 (by decide) (by decide)),
        WordAt.of_agree hA.own.2.2.2 (agS 236 4 (by decide) (by decide))⟩
      next := ⟨WordAt.of_agree hA.next.1 (agS 240 4 (by decide) (by decide)),
        WordAt.of_agree hA.next.2 (agS 244 4 (by decide) (by decide))⟩
      used := WordAt.of_agree hSc.used (agS 248 8 (by decide) (by decide))
      parLo := WordAt.of_agree hSc.parLo (agS 256 4 (by decide) (by decide))
      counts := WordAt.of_agree hSc.counts (agS 260 4 (by decide) (by decide))
      abandoned := WordAt.of_agree hSc.abandoned (agS 264 1 (by decide) (by decide)) }
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
    overGen := GenTableAt.agree hF.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
      (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
    linksGen := hG
    cache := CacheAt.agree hF.cache (agS 192 32 (by decide) (by decide)) tCache.1 tCache.2
    pending := PendingAt.agree hF.pending (vec_agree (fun b hb ↦ inB (by
      have hb' : b ∈ h.x.pending.block 8 := hb
      simp [linksBefore, hb'])) hA.pending.2.2.2)
    nbump := WordAt.of_agree hSc.nbump (agS 265 1 (by decide) (by decide))
    linkVecs := hV
    pages := ⟨WordAt.of_agree hF.pages.1 (agS 72 8 (by decide) (by decide)),
      WordAt.of_agree hF.pages.2 (agS 80 8 (by decide) (by decide))⟩
    g := WordAt.of_agree hF.g (agS 184 8 (by decide) (by decide)) }

/-! ## The links held -/

/-- **The run's fixed regions**: a copy in the segment at `sa`, the frame's top 8 bytes the entry's
return address. -/
theorem SegOn.geo {L : Lay} (O : SegOn rt (S + 64) σ sa h s pg pgt ga n gh tb m)
    (hF : rspOf m = F + 64#64) (hF' : F.toNat + 64 < 2 ^ 64) (hal : F.toNat % 16 = 8) (hsz : L.sz = segBytes)
    (ho : L.o + 32 ≤ L.sz) (hpl : L.pool = linkPoolLabel) : (⟨rt, S, F, sa, L⟩ : LCtx).Geo := by
  obtain ⟨hS1, hS2, -⟩ := O.rt.1
  have e64 : (rspOf m).toNat = F.toNat + 64 := by
    rw [hF, BitVec.toNat_add, show (64#64).toNat = 64 from rfl, Nat.mod_eq_of_lt hF']
  have hst : (F - BitVec.ofNat 64 S, S + frameBytes) =
      (rspOf m - BitVec.ofNat 64 (S + 64), S + 64 + 8) := by
    rw [hF, BitVec.ofNat_add]
    refine Prod.ext ?_ (by simp only [frameBytes])
    show F - BitVec.ofNat 64 S = F + 64#64 - (BitVec.ofNat 64 S + BitVec.ofNat 64 64)
    ring
  have hself : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
    simp [segRegions]
  have hstk : (⟨rt, S, F, sa, L⟩ : LCtx).stk = (rspOf m - BitVec.ofNat 64 (S + 64), S + 64 + 8) := hst
  refine ⟨by show S ≤ F.toNat; omega, hal, by show F.toNat + frameBytes ≤ _; unfold frameBytes; omega,
    by show NoWrap sa L.sz; rw [hsz]; exact O.held.disj.1 _ hself, ho, ?_, fun q hq ↦ ?_,
    by show GotApart sa L.sz; rw [hsz]; exact O.held.got _ hself, fun l hl i hi hp ↦ ?_⟩
  · rw [hstk]; show Apart _ _ sa L.sz
    rw [hsz]; exact apart_symm (O.stack _ hself)
  · rw [hstk]
    show NoWrap q 16 ∧ _ ∧ _ ∧ Apart sa L.sz q 16
    rw [hsz]
    rcases hq with rfl | rfl
    · obtain ⟨-, hal, ⟨h1, h2, -⟩, h3⟩ := O.pools.1 linkPoolLabel (by simp)
      show NoWrap (addrOf L.pool) 16 ∧ (addrOf L.pool).toNat % 16 = 0 ∧ _ ∧ _
      rw [hpl]
      exact ⟨h1, hal, apart_symm h2, apart_symm (h3 _ hself)⟩
    · have hmem : (addrOf linksPoolLabel, 16) ∈ HashTable.poolRegions SegWalk.segConsts := by
        simp [HashTable.poolRegions, SegWalk.segConsts]; exact .inr (.inl rfl)
      obtain ⟨⟨h1, h2, -⟩, h3⟩ := O.segConsts.2 _ hmem
      have hal := (O.segConsts.1 (linksPoolLabel, List.replicate 16 HashTable.ctrlDeleted)
        (by simp [SegWalk.segConsts])).2
      exact ⟨h1, hal, apart_symm h2, apart_symm (h3 _ hself)⟩
  · rw [hstk] at hp
    exact O.rt.2.2.2.2.2 l hl i hi hp

/-- **A segment's links are held.** -/
theorem SegOn.links {L : Lay} (O : SegOn rt (S + 64) σ sa h s pg pgt ga n gh tb m)
    (hF : rspOf m = F + 64#64) (hsz : L.sz = segBytes) (ho : L.o = 152) (hpl : L.pool = linkPoolLabel) :
    ∃ g mp lvh, LH ⟨rt, S, F, sa, L⟩ σ m.dmem h.x.linkCtrl g mp lvh ∧ segT g = h.x.links ∧
      linksOf mp = s.seg.links ∧ h.lv = gBlocks g lvh := by
  have H := O.held
  have hA := H.full.seg
  obtain ⟨lvh, hlv, hvh⟩ := H.full.linkVecs
  obtain ⟨g, mp, ht, hg, hmp⟩ := LTab.of_links hA.links H.full.linksGen hvh
  have hlv' : h.lv = gBlocks g lvh := by rw [hlv, ← hg]; rfl
  have hmask : g.mask = h.x.links.mask := by rw [← hg]; rfl
  have hself : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := by simp [segRegions]
  have hbl : ∀ b ∈ lb h.x.linkCtrl g lvh, b ∈ h.blocks := fun b hb ↦ by
    rw [lb, List.mem_append, hmask, ← hlv'] at hb
    rw [blocks_links]; simp only [List.mem_append]; tauto
  have hstk : (⟨rt, S, F, sa, L⟩ : LCtx).stk = (rspOf m - BitVec.ofNat 64 (S + 64), S + 64 + 8) := by
    rw [hF, BitVec.ofNat_add]
    refine Prod.ext ?_ (by simp only [LCtx.stk, frameBytes])
    show F - BitVec.ofNat 64 S = F + 64#64 - (BitVec.ofNat 64 S + BitVec.ofNat 64 64)
    ring
  have hlp : (addrOf linksPoolLabel, 16) ∈ HashTable.poolRegions SegWalk.segConsts := by
    simp [HashTable.poolRegions, SegWalk.segConsts]; exact .inr (.inl rfl)
  obtain ⟨hpb, hpal, ⟨hp1, hp2, hp3⟩, hp4⟩ := O.pools.1 linkPoolLabel (by simp)
  obtain ⟨⟨hl1, hl2, hl3⟩, hl4⟩ := O.segConsts.2 _ hlp
  have hlb := O.segConsts.1 (linksPoolLabel, List.replicate 16 HashTable.ctrlDeleted)
    (by simp [SegWalk.segConsts])
  have offR : ∀ {x : Region} {p}, NoWrap x.1 x.2 →
      (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2) → InRange x.1 x.2 p →
      ¬ InRegions (lb h.x.linkCtrl g lvh) p := fun h1 h2 h3 ⟨b, hb, hp⟩ ↦
    not_inRange_of_apart' h1 (H.disj.1 b (mem_segRegions (hbl b hb)))
      (h2 b (mem_segRegions (hbl b hb))) h3 hp
  have hstn := stack_noWrap O.rt.1
  refine ⟨g, mp, lvh, ⟨?_, O.rt.2.1, O.rt.2.2.1, O.rt.2.2.2.2.1, fun b hb ↦ (H.live b (hbl b hb)).1,
    ?_, fun p hp ↦ ?_, ?_, hlb.1, fun h0 ↦ ?_⟩, hg, hmp, hlv'⟩
  · show LTab m.dmem (sa + BitVec.ofNat 64 L.o) _ g mp lvh
    rw [ho]; exact ht
  · have hd := H.disj.2
    have hsub : List.Sublist (lb h.x.linkCtrl g lvh) h.blocks := by
      rw [blocks_links, lb, hmask, ← hlv', List.append_nil]
      exact ((List.append_sublist_append_right _).2 (List.sublist_append_left _ _)).trans
        (List.sublist_append_right _ _)
    refine hd.sublist (hsub.trans ?_)
    unfold segRegions
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · rcases hp with hp | hp | hp | hp
    · rw [hstk] at hp
      refine ⟨SegWalk.mapped_byte O.rt.1.2.2 hp, O.rt.2.2.2.1 p hp, fun ⟨b, hb, h'⟩ ↦ ?_⟩
      exact not_inRange_of_apart' (H.disj.1 b (mem_segRegions (hbl b hb))) hstn
        (O.stack b (mem_segRegions (hbl b hb))) h' hp
    · have hp' : InRange sa segBytes p := hsz ▸ hp
      refine ⟨SegWalk.mapped_byte (H.mapped _ List.mem_cons_self) hp', H.notOwned p ⟨_, hself, hp'⟩,
        fun ⟨b, hb, h'⟩ ↦ ?_⟩
      have hpw := (List.pairwise_cons.1 H.disj.2).1 b (by simp [hbl b hb])
      exact not_inRange_of_apart' (H.disj.1 _ hself) (H.disj.1 b (mem_segRegions (hbl b hb))) hpw hp' h'
    · have hp' : InRange (addrOf linkPoolLabel) 16 p := by
        have : L.pool = linkPoolLabel := hpl
        rw [← this]; exact hp
      refine ⟨?_, ?_, offR (x := (addrOf linkPoolLabel, 16)) hp1 hp4 hp'⟩
      · exact SegWalk.mapped_byte (k := 16) (fun i hi ↦ by
          rw [hpb i (by simpa [SegWalk.poolBytes] using hi)]; rfl) hp'
      · have := hp3 _ hp'
        rwa [base_off] at this
    · refine ⟨?_, ?_, offR (x := (addrOf linksPoolLabel, 16)) hl1 hl4 hp⟩
      · exact SegWalk.mapped_byte (k := 16) (fun i hi ↦
          Option.isSome_iff_exists.2 ⟨_, hlb.1 i (by simpa using hi)⟩) hp
      · have := hl3 _ hp
        rwa [base_off] at this
  · show BytesAt m.dmem (addrOf L.pool) SegWalk.poolBytes
    rw [hpl]; exact hpb
  · -- The static group: off the machine's regions and the stack; the pools' bytes are not all ones.
    have hce : h.x.linkCtrl ∈ emptyCtrls h := by simp [emptyCtrls, ← hmask, h0]
    obtain ⟨hcn, -, -, -, hcr, -, hcb⟩ := H.empty _ hce
    have hcal := ht.tab.align
    -- Two 16-aligned groups that meet are one.
    have same : ∀ {q p : BitVec 64}, NoWrap q 16 → q.toNat % 16 = 0 → InRange q 16 p →
        InRange h.x.linkCtrl 16 p → q = h.x.linkCtrl := fun h1 h2 h3 h4 ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff h1] at h3
      rw [ProverX64V3Clmul.Runtime.inRange_iff hcn] at h4
      exact BitVec.eq_of_toNat_eq (by omega)
    have hc0 := hcb 0 (by simp)
    refine ⟨hcn, fun p hp hs ↦ ?_⟩
    rcases hs with hs | hs | hs | hs
    · rw [hstk] at hs
      exact not_inRange_of_apart' hcn hstn (O.emptyStack _ hce) hp hs
    · exact not_inRange_of_apart' hcn (H.disj.1 _ hself) (hcr _ hself) hp (hsz ▸ hs)
    · have hs' : InRange (addrOf linkPoolLabel) 16 p := by
        have : L.pool = linkPoolLabel := hpl
        rw [← this]; exact hs
      have e := same hp1 hpal hs' hp
      have := hpb 0 (by decide)
      rw [e, hc0] at this
      exact absurd (Option.some.inj this) (by decide)
    · have e : addrOf linksPoolLabel = h.x.linkCtrl := same hl1 hlb.2 hs hp
      have : m.dmem.get? (addrOf linksPoolLabel + BitVec.ofNat 64 0) = some HashTable.ctrlDeleted :=
        hlb.1 0 (by decide)
      rw [e, hc0] at this
      exact absurd (Option.some.inj this) (by decide)

end

end ProverX64V3Clmul.Execute.Links
