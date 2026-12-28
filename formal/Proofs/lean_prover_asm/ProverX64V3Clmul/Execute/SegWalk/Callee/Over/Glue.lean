module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Call
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `Segment::over` (x86-64): the segment's machine and its overlay

- `ctx`: the run's fixed part on the segment's machine: the other bytes (`XB`) are the machine's
  footprint without the segment and the overlay's block, and `over`'s constants.
- `SegOn.geo`, `SegOn.overHeld`: on a segment's machine the overlay is held (`OH`).
- `SegFullAt.of_over`: the segment in full with a new overlay and `abandoned` byte.
- `over_post`: a run (`OStep`) that ends with the overlay held is the call's `SegCallPost`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' apart_of_pairwise not_isNone_of_isSome)
open ProverAsm.Model.Segments (Segment SegMem foldHash)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- The segment's blocks before the overlay's. -/
def overBefore (h : SegHdrs) : List Region :=
  h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x

/-- The overlay's block. -/
abbrev overBlock (h : SegHdrs) : List Region := HashTable.block 48 h.x.overCtrl h.x.over.mask

/-- The segment's blocks after the overlay's. -/
def overAfter (h : SegHdrs) : List Region :=
  HashTable.block 32 h.x.linkCtrl h.x.links.mask ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv

/-- The tables with the overlay `t` at `ctrl`. -/
def setOverH (h : SegHdrs) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable OverV) : SegHdrs :=
  { h with x := { h.x with overCtrl := ctrl, over := t } }

/-- The segment with the overlay `ov`, its keys `ks`, abandoned as `ab` says. -/
def setOverG (g : Segment) (ov : Nat → Option OverV) (ks : List Nat) (ab : Bool) : Segment :=
  { g with overlay := ov, overlayKeys := ks, abandoned := ab }

/-- The machine with that segment. -/
def setOverS (s : SegMem GPow) (ov : Nat → Option OverV) (ks : List Nat) (ab : Bool) : SegMem GPow :=
  { s with seg := setOverG s.seg ov ks ab }

/-- **The other bytes of the machine `over` reads or keeps**: its regions but the segment and the
overlay's block, `TABLE` and its blocks, the empty tables' static groups, `over`'s constants. -/
def XB [Kraken.Labels] (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64)
    (n : Nat) (gh : GPowHdr) (tb : Option GPowHdr) (p : BitVec 64) : Prop :=
  InRegions (((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ overBefore h) ++
      (overAfter h ++ gh.blocks s.mem.g)) p ∨ TableMem tb p ∨ (∃ c ∈ emptyCtrls h, InRange c 16 p) ∨
    InRange (addrOf SegWalk.overPoolLabel) 16 p ∨ InRange (addrOf SegWalk.unwrittenLabel) 32 p

/-- **The run's fixed part**, entered at `m`: the frame 176 bytes below the entry's RSP. -/
def ctx [Kraken.Labels] (E : RunCfg) (S : Nat) (sa : BitVec 64) (h : SegHdrs) (s : SegMem GPow)
    (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr) (tb : Option GPowHdr)
    (m : MachineData) : OCtx :=
  ⟨E, S, rspOf m - BitVec.ofNat 64 176, sa, XB h s pg pgt ga n gh tb⟩

end

public section

theorem blocks_over (h : SegHdrs) : h.blocks = overBefore h ++ overBlock h ++ overAfter h := by
  simp [SegHdrs.blocks, overBefore, overAfter, List.append_assoc]

theorem blocks_setOver (h : SegHdrs) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable OverV) :
    (setOverH h ctrl t).blocks = overBefore h ++ HashTable.block 48 ctrl t.mask ++ overAfter h :=
  blocks_over _

variable [Host] {E : RunCfg} {S : Nat} {σ σ' : RtState} {d d' : DataMem}
  {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m m' : MachineData}

/-- **The segment in full with a new overlay and `abandoned` byte**: memory that agrees on the
footprint but there and on the overlay's old block. -/
theorem SegFullAt.of_over (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 120#64) 32 p →
      ¬ InRange (sa + 264#64) 1 p → ¬ InRegions (overBlock h) p → d'.get? p = d.get? p)
    {ctrl : BitVec 64} {t : ProverAsm.Model.Segments.RawTable OverV} {ov : Nat → Option OverV}
    {ks : List Nat} {ab : Bool} (hO : OverTableAt d' (sa + 120#64) ctrl t ov)
    (hG : GenTableAt 48 encOver foldHash id d' (sa + 120#64) ctrl t)
    (hab : WordAt d' (sa + 264#64) 1 (if ab then 1 else 0)) :
    SegFullAt d' sa (setOverH h ctrl t) (setOverG s.seg ov ks ab) pgt ga n := by
  have hdisj := H.disj
  have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
  have hb := blocks_over h
  have hrest := H.rest_apart hb
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have oNW : ∀ q ∈ overBlock h, NoWrap q.1 q.2 := fun q hq ↦
    hdisj.1 q (by rw [hR]; simp [hq])
  have hhdr : ∀ p, InRange (sa + 120#64) 32 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 120) (k := 32) hnwS (by decide) hp
  have hhab : ∀ p, InRange (sa + 264#64) 1 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 264) (k := 1) hnwS (by decide) hp
  -- A region of the rest agrees, but for the overlay's header and the `abandoned` byte.
  have agR : ∀ x ∈ (fixedRegs sa ga pgt n pg ++ overBefore h) ++ (overAfter h ++ gh.blocks s.mem.g),
      x ≠ (sa, segBytes) → Apart sa segBytes x.1 x.2 → AgreeAt d d' x.1 x.2 := by
    intro x hx _ hapS
    have hxR : x ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
      rw [hR]; simp only [List.mem_append] at hx ⊢; tauto
    exact AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨x, hxR, hp⟩)
      (fun hh ↦ not_inRange_of_apart' (hdisj.1 x hxR) hnwS (Hints.apart_symm hapS) hp (hhdr p hh))
      (fun hh ↦ not_inRange_of_apart' (hdisj.1 x hxR) hnwS (Hints.apart_symm hapS) hp (hhab p hh))
      (not_inRegions_of_apart (hdisj.1 x hxR) oNW (hrest x hx) hp)
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  have agB : ∀ b ∈ overBefore h ++ overAfter h, AgreeAt d d' b.1 b.2 := by
    intro b hbm
    simp only [List.mem_append] at hbm
    have hbh : b ∈ h.blocks := by rw [hb]; simp only [List.mem_append]; tauto
    refine agR b (by simp only [List.mem_append]; tauto) (fun e ↦ ?_) (hapS b (by simp [hbh]))
    have := hapS b (by simp [hbh])
    rw [e] at this
    dsimp only at this; unfold Apart segBytes at this; omega
  -- The segment's bytes but these.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 120 ∨ 152 ≤ o) →
      (o + k ≤ 264 ∨ 265 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep hsep' ↦
    AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨(sa, segBytes), List.mem_cons_self, inRange_of_off hnwS hok hp⟩)
        (not_both_off hnwS (o := o) (o' := 120) (k' := 32) hok (by decide) (by omega) hp)
        (not_both_off hnwS (o := o) (o' := 264) (k' := 1) hok (by decide) (by omega) hp)
        fun ho ↦ not_inRegions_of_apart (o := overBlock h) hnwS oNW
          (fun q hq ↦ hrest (sa, segBytes) (by simp [fixedRegs]) q hq)
          (inRange_of_off hnwS hok hp) ho
  have agS0 : ∀ k, k ≤ 120 → AgreeAt d d' sa k := fun k hk' ↦ by
    have := agS 0 k (by unfold segBytes; omega) (.inl (by omega)) (.inl (by omega))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  -- The static groups of the other tables.
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦ AgreeAt.of_inRange fun p hp ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
    refine hag p (.inr (.inr ⟨c, hc, hp⟩)) (fun hh ↦ ?_) (fun hh ↦ ?_) fun ⟨q, hq, hpq⟩ ↦ ?_
    · exact not_inRange_of_apart' hnw hnwS (hap _ List.mem_cons_self) hp (hhdr p hh)
    · exact not_inRange_of_apart' hnw hnwS (hap _ List.mem_cons_self) hp (hhab p hh)
    · exact not_inRange_of_apart' hnw (oNW q hq) (hap q (by rw [hR]; simp [hq])) hp hpq
  have hE := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈ overBefore h ++ overAfter h) →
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
    (fun hm ↦ by simp [overBefore, seedBlock, hm, Args.cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tLinks := tab 32 h.x.linkCtrl h.x.links
    (fun hm ↦ by simp [overAfter, hblk 32 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.links.hdr.ctrlBytes
  obtain ⟨hcg, -⟩ := hF.cache
  have tCache := tab 16 h.cx.ctrl (⟨h.cx.t.mask, h.cx.t.items, h.cx.t.ctrl, fun _ ↦ 0, fun _ ↦ ()⟩ :
      ProverAsm.Model.Segments.RawTable Unit)
    (fun hm ↦ by simp [overAfter, hblk 16 _ _ (by decide) hm])
    (fun hm ↦ by dsimp only at hm; simp [emptyCtrls, hm]) hcg.ctrlBytes
  have inB : ∀ {b : Region}, b ∈ overBefore h → AgreeAt d d' b.1 b.2 := fun hb' ↦
    agB _ (by simp [hb'])
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf v hv ↦ by
    obtain ⟨v', hv', hin⟩ := hF.linkVecs.mem i hi hf
    rw [vecHdr_unique hv' hv] at hin
    exact vec_agree (fun b hb' ↦ agB b (by simp [overAfter, hin b hb'])) hv.2.2.2
  have hS := Scalars.of_full hF
  exact {
    seg := {
      events := VecHdrAt.agree hA.events (agS0 24 (by decide))
      event := fun i hi ↦ EventAt.agree (hA.event i hi) (vec_elem_agree (fun b hb' ↦ inB (by
        simp [overBefore, hb'])) hA.events.2.2.2 hi)
      fixups := VecHdrAt.agree hA.fixups (agS 24 24 (by decide) (by decide) (by decide))
      fixup := fun i hi ↦ FixupAt.agree (hA.fixup i hi) (vec_elem_agree (fun b hb' ↦ inB (by
        simp [overBefore, hb'])) hA.fixups.2.2.2 hi)
      pending := VecHdrAt.agree hA.pending (agS 48 24 (by decide) (by decide) (by decide))
      seeds := CellTableAt.agree hA.seeds (agS 88 32 (by decide) (by decide) (by decide)) tSeeds.1 tSeeds.2
      overlay := hO
      links := LinksAt.agree hA.links (agS 152 32 (by decide) (by decide) (by decide)) tLinks.1 tLinks.2 hvecs
      own := ⟨WordAt.of_agree hA.own.1 (agS 224 4 (by decide) (by decide) (by decide)),
        WordAt.of_agree hA.own.2.1 (agS 228 4 (by decide) (by decide) (by decide)),
        WordAt.of_agree hA.own.2.2.1 (agS 232 4 (by decide) (by decide) (by decide)),
        WordAt.of_agree hA.own.2.2.2 (agS 236 4 (by decide) (by decide) (by decide))⟩
      next := ⟨WordAt.of_agree hA.next.1 (agS 240 4 (by decide) (by decide) (by decide)),
        WordAt.of_agree hA.next.2 (agS 244 4 (by decide) (by decide) (by decide))⟩
      used := WordAt.of_agree hS.used (agS 248 8 (by decide) (by decide) (by decide))
      parLo := WordAt.of_agree hS.parLo (agS 256 4 (by decide) (by decide) (by decide))
      counts := WordAt.of_agree hS.counts (agS 260 4 (by decide) (by decide) (by decide))
      abandoned := hab }
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide) (by decide) (by decide)) tSeeds.1 tSeeds.2
    overGen := hG
    linksGen := GenTableAt.agree hF.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes]) (agS 152 32 (by decide) (by decide) (by decide))
      tLinks.1 tLinks.2
    cache := CacheAt.agree hF.cache (agS 192 32 (by decide) (by decide) (by decide)) tCache.1 tCache.2
    pending := PendingAt.agree hF.pending (vec_agree (fun b hb' ↦ inB
      (List.mem_append_left _ (List.mem_append_right _ hb'))) hA.pending.2.2.2)
    nbump := WordAt.of_agree hS.nbump (agS 265 1 (by decide) (by decide) (by decide))
    linkVecs := LinkVecsIn.agree hF.linkVecs fun i hi hf ↦ (tLinks.2 i hi hf).sub (o := 8) (by decide)
    pages := ⟨WordAt.of_agree hF.pages.1 (agS 72 8 (by decide) (by decide) (by decide)),
      WordAt.of_agree hF.pages.2 (agS 80 8 (by decide) (by decide) (by decide))⟩
    g := WordAt.of_agree hF.g (agS 184 8 (by decide) (by decide) (by decide)) }

/-- **A byte of `XB`**: not the runtime's, data memory, in a region apart from the call's stack, the
segment and the overlay's block. -/
theorem xb_facts (O : SegOn E.rt (S + 176) σ sa h s pg pgt ga n gh tb m) {p : BitVec 64}
    (hp : XB h s pg pgt ga n gh tb p) : ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ∃ x : Region,
      NoWrap x.1 x.2 ∧ InRange x.1 x.2 p ∧
      Apart x.1 x.2 (rspOf m - BitVec.ofNat 64 (S + 176)) (S + 176 + 8) ∧
      ∀ r ∈ (sa, segBytes) :: overBlock h, Apart x.1 x.2 r.1 r.2 := by
  have H := O.held
  have hb := blocks_over h
  have hrest := H.rest_apart hb
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have hself : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := List.mem_cons_self
  have hob : ∀ r ∈ (sa, segBytes) :: overBlock h, r ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hself
    · rw [hR]; simp [hr]
  have hapS := (List.pairwise_cons.mp H.disj.2).1
  rcases hp with ⟨x, hx, hpx⟩ | hp | ⟨c, hc, hpc⟩ | hp | hp
  · have hx' : x ∈ (fixedRegs sa ga pgt n pg ++ overBefore h) ++ (overAfter h ++ gh.blocks s.mem.g) := by
      simp only [fixedRegs, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢; tauto
    have hxR : x ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
      rw [hR]; simp only [List.mem_append] at hx' ⊢; tauto
    have hxT : x ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
        gh.blocks s.mem.g := by
      rw [hb]; simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢; tauto
    obtain ⟨h1, -, h3⟩ := O.foot (.inl ⟨x, hxR, hpx⟩)
    refine ⟨h1, h3, x, H.disj.1 x hxR, hpx, O.stack x hxR, fun r hr ↦ ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact Hints.apart_symm (hapS x hxT)
    · exact hrest x hx' r hr
  · obtain ⟨h1, -, h3⟩ := O.foot (.inr (.inl hp))
    refine ⟨h1, h3, ?_⟩
    have hT := H.table
    rcases hp with hp | ⟨y, rfl, b, hbb, hpb⟩
    · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, hp, O.tableOff.1,
        fun r hr ↦ Hints.apart_symm (H.offTable r (hob r hr)).1⟩
    · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hbb), hpb, O.tableOff.2 y rfl b hbb,
        fun r hr ↦ Hints.apart_symm ((H.offTable r (hob r hr)).2 y rfl b hbb)⟩
  · obtain ⟨h1, -, h3⟩ := O.foot (.inr (.inr ⟨c, hc, hpc⟩))
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
    exact ⟨h1, h3, (c, 16), hnw, hpc, O.emptyStack c hc, fun r hr ↦ hap r (hob r hr)⟩
  · obtain ⟨hby, -, ⟨h1, h2, h3⟩, h4⟩ := O.pools.1 SegWalk.overPoolLabel (by simp)
    refine ⟨?_, ?_, (addrOf SegWalk.overPoolLabel, 16), h1, hp, h2, fun r hr ↦ h4 r (hob r hr)⟩
    · have := h3 _ hp
      rwa [base_off] at this
    · exact SegWalk.mapped_byte (k := 16) (fun i hi ↦ by
        rw [hby i (by simpa [SegWalk.poolBytes] using hi)]; rfl) hp
  · obtain ⟨hby, ⟨h1, h2, h3⟩, h4⟩ := O.pools.2
    refine ⟨?_, ?_, (addrOf SegWalk.unwrittenLabel, 32), h1, hp, h2, fun r hr ↦ h4 r (hob r hr)⟩
    · have := h3 _ hp
      rwa [base_off] at this
    · exact SegWalk.mapped_byte (k := 32) (fun i hi ↦ by
        rw [hby i (by simpa using hi)]; rfl) hp

omit [Host] in
/-- The stack with the frame is the call's. -/
theorem stk_eq (h1 : S + 176 ≤ (rspOf m).toNat) :
    (rspOf m - BitVec.ofNat 64 176).toNat = (rspOf m).toNat - 176 ∧
      rspOf m - BitVec.ofNat 64 176 - BitVec.ofNat 64 S = rspOf m - BitVec.ofNat 64 (S + 176) := by
  have hlt := (rspOf m).isLt
  refine ⟨ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega), ?_⟩
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]

/-- **The fixed regions** of a call on the segment's machine. -/
theorem SegOn.overGeo (O : SegOn E.rt (S + 176) σ sa h s pg pgt ga n gh tb m) (hE : E.Ok)
    (hin : SegIn E (S + 176) sa h s pg pgt ga n gh m) :
    (ctx E S sa h s pg pgt ga n gh tb m).Geo := by
  obtain ⟨hS1, hS2, -⟩ := O.rt.1
  obtain ⟨e1, e2⟩ := stk_eq hS1
  have hself : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := List.mem_cons_self
  have hstk : (ctx E S sa h s pg pgt ga n gh tb m).stk =
      (rspOf m - BitVec.ofNat 64 (S + 176), S + 176 + 8) := Prod.ext e2 rfl
  have hmem : (addrOf overRehashPoolLabel, 16) ∈ HashTable.poolRegions SegWalk.segConsts := by
    simp [HashTable.poolRegions, SegWalk.segConsts, addrOf]
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := O.segConsts.2 _ hmem
  have hal := (O.segConsts.1 (overRehashPoolLabel, List.replicate 16 HashTable.ctrlDeleted)
    (by simp [SegWalk.segConsts])).2
  have hstn := stack_noWrap O.rt.1
  refine ⟨by show S ≤ (rspOf m - BitVec.ofNat 64 176).toNat; omega,
    by show (rspOf m - BitVec.ofNat 64 176).toNat + 184 ≤ _; omega, O.held.disj.1 _ hself, ?_,
    ⟨h1, hal, ?_, Hints.apart_symm (h3 _ hself)⟩, O.held.got _ hself, fun l hl i hi hp ↦ ?_,
    fun p hX hw ↦ ?_, hE.live, fun q h ↦ hin.stk q (by rw [hstk] at h; exact h), fun d q hq ↦ hq.elim
      (fun h ↦ hE.stk d q (hin.stk q (by rw [hstk] at h; exact h))) (hin.seg d q),
    fun d q h ↦ hin.pools d q ⟨(addrOf overRehashPoolLabel, 16), by simp [walkRo, segPoolRegions, hmem], h⟩⟩
  · rw [hstk]; exact Hints.apart_symm (O.stack _ hself)
  · rw [hstk]; exact Hints.apart_symm h2
  · rw [hstk] at hp; exact O.rt.2.2.2.2.2 l hl i hi hp
  · obtain ⟨-, -, x, hxn, hpx, hxs, hxr⟩ := xb_facts O hX
    have hnwS : NoWrap sa segBytes := O.held.disj.1 _ hself
    rcases hw with hw | hw | hw
    · rw [hstk] at hw
      exact not_inRange_of_apart' hxn hstn hxs hpx (inRange_mono hw (show S + 176 ≤ S + 176 + 8 by omega))
    · exact not_inRange_of_apart' hxn hnwS (hxr _ List.mem_cons_self) hpx
        (inRange_of_off (o := 120) (k := 32) hnwS (by decide) hw)
    · exact not_inRange_of_apart' hxn hnwS (hxr _ List.mem_cons_self) hpx
        (inRange_of_off (o := 264) (k := 1) hnwS (by decide) hw)

/-- **A segment's overlay is held.** -/
theorem SegOn.overHeld (O : SegOn E.rt (S + 176) σ sa h s pg pgt ga n gh tb m)
    (hin : SegIn E (S + 176) sa h s pg pgt ga n gh m) :
    ∃ g, OH (ctx E S sa h s pg pgt ga n gh tb m) σ m.dmem h.x.overCtrl g s.seg.overlay ∧
      segO g = h.x.over := by
  have H := O.held
  obtain ⟨g, ht, hg⟩ := OTab.of_seg H.full.seg.overlay H.full.overGen
  have hmask : g.mask = h.x.over.mask := by rw [← hg]; rfl
  have hob : ob h.x.overCtrl g = overBlock h := by rw [ob, hmask]
  obtain ⟨hS1, hS2, hS3⟩ := O.rt.1
  obtain ⟨-, e2⟩ := stk_eq hS1
  have hstk : (ctx E S sa h s pg pgt ga n gh tb m).stk =
      (rspOf m - BitVec.ofNat 64 (S + 176), S + 176 + 8) := Prod.ext e2 rfl
  have hself : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := List.mem_cons_self
  have hbl : ∀ b ∈ overBlock h, b ∈ h.blocks := fun b hb ↦ by rw [blocks_over]; simp [hb]
  have hstn := stack_noWrap O.rt.1
  have hlp : (addrOf overRehashPoolLabel, 16) ∈ HashTable.poolRegions SegWalk.segConsts := by
    simp [HashTable.poolRegions, SegWalk.segConsts, addrOf]
  obtain ⟨⟨hl1, hl2, hl3⟩, hl4⟩ := O.segConsts.2 _ hlp
  have hlb := O.segConsts.1 (overRehashPoolLabel, List.replicate 16 HashTable.ctrlDeleted)
    (by simp [SegWalk.segConsts])
  have offR : ∀ {x : Region} {p}, NoWrap x.1 x.2 → (∀ r ∈ overBlock h, Apart x.1 x.2 r.1 r.2) →
      InRange x.1 x.2 p → ¬ InRegions (overBlock h) p := fun h1 h2 h3 ⟨b, hb, hp⟩ ↦
    not_inRange_of_apart' h1 (H.disj.1 b (mem_segRegions (hbl b hb))) (h2 b hb) h3 hp
  refine ⟨g, ⟨ht, O.rt.2.1, O.rt.2.2.1, O.rt.2.2.2.2.1, fun b hb ↦ (H.live b (hbl b (hob ▸ hb))).1,
    fun p hp ↦ ?_, hlb.1, fun h0 ↦ ?_⟩, hg⟩
  · rw [hob]
    rcases hp with (hp | hp | hp) | hp
    · rw [hstk] at hp
      refine ⟨SegWalk.mapped_byte hS3 hp, O.rt.2.2.2.1 p hp, fun ⟨b, hb, h'⟩ ↦ ?_⟩
      exact not_inRange_of_apart' (H.disj.1 b (mem_segRegions (hbl b hb))) hstn
        (O.stack b (mem_segRegions (hbl b hb))) h' hp
    · have hp' : InRange sa segBytes p := hp
      exact ⟨SegWalk.mapped_byte (H.mapped _ List.mem_cons_self) hp', H.notOwned p ⟨_, hself, hp'⟩,
        offR (x := (sa, segBytes)) (H.disj.1 _ hself)
          (fun b hb ↦ (List.pairwise_cons.1 H.disj.2).1 b (by simp [hbl b hb])) hp'⟩
    · refine ⟨SegWalk.mapped_byte (k := 16) (fun i hi ↦
          Option.isSome_iff_exists.2 ⟨_, hlb.1 i (by simpa using hi)⟩) hp, ?_,
        offR (x := (addrOf overRehashPoolLabel, 16)) hl1
          (fun b hb ↦ hl4 b (mem_segRegions (hbl b hb))) hp⟩
      have := hl3 _ hp
      rwa [base_off] at this
    · obtain ⟨h1, h2, x, hxn, hpx, -, hxr⟩ := xb_facts O hp
      exact ⟨h2, h1, offR hxn (fun b hb ↦ hxr b (List.mem_cons_of_mem _ hb)) hpx⟩
  · -- The static group: off the segment and the stack; the pool's bytes are not all ones.
    have hce : h.x.overCtrl ∈ emptyCtrls h := by simp [emptyCtrls, ← hmask, h0]
    obtain ⟨hcn, -, -, -, hcr, -, hcb⟩ := H.empty _ hce
    have hcal := ht.tab.align
    have hc0 := hcb 0 (by simp)
    refine ⟨hcn, fun p hp hs ↦ ?_, hin.empty _ hce⟩
    rcases hs with hs | hs | hs
    · rw [hstk] at hs
      exact not_inRange_of_apart' hcn hstn (O.emptyStack _ hce) hp hs
    · exact not_inRange_of_apart' hcn (H.disj.1 _ hself) (hcr _ hself) hp hs
    · have e : addrOf overRehashPoolLabel = h.x.overCtrl := by
        have hal : (addrOf overRehashPoolLabel).toNat % 16 = 0 := hlb.2
        rw [ProverX64V3Clmul.Runtime.inRange_iff hl1] at hs
        rw [ProverX64V3Clmul.Runtime.inRange_iff hcn] at hp
        have hs' : (addrOf overRehashPoolLabel).toNat ≤ p.toNat ∧
            p.toNat < (addrOf overRehashPoolLabel).toNat + 16 := hs
        exact BitVec.eq_of_toNat_eq (by omega)
      have : m.dmem.get? (addrOf overRehashPoolLabel + BitVec.ofNat 64 0) = some HashTable.ctrlDeleted :=
        hlb.1 0 (by decide)
      rw [e, hc0] at this
      exact absurd (Option.some.inj this) (by decide)

omit [Host] in
/-- A region of the machine but the segment and the overlay's block. -/
theorem rest_mem {x : Region} (hx : x ∈ segRegions sa ga pgt n pg h gh s.mem.g) (hxs : x ≠ (sa, segBytes))
    (hxo : x ∉ overBlock h) : x ∈ ((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ overBefore h) ++
      (overAfter h ++ gh.blocks s.mem.g) := by
  rw [segRegions_split (blocks_over h)] at hx
  simp only [fixedRegs, List.cons_append, List.mem_append, List.mem_cons] at hx ⊢
  tauto

omit [Host] in
/-- These regions are the machine's. -/
theorem rest_sub {x : Region} (hx : x ∈ ((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ overBefore h) ++
    (overAfter h ++ gh.blocks s.mem.g)) : x ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
  rw [segRegions_split (blocks_over h)]
  simp only [fixedRegs, List.cons_append, List.mem_append, List.mem_cons] at hx ⊢
  tauto

/-- **A run that ends with the overlay held is the call's post**: the overlay's table `g'` at `ctrl'`
holding `ov`, the `abandoned` byte `ab`. -/
theorem over_post (O : SegOn E.rt (S + 176) σ sa h s pg pgt ga n gh tb m) (hE : E.Ok)
    (hin : SegIn E (S + 176) sa h s pg pgt ga n gh m) {g g' : OverG}
    {ctrl' : BitVec 64} {ov : Nat → Option OverV} {ks : List Nat} {ab : Bool}
    (h0 : OH (ctx E S sa h s pg pgt ga n gh tb m) σ m.dmem h.x.overCtrl g s.seg.overlay)
    (hg : segO g = h.x.over)
    (hs : OStep (ctx E S sa h s pg pgt ga n gh tb m) σ (ob h.x.overCtrl g) σ' (ob ctrl' g') m m')
    (h1 : OH (ctx E S sa h s pg pgt ga n gh tb m) σ' m'.dmem ctrl' g' ov)
    (he : g'.mask = 0 → ctrl' = h.x.overCtrl ∧ g.mask = 0) (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hdf : m'.df = false)
    (hab : WordAt m'.dmem (sa + 264#64) 1 (if ab then 1 else 0)) {ret : SegHdrs → MachineData → Prop}
    (hret : ret (setOverH h ctrl' (segO g')) m') :
    SegCallPost E.rt (S + 176) σ sa h s pg pgt ga n gh tb (setOverS s ov ks ab) (fun _ ↦ False) ret m m' := by
  have H := O.held
  have hmask : g.mask = h.x.over.mask := by rw [← hg]; rfl
  have hob : ob h.x.overCtrl g = overBlock h := by rw [ob, hmask]
  rw [hob] at hs
  have hoff : ∀ p, (ctx E S sa h s pg pgt ga n gh tb m).Stat p → Clear σ m.dmem (overBlock h) p :=
    fun p hp ↦ hob ▸ h0.off p hp
  have G := SegOn.overGeo O hE hin
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  obtain ⟨-, e2⟩ := stk_eq O.rt.1.1
  have hstk : (ctx E S sa h s pg pgt ga n gh tb m).stk =
      (rspOf m - BitVec.ofNat 64 (S + 176), S + 176 + 8) := Prod.ext e2 rfl
  have hb := blocks_over h
  have hb' := blocks_setOver h ctrl' (segO g')
  -- What the run keeps.
  have hX : ∀ p, XB h s pg pgt ga n gh tb p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hs.get (hoff p (.inr hp)) (G.xoff p hp)
  have hFoot : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 120#64) 32 p →
      ¬ InRange (sa + 264#64) 1 p → ¬ InRegions (overBlock h) p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp h2 h3 h4
    rcases hp with ⟨x, hx, hpx⟩ | hp | hp
    · by_cases hxs : x = (sa, segBytes)
      · subst hxs
        have hp' : InRange sa 272 p := hpx
        refine hs.get (hoff p (.inl (.inr (.inl hp')))) ?_
        rintro (hw | hw | hw)
        · rw [hstk] at hw
          exact not_inRange_of_apart' hnwS (stack_noWrap O.rt.1) (O.stack _ List.mem_cons_self) hpx
            (inRange_mono hw (show S + 176 ≤ S + 176 + 8 by omega))
        · exact h2 hw
        · exact h3 hw
      · by_cases hxo : x ∈ overBlock h
        · exact absurd ⟨x, hxo, hpx⟩ h4
        · exact hX p (.inl ⟨x, rest_mem hx hxs hxo, hpx⟩)
    · exact hX p (.inr (.inl hp))
    · exact hX p (.inr (.inr (.inl hp)))
  have full := SegFullAt.of_over (ks := ks) H hFoot h1.tab.overlay h1.tab.gen hab
  have hcells : ∀ k < pageCells * n, segReads (setOverS s ov ks ab).seg k = true →
      CellAt m'.dmem (cellAddr pg k) (s.mem.cells k) := fun k hk' hr ↦ by
    have hpk : k / pageCells < n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hpk, rfl⟩
    have hag' : AgreeAt m.dmem m'.dmem (pg (k / pageCells)) (cellBytes * pageCells) :=
      AgreeAt.of_inRange fun p hp ↦ hX p (.inl ⟨(pg (k / pageCells), cellBytes * pageCells), by simp [hpr], hp⟩)
    exact CellAt.agree (H.cells k hk' hr) (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32) (by
        unfold cellBytes pageCells
        have := Nat.mod_lt k (show 0 < 65536 by decide); omega))
  have hemp : ∀ c ∈ emptyCtrls (setOverH h ctrl' (segO g')), c ∈ emptyCtrls h := fun c hc ↦ by
    unfold emptyCtrls at hc ⊢
    simp only [setOverH, List.mem_append] at hc ⊢
    rcases hc with ((hc | hc) | hc) | hc
    · exact .inl (.inl (.inl hc))
    · by_cases h2 : (segO g').mask = 0
      · simp only [h2, ↓reduceIte] at hc
        obtain ⟨h3, h4⟩ := he h2
        rw [List.mem_singleton] at hc
        rw [hmask] at h4
        exact .inl (.inl (.inr (by simp [h4, hc, h3])))
      · simp only [h2, ↓reduceIte, List.not_mem_nil] at hc
    · exact .inl (.inr hc)
    · exact .inr hc
  have hblk : ∀ b ∈ HashTable.block 48 ctrl' (segO g').mask, b ∈ ob ctrl' g' := fun b hb ↦ hb
  have hla := hs.frame.2.2.1
  have held := SegHeld.swap (h' := setOverH h ctrl' (segO g')) (s' := setOverS s ov ks ab) O H.caps hb hb'
    ⟨fun b hb ↦ (h1.blk (hblk b hb)).2.1, block_pairwise⟩ (fun b hb ↦ (h1.blk (hblk b hb)).2.2.1)
    (.inr fun b hb p hp ↦ hs.src p ⟨b, hb, hp⟩) hs.live hs.frame.2.2.2.2.1
    hla hs.frame.2.2.2.2.2.1 hs.frame.1 hemp rfl full hcells fun p hp ↦ by
      rcases hp with hp | hp | hp | hp | ⟨c, hc, hp⟩
      · exact hX p (.inl ⟨(pgt, 8 * n), by simp, hp⟩)
      · exact hX p (.inl ⟨(ga, gpowBytes), by simp, hp⟩)
      · obtain ⟨x, hx, hp⟩ := hp
        exact hX p (.inl ⟨x, by simp [hx], hp⟩)
      · exact hX p (.inr (.inl hp))
      · exact hX p (.inr (.inr (.inl ⟨c, hemp c hc, hp⟩)))
  have htn : tableNew tb tb = [] := by cases tb <;> rfl
  have hold : ∀ p, InRegions (overBlock h) p → InRegions h.blocks p := fun p ⟨b, hbb, hp⟩ ↦
    ⟨b, by rw [hb]; simp [hbb], hp⟩
  refine ⟨hdf, hs.hole, σ', setOverH h ctrl' (segO g'), tb,
    ⟨⟨hsv, fun p hp ↦ hs.frame.1 p fun h' ↦ hp (h'.imp_right (hold p))⟩, hs.frame.2.1, hla, fun p hp ↦ hs.frame.2.2.2.1 p fun hh ↦ hp ?_, fun p hp ↦ ?_,
      hs.frame.2.2.2.2.2⟩, fun p hp ↦ ?_, held, rfl, fun _ ↦ rfl, fun b ↦ ?_, fun b hbm ↦ ?_,
    by simp [htn], hemp, hret⟩
  · rcases hh with hh | (hh | hh | hh) | hh | hh
    · exact .inl hh
    · rw [hstk] at hh; exact .inr (.inl hh)
    · exact .inr (.inr (.inl (.inl (.inl (inRange_of_off (o := 120) (k := 32) hnwS (by decide) hh)))))
    · exact .inr (.inr (.inl (.inl (.inl (inRange_of_off (o := 264) (k := 1) hnwS (by decide) hh)))))
    · exact .inr (.inr (.inl (.inl (.inr (.inl (hold p hh))))))
    · exact .inr (.inr (.inr hh))
  · rcases hs.frame.2.2.2.2.1 p hp with hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr (.inl (.inr (.inl (hold p hh)))))
  · rcases hs.frame.2.2.2.2.1 p hp with hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr (hold p hh))
  · -- the live blocks
    have hA : ∀ x ∈ overBefore h ++ overAfter h, x ∈ σ.live ∧ x ∉ overBlock h := fun x hx ↦ by
      have hxb : x ∈ h.blocks := by rw [hb]; simp only [List.mem_append] at hx ⊢; tauto
      refine ⟨(H.live x hxb).1, fun hxo ↦ ?_⟩
      have := apart_self_pos (H.rest_apart hb x (by simp only [List.mem_append] at hx ⊢; tauto) x hxo)
      have := H.pos x hxb
      omega
    rw [htn, List.append_nil, hs.live b, hb', hb]
    simp only [List.mem_append]
    constructor
    · rintro (⟨hl, hno⟩ | hn)
      · by_cases hx : b ∈ overBefore h ∨ b ∈ overAfter h
        · exact .inr (hx.elim (fun h1 ↦ .inl (.inl h1)) .inr)
        · exact .inl ⟨hl, fun hh ↦ hh.elim (fun hh ↦ hh.elim (fun h1 ↦ hx (.inl h1)) hno)
            fun h1 ↦ hx (.inr h1)⟩
      · exact .inr (.inl (.inr hn))
    · rintro (⟨hl, hno⟩ | ((hA1 | hn) | hC))
      · exact .inl ⟨hl, fun ho ↦ hno (.inl (.inr ho))⟩
      · exact .inl (hA b (List.mem_append_left _ hA1))
      · exact .inr hn
      · exact .inl (hA b (List.mem_append_right _ hC))
  · -- each new block an old one or handed out
    rw [hb'] at hbm
    simp only [List.mem_append] at hbm
    rcases hbm with (hA | hn) | hC
    · exact .inl (by rw [hb]; simp [hA])
    · refine .inr ⟨(h1.blk hn).1, (h1.blk hn).2.1, fun i hi ↦ ⟨?_, hla.1 b (h1.live b hn) i hi, fun hsr ↦ ?_⟩⟩
      · rcases hs.src _ ⟨b, hn, Hints.inRange_off0 hi⟩ with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inl h')
        · exact .inr (.inr (hold _ h'))
      · refine (h1.off (b.1 + BitVec.ofNat 64 i) (.inl (.inl ?_))).2.2 ⟨b, hn, Hints.inRange_off0 hi⟩
        rw [hstk]; exact hsr
    · exact .inl (by rw [hb]; simp [hC])

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
