module

public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model

/-!
# The inlined `Machine::put`'s writes to the segment's machine (x86-64)

`walk::<Segment>` inlines `Segment`'s `Machine::put` (`Put/Model.lean`). Each of its writes to the
machine's memory, with the machine it holds:

- `SegHeld.ensure`: `used` (`248` of the segment) set to `max used (c + 1)`: `s.ensure c`;
- the slot's 32 bytes rewritten: `SegHeld.setOwn` (an own cell in its page,
  `Callee/ReadK/Writes.lean`) and `SegHeld.setOver` (an overlay bucket), SegCache's;
- the abandoned flag: `SegHeld.abandon` (`HeldAgree.lean`);
- `SegHeld.event`: the event `Put` pushed into the events' `Vec` (its room already there), the
  length (`16` of the segment) plus one: `s.event e`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (Segment SegMem)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **`ensure(c)`** (`used = max(used, c + 1)`, `movq %rcx, 248(sa)`): memory changed on the
footprint only in `used`'s 8 bytes, which hold the new `used`. -/
theorem SegHeld.ensure (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 248#64) 8 p →
      d'.get? p = d.get? p)
    (hu : WordAt d' (sa + 248#64) 8 (max s.seg.used (c + 1))) :
    SegHeld σ d' sa h (s.ensure c) pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 248 ∨ 256 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨_, List.mem_cons_self, inRange_of_off hnwS hk' hp⟩)
      (not_both_off hnwS (o := o) (o' := 248) (k' := 8) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p hf hp ↦ hag p hf fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hu, WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      WordAt.of_agree sc.abandoned (hout 264 1 (by decide) (by decide)),
      WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide))⟩
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  have h0 : sa + 248#64 = (sa + 248#64) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rw [h0] at h'
  exact inRange_of_off hnw (by decide) h'

end

/-! ## The event's push -/

@[expose] public section

/-- The segment's blocks but the events' `Vec`'s. -/
def restBlocks (h : SegHdrs) : List Region :=
  h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x ++
    HashTable.block 48 h.x.overCtrl h.x.over.mask ++ HashTable.block 32 h.x.linkCtrl h.x.links.mask ++
    HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv

end

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

omit [Kraken.Labels] in
theorem blocks_eq (h : SegHdrs) : h.blocks = h.x.events.block 32 ++ restBlocks h := by
  simp only [SegHdrs.blocks, restBlocks, List.append_assoc]

/-- **An event pushed into the events' `Vec`** (`self.events.push(e)`, its room already there):
memory changed on the footprint only in the length's 8 bytes (`16` of the segment) and the new
element's 32 bytes, which hold the length plus one and the event. -/
theorem SegHeld.event (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    {e : ProverAsm.Model.Segments.Event}
    (hlt : s.seg.events.size < h.x.events.cap.toNat)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 16#64) 8 p →
      ¬ InRange (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p →
      d'.get? p = d.get? p)
    (hlen : WordAt d' (sa + 16#64) 8 (s.seg.events.size + 1))
    (he : EventAt d' (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) e) :
    SegHeld σ d' sa h (s.event e) pg pgt ga n gh tb := by
  -- The events' block `eb`, the new element's bytes inside it.
  have hcap : h.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  let eb : Region := (h.x.events.ptr, 32 * h.x.events.cap.toNat)
  have heb : h.x.events.block 32 = [eb] := by
    simp only [VecHdr.block, eb, show ¬ h.x.events.cap = 0 from hcap, ↓reduceIte]
  have hdisj := H.disj
  have hR : segRegions sa ga pgt n pg h gh s.mem.g = (sa, segBytes) :: (ga, gpowBytes) ::
      (pgt, 8 * n) :: (pageRegs pg n ++ eb :: (restBlocks h ++ gh.blocks s.mem.g)) := by
    rw [segRegions, blocks_eq, heb]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have memR : ∀ r, r ∈ segRegions sa ga pgt n pg h gh s.mem.g ↔ r = (sa, segBytes) ∨
      r = (ga, gpowBytes) ∨ r = (pgt, 8 * n) ∨ r ∈ pageRegs pg n ∨ r = eb ∨ r ∈ restBlocks h ∨
      r ∈ gh.blocks s.mem.g := fun r ↦ by
    rw [hR]; simp only [List.mem_cons, List.mem_append]
  have hpw := hdisj.2
  rw [hR] at hpw
  obtain ⟨hSa, hpw⟩ := List.pairwise_cons.1 hpw
  obtain ⟨hGa, hpw⟩ := List.pairwise_cons.1 hpw
  obtain ⟨hPgt, hpw⟩ := List.pairwise_cons.1 hpw
  obtain ⟨-, hpw2, hPgE⟩ := List.pairwise_append.1 hpw
  obtain ⟨hEb, -⟩ := List.pairwise_cons.1 hpw2
  have hnwS : NoWrap sa segBytes := hdisj.1 _ ((memR _).2 (.inl rfl))
  have hEbMem : eb = (sa, segBytes) ∨ eb = (ga, gpowBytes) ∨ eb = (pgt, 8 * n) ∨
      eb ∈ pageRegs pg n ∨ eb = eb ∨ eb ∈ restBlocks h ∨ eb ∈ gh.blocks s.mem.g :=
    .inr (.inr (.inr (.inr (.inl rfl))))
  have hnwE : NoWrap eb.1 eb.2 := hdisj.1 _ ((memR _).2 hEbMem)
  -- Every region but the segment and `eb` is apart from both.
  have other : ∀ r, (r = (ga, gpowBytes) ∨ r = (pgt, 8 * n) ∨ r ∈ pageRegs pg n ∨
      r ∈ restBlocks h ∨ r ∈ gh.blocks s.mem.g) →
      r ∈ segRegions sa ga pgt n pg h gh s.mem.g ∧ Apart sa segBytes r.1 r.2 ∧
        Apart eb.1 eb.2 r.1 r.2 := by
    intro r hr
    refine ⟨(memR r).2 ?_, hSa r ?_, ?_⟩
    · rcases hr with hr | hr | hr | hr | hr <;> simp only [hr, true_or, or_true]
    · rcases hr with hr | hr | hr | hr | hr <;>
        simp only [hr, List.mem_cons, List.mem_append, true_or, or_true]
    rcases hr with rfl | rfl | hr | hr | hr
    · exact Hints.apart_symm (hGa eb (List.mem_cons_of_mem _
        (List.mem_append_right _ List.mem_cons_self)))
    · exact Hints.apart_symm (hPgt eb (List.mem_append_right _ List.mem_cons_self))
    · exact Hints.apart_symm (hPgE r hr eb List.mem_cons_self)
    · exact hEb r (List.mem_append_left _ hr)
    · exact hEb r (List.mem_append_right _ hr)
  have hSaEb : Apart sa segBytes eb.1 eb.2 := hSa eb (by simp)
  -- The bytes that changed.
  have h16 : ∀ p, InRange (sa + 16#64) 8 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 16) (k := 8) hnwS (by decide) hp
  have hslot : ∀ p, InRange (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p →
      InRange eb.1 eb.2 p := fun p hp ↦
    inRange_of_off (o := 32 * s.seg.events.size) (k := 32) hnwE
      (by show 32 * s.seg.events.size + 32 ≤ 32 * h.x.events.cap.toNat; omega) hp
  -- A region apart from the segment and from `eb` agrees.
  have agR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart sa segBytes r.1 r.2 →
      Apart eb.1 eb.2 r.1 r.2 → AgreeAt d d' r.1 r.2 := fun r hr h1 h2 ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨r, hr, hp⟩)
      (fun hs ↦ not_inRange_of_apart' hnwS (hdisj.1 r hr) h1 (h16 p hs) hp)
      (fun hs ↦ not_inRange_of_apart' hnwE (hdisj.1 r hr) h2 (hslot p hs) hp)
  have agO : ∀ r, (r = (ga, gpowBytes) ∨ r = (pgt, 8 * n) ∨ r ∈ pageRegs pg n ∨
      r ∈ restBlocks h ∨ r ∈ gh.blocks s.mem.g) → AgreeAt d d' r.1 r.2 := fun r hr ↦
    let ⟨h0, h1, h2⟩ := other r hr; agR r h0 h1 h2
  have agB : ∀ b ∈ restBlocks h, AgreeAt d d' b.1 b.2 := fun b hb ↦
    agO b (.inr (.inr (.inr (.inl hb))))
  -- The segment's bytes off the length agree.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 16 ∨ 24 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦
    AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨(sa, segBytes), (memR _).2 (.inl rfl), inRange_of_off hnwS hok hp⟩)
        (not_both_off hnwS (o := o) (o' := 16) (k' := 8) hok (by decide) (by omega) hp)
        (fun hs ↦ not_inRange_of_apart' hnwS hnwE hSaEb (inRange_of_off hnwS hok hp) (hslot p hs))
  have agS0 : ∀ k, k ≤ 16 → AgreeAt d d' sa k := fun k hk' ↦ by
    have := agS 0 k (by unfold segBytes; omega) (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  -- The events' old elements agree.
  have agEv : ∀ i < s.seg.events.size,
      AgreeAt d d' (h.x.events.ptr + BitVec.ofNat 64 (32 * i)) 32 := fun i hi ↦
    AgreeAt.of_inRange fun p hp ↦ by
      have hin : InRange eb.1 eb.2 p :=
        inRange_of_off (o := 32 * i) (k := 32) hnwE (by show 32 * i + 32 ≤ 32 * h.x.events.cap.toNat; omega) hp
      exact hag p (.inl ⟨eb, (memR _).2 hEbMem, hin⟩)
        (fun hs ↦ not_inRange_of_apart' hnwS hnwE hSaEb (h16 p hs) hin)
        (not_both_off hnwE (o := 32 * i) (k := 32) (o' := 32 * s.seg.events.size) (k' := 32)
          (by show 32 * i + 32 ≤ 32 * h.x.events.cap.toNat; omega) (by show _ ≤ 32 * h.x.events.cap.toNat; omega)
          (by omega) hp)
  -- The static groups and `TABLE` agree.
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦ AgreeAt.of_inRange fun p hp ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
    exact hag p (.inr (.inr ⟨c, hc, hp⟩))
      (fun hs ↦ not_inRange_of_apart' hnwS hnw (Hints.apart_symm (hap _ ((memR _).2 (.inl rfl))))
        (h16 p hs) hp)
      (fun hs ↦ not_inRange_of_apart' hnwE hnw
        (Hints.apart_symm (hap _ ((memR _).2 hEbMem))) (hslot p hs) hp)
  have hE := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈ restBlocks h) →
      (t.mask = 0 → ctrl ∈ emptyCtrls h) →
      (∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) →
      AgreeAt d d' ctrl (t.mask + 16) ∧
        ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
          AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size :=
    fun size ctrl t hb he hc ↦ table_agree (fun hm ↦ agB _ (hb hm)) fun hm ↦
      ⟨agE ctrl (he hm), static_ctrl (hE ctrl (he hm)) hc⟩
  have hblk : ∀ size ctrl mask, size % 16 = 0 → mask ≠ 0 →
      HashTable.block size ctrl mask = [(ctrl - BitVec.ofNat 64 (size * (mask + 1)),
        size * (mask + 1) + mask + 1 + 16)] := fun size ctrl mask h16' hm ↦ by
    simp [HashTable.block, hm, ctrlOff_of_dvd h16']
  have hF := H.full
  have hA := hF.seg
  have tSeeds := tab 40 h.x.seedCtrl h.x.seeds
    (fun hm ↦ by simp [restBlocks, seedBlock, hm, cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tOver := tab 48 h.x.overCtrl h.x.over
    (fun hm ↦ by simp [restBlocks, hblk 48 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.overlay.hdr.ctrlBytes
  have tLinks := tab 32 h.x.linkCtrl h.x.links
    (fun hm ↦ by simp [restBlocks, hblk 32 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.links.hdr.ctrlBytes
  obtain ⟨hcg, -⟩ := hF.cache
  have tCache := tab 16 h.cx.ctrl (⟨h.cx.t.mask, h.cx.t.items, h.cx.t.ctrl, fun _ ↦ 0, fun _ ↦ ()⟩ :
      ProverAsm.Model.Segments.RawTable Unit)
    (fun hm ↦ by simp [restBlocks, hblk 16 _ _ (by decide) hm])
    (fun hm ↦ by dsimp only at hm; simp [emptyCtrls, hm]) hcg.ctrlBytes
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf v hv ↦ by
    obtain ⟨v', hv', hin⟩ := hF.linkVecs.mem i hi hf
    rw [vecHdr_unique hv' hv] at hin
    exact vec_agree (fun b hb ↦ agB b (by simp [restBlocks, hin b hb])) hv.2.2.2
  have sc := Scalars.of_full hF
  have hev : (s.event e).seg.events = s.seg.events.push e := rfl
  have hsize : (s.event e).seg.events.size = s.seg.events.size + 1 := by
    rw [hev, Array.size_push]
  have seg : SegAt d' sa h.x (s.event e).seg := {
    events := by
      rw [hsize]
      exact ⟨wAgree0 hA.events.1 (agS0 8 (by decide)) (by decide),
        wAgreeLit 8 hA.events.2.1 (agS0 16 le_rfl) (by decide), hlen, by omega⟩
    event := fun i hi ↦ by
      have hi' : i < s.seg.events.size + 1 := hsize ▸ hi
      simp only [hev, Array.getElem_push]
      split
      · next hlt' => exact EventAt.agree (hA.event i hlt') (agEv i hlt')
      · next hlt' =>
        obtain rfl : i = s.seg.events.size := by omega
        exact he
    fixups := VecHdrAt.agree hA.fixups (agS 24 24 (by decide) (by decide))
    fixup := fun i hi ↦ FixupAt.agree (hA.fixup i hi) (vec_elem_agree (fun b hb' ↦ agB b (by
      simp [restBlocks, hb'])) hA.fixups.2.2.2 hi)
    pending := VecHdrAt.agree hA.pending (agS 48 24 (by decide) (by decide))
    seeds := CellTableAt.agree hA.seeds (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
    overlay := OverTableAt.agree hA.overlay (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
    links := LinksAt.agree hA.links (agS 152 32 (by decide) (by decide)) tLinks.1 tLinks.2 hvecs
    own := ⟨wAgree hA.own.1 (agS 224 4 (by decide) (by decide)),
      wAgree hA.own.2.1 (agS 228 4 (by decide) (by decide)),
      wAgree hA.own.2.2.1 (agS 232 4 (by decide) (by decide)),
      wAgree hA.own.2.2.2 (agS 236 4 (by decide) (by decide))⟩
    next := ⟨wAgree hA.next.1 (agS 240 4 (by decide) (by decide)),
      wAgree hA.next.2 (agS 244 4 (by decide) (by decide))⟩
    used := wAgree sc.used (agS 248 8 (by decide) (by decide))
    parLo := wAgree sc.parLo (agS 256 4 (by decide) (by decide))
    counts := wAgree sc.counts (agS 260 4 (by decide) (by decide))
    abandoned := wAgree sc.abandoned (agS 264 1 (by decide) (by decide)) }
  have full : SegFullAt d' sa h (s.event e).seg pgt ga n := {
    seg := seg
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
    overGen := GenTableAt.agree hF.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
      (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
    linksGen := GenTableAt.agree hF.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes]) (agS 152 32 (by decide) (by decide))
      tLinks.1 tLinks.2
    cache := CacheAt.agree hF.cache (agS 192 32 (by decide) (by decide)) tCache.1 tCache.2
    pending := PendingAt.agree hF.pending (vec_agree (fun b hb' ↦ agB b (by
      simp [restBlocks, hb'])) hA.pending.2.2.2)
    nbump := wAgree sc.nbump (agS 265 1 (by decide) (by decide))
    linkVecs := LinkVecsIn.agree hF.linkVecs fun i hi hf ↦
      (tLinks.2 i hi hf).sub (o := 8) (by decide)
    pages := ⟨wAgree hF.pages.1 (agS 72 8 (by decide) (by decide)),
      wAgree hF.pages.2 (agS 80 8 (by decide) (by decide))⟩
    g := wAgree hF.g (agS 184 8 (by decide) (by decide)) }
  -- The events' block agrees off the new element; every block is live as before.
  have hpgt := agO (pgt, 8 * n) (.inr (.inl rfl))
  have hga := agO (ga, gpowBytes) (.inl rfl)
  have notChanged : ∀ {b : BitVec 64} {k : Nat} {p : BitVec 64}, NoWrap b k →
      Apart sa segBytes b k → Apart eb.1 eb.2 b k → InRange b k p →
      ¬ InRange (sa + 16#64) 8 p ∧
        ¬ InRange (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p :=
    fun hnw h1 h2 hp ↦ ⟨fun hs ↦ not_inRange_of_apart' hnwS hnw h1 (h16 _ hs) hp,
      fun hs ↦ not_inRange_of_apart' hnwE hnw h2 (hslot _ hs) hp⟩
  refine {
    full := full
    pageCount := H.pageCount
    page := fun i hi ↦ wAgreeOff (o := 8 * i) (H.page i hi) hpgt (by omega)
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    cells := fun k hk' hr ↦ by
      have hpk : k / pageCells < n := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hk'
      have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
        List.mem_map.2 ⟨_, List.mem_range.2 hpk, rfl⟩
      have hag' := agO _ (.inr (.inr (.inl hpr)))
      exact CellAt.agree (H.cells k hk' hr) (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32)
        (by
          unfold cellBytes pageCells
          have := Nat.mod_lt k (show 0 < 65536 by decide); omega))
    live := fun b hb' ↦ ⟨(H.live b hb').1, fun i hi ↦ hk _ ((H.live b hb').2.1 i hi),
      (H.live b hb').2.2⟩
    gpow := GPowAt.of_agree H.gpow fun p hp ↦ by
      rcases hp with hp | ⟨r, hr, hp⟩
      · exact hga.get hp
      · exact (agO r (.inr (.inr (.inr (.inr hr))))).get hp
    inv := H.inv
    gLive := fun b hb' ↦ ⟨(H.gLive b hb').1, fun i hi ↦ hk _ ((H.gLive b hb').2.1 i hi),
      (H.gLive b hb').2.2⟩
    table := DlogTableAt.of_agree H.table hk fun p hp ↦ by
      have hfoot : Foot sa h s pg pgt ga n gh tb p := .inr (.inl hp)
      have hT := H.table
      obtain ⟨hTA, hTB⟩ := H.offTable (sa, segBytes) ((memR _).2 (.inl rfl))
      obtain ⟨hTA', hTB'⟩ := H.offTable eb ((memR _).2 hEbMem)
      rcases hp with hp | ⟨x, hx, b, hb', hp⟩
      · obtain ⟨n1, n2⟩ := notChanged hT.2.1 hTA hTA' hp
        exact hag p hfoot n1 n2
      · subst hx
        obtain ⟨-, -, -, -, -, -, -, -, hdj⟩ := hT
        obtain ⟨n1, n2⟩ := notChanged (hdj.1.1 b (List.mem_cons_of_mem _ hb')) (hTB _ rfl b hb')
          (hTB' _ rfl b hb') hp
        exact hag p hfoot n1 n2
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := H.offTable
    vtable := H.vtable
    empty := fun c hc ↦ by
      obtain ⟨hnw, hm, ho, hgt, hap, hot, hby⟩ := H.empty c hc
      exact ⟨hnw, fun i hi ↦ hk _ (hm i hi), ho, hgt, hap, hot,
        BytesAt.agree hby (by simpa using agE c hc)⟩
    pos := H.pos
    caps := H.caps
    pagesPos := H.pagesPos
    consts := H.consts
    vtableOff := H.vtableOff }

end

end ProverX64V3Clmul.Execute.SegWalk
