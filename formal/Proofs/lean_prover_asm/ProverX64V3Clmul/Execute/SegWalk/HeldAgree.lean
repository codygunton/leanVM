module

public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Hints.Words

/-!
# A segment's machine where memory agrees (x86-64)

`SegHeld` (`Execute/SegWalk/Held.lean`) reads memory in its footprint (`Foot`): the machine's
regions (`segRegions`), `TABLE`'s memory and the static empty groups of its empty tables. Its
scalars (`used`, `parLo`, `counts`, `abandoned`, `nbump`, the segment's bytes `248` to `266`) are
what a run writes most. `SegHeld.scalars`: the machine holds in memory `d'` that agrees with `d` on
the footprint but the scalars, a machine `s'` whose segment differs from `s`'s only in its scalars
(`SameBody`), whose scalars `d'` holds (`Scalars`). `SegHeld.agree`: memory that agrees on the
whole footprint holds the same machine. `SegHeld.scalarsT`, `SegHeld.agreeT`: the same with
`bounded_dlog`'s table changed (a call that may build `TABLE`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Segment SegMem Over Event Fixup)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **What `SegHeld` reads**: the machine's regions, `TABLE`'s memory, the static empty groups. -/
def Foot [Kraken.Labels] (sa : BitVec 64) (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64)
    (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr) (tb : Option GPowHdr) (p : BitVec 64) : Prop :=
  InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p ∨ TableMem tb p ∨
    ∃ c ∈ emptyCtrls h, InRange c 16 p

/-- The segment's scalars' bytes: `used` (`248`), `parLo`, `counts`, `abandoned`, `nbump` (`265`). -/
def scalarsAt (sa : BitVec 64) : BitVec 64 → Prop := InRange (sa + 248#64) 18

/-- **The segment's scalars in memory.** -/
structure Scalars (d : DataMem) (sa : BitVec 64) (g : Segment) : Prop where
  used : WordAt d (sa + 248#64) 8 g.used
  parLo : WordAt d (sa + 256#64) 4 g.parLo
  counts : WordAt d (sa + 260#64) 4 g.counts
  abandoned : WordAt d (sa + 264#64) 1 (if g.abandoned then 1 else 0)
  nbump : WordAt d (sa + 265#64) 1 g.nbump

/-- **Two segments alike but for their scalars** (and what memory does not hold: the overlay's
order of entry, the rows). -/
structure SameBody (g g' : Segment) : Prop where
  own : g'.own = g.own
  next : g'.next = g.next
  parLo : g'.parLo = g.parLo
  seeds : g'.seeds = g.seeds
  overlay : g'.overlay = g.overlay
  links : g'.links = g.links
  events : g'.events = g.events
  fixups : g'.fixups = g.fixups
  pending : g'.pending = g.pending
  cache : g'.cache = g.cache

/-! ## Ranges -/

section ranges

variable {d d' : DataMem}

theorem inRange_toNat {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n) :
    InRange a n p ↔ a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n :=
  ProverX64V3Clmul.Runtime.inRange_iff hnw

/-- A byte of the range at offset `o` of `n` bytes from `a`, inside them, is one of them. -/
theorem inRange_of_off {a p : BitVec 64} {n o k : Nat} (hnw : NoWrap a n) (hk : o + k ≤ n)
    (hp : InRange (a + BitVec.ofNat 64 o) k p) : InRange a n p := by
  unfold InRange at hp ⊢
  have h1 : p - a = (p - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by ring
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold NoWrap at hnw
  have : o < 2 ^ 64 := by have := a.isLt; omega
  rw [Nat.mod_eq_of_lt this]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- Two ranges at offsets of a region that does not wrap, apart as offsets, share no byte. -/
theorem not_both_off {a p : BitVec 64} {n o k o' k' : Nat} (hnw : NoWrap a n) (hk : o + k ≤ n)
    (hk' : o' + k' ≤ n) (hsep : o + k ≤ o' ∨ o' + k' ≤ o)
    (hp : InRange (a + BitVec.ofNat 64 o) k p) : ¬ InRange (a + BitVec.ofNat 64 o') k' p := by
  intro hp'
  have h0 : ∀ {x q : BitVec 64}, ¬ InRange x 0 q := fun h ↦ by unfold InRange at h; omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e ↦ h0 (e ▸ hp)
  have hk0' : 0 < k' := Nat.pos_of_ne_zero fun e ↦ h0 (e ▸ hp')
  unfold NoWrap at hnw
  have hlt : ∀ q, q < n → (a + BitVec.ofNat 64 q).toNat = a.toNat + q := fun q hq ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := a.isLt; omega)
  rw [inRange_toNat (by unfold NoWrap; rw [hlt o (by omega)]; omega), hlt o (by omega)] at hp
  rw [inRange_toNat (by unfold NoWrap; rw [hlt o' (by omega)]; omega), hlt o' (by omega)] at hp'
  omega

/-- `ctrl - x` from the block's base `ctrl - c`, `x ≤ c`. -/
theorem sub_eq_base_add (ctrl : BitVec 64) {c x : Nat} (h : x ≤ c) :
    ctrl - BitVec.ofNat 64 x = (ctrl - BitVec.ofNat 64 c) + BitVec.ofNat 64 (c - x) := by
  have : BitVec.ofNat 64 c = BitVec.ofNat 64 (c - x) + BitVec.ofNat 64 x := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [this]; ring

/-- `ctrl` from the block's base `ctrl - c`. -/
theorem eq_base_add (ctrl : BitVec 64) (c : Nat) :
    ctrl = (ctrl - BitVec.ofNat 64 c) + BitVec.ofNat 64 c := by ring

/-- The table's control bytes and full buckets agree where its block or its static group does. -/
theorem table_agree {size : Nat} {ctrl : BitVec 64} {mask : Nat}
    {ctrlB : Nat → UInt8}
    (hblk : mask ≠ 0 → AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (mask + 1)))
      (size * (mask + 1) + mask + 1 + 16))
    (hemp : mask = 0 → AgreeAt d d' ctrl 16 ∧ ∀ j < 16, ctrlB j = 0xFF) :
    AgreeAt d d' ctrl (mask + 16) ∧
      ∀ i ≤ mask, (ctrlB i).toNat < 0x80 → AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size := by
  by_cases hm : mask = 0
  · obtain ⟨ha, hff⟩ := hemp hm
    subst hm
    refine ⟨ha.sub0 (by omega), fun i hi hf ↦ ?_⟩
    have : i = 0 := by omega
    subst this
    rw [hff 0 (by decide)] at hf
    exact absurd hf (by decide)
  · have hb := hblk hm
    refine ⟨?_, fun i hi _ ↦ ?_⟩
    · rw [eq_base_add ctrl (size * (mask + 1))]
      exact hb.sub (by omega)
    · rw [sub_eq_base_add ctrl (c := size * (mask + 1)) (Nat.mul_le_mul_left _ (by omega))]
      refine hb.sub ?_
      have e1 : size * (mask + 1) = size * (i + 1) + size * (mask - i) := by
        rw [← Nat.mul_add]; congr 1; omega
      have e2 : size * (mask - i) + size ≤ size * (mask + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- A byte of a range where memory agrees. -/
theorem AgreeAt.get {b p : BitVec 64} {n : Nat} (h : AgreeAt d d' b n) (hp : InRange b n p) :
    d'.get? p = d.get? p := by
  have := h _ hp
  rwa [show b + BitVec.ofNat 64 (p - b).toNat = p by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this

theorem Mapped.kept {a : BitVec 64} {n : Nat} (h : Mapped d a n) (hk : Kept d d') : Mapped d' a n :=
  fun i hi ↦ hk _ (h i hi)

/-- The elements of a `Vec` of `size`-byte elements agree where its block does. -/
theorem vec_agree {v : VecHdr} {size len : Nat} (hblk : ∀ b ∈ v.block size, AgreeAt d d' b.1 b.2)
    (hle : len ≤ v.cap.toNat) : AgreeAt d d' v.ptr (size * len) := by
  by_cases hl : len = 0
  · subst hl; intro i hi; omega
  have hc : v.cap ≠ 0 := fun e ↦ by rw [e] at hle; simp at hle; omega
  have := hblk (v.ptr, size * v.cap.toNat) (by simpa [VecHdr.block] using hc)
  exact this.sub0 (Nat.mul_le_mul_left _ hle)

/-- Element `i` of a `Vec` agrees where its block does. -/
theorem vec_elem_agree {v : VecHdr} {size len : Nat}
    (hblk : ∀ b ∈ v.block size, AgreeAt d d' b.1 b.2) (hle : len ≤ v.cap.toNat) {i : Nat}
    (hi : i < len) : AgreeAt d d' (v.ptr + BitVec.ofNat 64 (size * i)) size :=
  (vec_agree hblk hle).sub (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)

/-- Two `Vec` headers at one address are one. -/
theorem vecHdr_unique {a : BitVec 64} {v v' : VecHdr} {len len' : Nat} (h : VecHdrAt d a v len)
    (h' : VecHdrAt d a v' len') : v = v' := by
  obtain ⟨⟨-, hc⟩, ⟨-, hp⟩, -⟩ := h
  obtain ⟨⟨-, hc'⟩, ⟨-, hp'⟩, -⟩ := h'
  cases v; cases v'
  simp only [VecHdr.mk.injEq]
  exact ⟨BitVec.eq_of_toNat_eq (hc.symm.trans hc'), BitVec.eq_of_toNat_eq (hp.symm.trans hp')⟩

/-- `ctrlOff` of a size that is a multiple of 16. -/
theorem ctrlOff_of_dvd {size b : Nat} (h : size % 16 = 0) :
    HashTable.ctrlOff size b = size * b := by
  unfold HashTable.ctrlOff
  have : size * b % 16 = 0 := by rw [Nat.mul_mod, h]; simp
  omega

end ranges

/-! ## The machine where memory agrees -/

section held

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- An empty table's control bytes are its static group's, all `EMPTY`. -/
theorem static_ctrl {c : BitVec 64} {mask : Nat} {ctrlB : Nat → UInt8}
    (hbytes : BytesAt d c (List.replicate 16 0xFF))
    (hctrl : ∀ j < mask + 16, d.get? (c + BitVec.ofNat 64 j) = some (ctrlB j)) :
    ∀ j < 16, ctrlB j = 0xFF := fun j hj ↦ by
  have h1 := hctrl j (by omega)
  have h2 := hbytes j (by simpa using hj)
  rw [h1] at h2
  have : (List.replicate 16 (0xFF : UInt8))[j]'(by simpa using hj) = 0xFF := List.getElem_replicate ..
  exact Option.some.inj (h2.trans (congrArg some this))

/-- **The machine where memory agrees on its footprint but the scalars and `TABLE`**, with a
segment alike but for its scalars, which memory holds, and `bounded_dlog`'s table `tb'`, held in
`d'` and off the machine's regions, its static groups and the vtable's word. -/
theorem SegHeld.scalarsT (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hk : ∀ p, (InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p ∨
      ∃ c ∈ emptyCtrls h, InRange c 16 p) → (d.get? p).isSome → (d'.get? p).isSome)
    (hag : ∀ p, (InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p ∨
      ∃ c ∈ emptyCtrls h, InRange c 16 p) → ¬ scalarsAt sa p → d'.get? p = d.get? p)
    (hmem : s'.mem = s.mem) (hb : SameBody s.seg s'.seg) (hsc : Scalars d' sa s'.seg)
    {tb' : Option GPowHdr} (htab : DlogTableAt σ d' tb')
    (hoff : OffTable tb' (segRegions sa ga pgt n pg h gh s.mem.g))
    (hoffE : ∀ c ∈ emptyCtrls h, OffTable tb' [(c, 16)])
    (hvt : OffTable tb' [(addrOf vtableLabel + 32#64, 8)]) :
    SegHeld σ d' sa h s' pg pgt ga n gh tb' := by
  have hg : s'.mem.g = s.mem.g := by rw [hmem]
  -- The regions.
  have hdisj := H.disj
  have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  have hscS : ∀ p, scalarsAt sa p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 248) (k := 18) hnwS (by decide) hp
  -- A region apart from the segment agrees.
  have agR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart sa segBytes r.1 r.2 →
      AgreeAt d d' r.1 r.2 := fun r hr hap ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨r, hr, hp⟩) fun hs ↦
      not_inRange_of_apart' hnwS (hdisj.1 r hr) hap (hscS p hs) hp
  have agT : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, AgreeAt d d' r.1 r.2 := fun r hr ↦
    agR r (List.mem_cons_of_mem _ hr) (hapS r hr)
  have agB : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2 := fun b hb ↦ agT b (by simp [hb])
  -- The segment's bytes below the scalars agree.
  have agS : ∀ o k, o + k ≤ 248 → AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok ↦
    AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨(sa, segBytes), List.mem_cons_self,
        inRange_of_off hnwS (by unfold segBytes; omega) hp⟩)
        (not_both_off hnwS (o := o) (o' := 248) (k' := 18) (by unfold segBytes; omega)
          (by decide) (.inl hok) hp)
  -- The static groups agree.
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inr ⟨c, hc, hp⟩) fun hs ↦ by
      obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
      exact not_inRange_of_apart' hnwS hnw (hap _ List.mem_cons_self).symm (hscS p hs) hp
  have hE := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  -- A table's control bytes and full buckets, from its block or its static group.
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈ h.blocks) →
      (t.mask = 0 → ctrl ∈ emptyCtrls h) →
      (∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) →
      AgreeAt d d' ctrl (t.mask + 16) ∧
        ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
          AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size :=
    fun size ctrl t hb he hc ↦ table_agree (fun hm ↦ agB _ (hb hm)) fun hm ↦
      ⟨agE ctrl (he hm), static_ctrl (hE ctrl (he hm)) hc⟩
  have hblk : ∀ size ctrl mask, size % 16 = 0 → mask ≠ 0 →
      HashTable.block size ctrl mask = [(ctrl - BitVec.ofNat 64 (size * (mask + 1)),
        size * (mask + 1) + mask + 1 + 16)] := fun size ctrl mask h16 hm ↦ by
    simp [HashTable.block, hm, ctrlOff_of_dvd h16]
  have hF := H.full
  have hA := hF.seg
  -- The tables.
  have tSeeds := tab 40 h.x.seedCtrl h.x.seeds
    (fun hm ↦ by simp [SegHdrs.blocks, seedBlock, hm, Args.cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tOver := tab 48 h.x.overCtrl h.x.over
    (fun hm ↦ by simp [SegHdrs.blocks, hblk 48 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.overlay.hdr.ctrlBytes
  have tLinks := tab 32 h.x.linkCtrl h.x.links
    (fun hm ↦ by simp [SegHdrs.blocks, hblk 32 _ _ (by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.links.hdr.ctrlBytes
  obtain ⟨hcg, -⟩ := hF.cache
  have tCache := tab 16 h.cx.ctrl (⟨h.cx.t.mask, h.cx.t.items, h.cx.t.ctrl, fun _ ↦ 0, fun _ ↦ ()⟩ :
      ProverAsm.Model.Segments.RawTable Unit)
    (fun hm ↦ by simp [SegHdrs.blocks, hblk 16 _ _ (by decide) hm])
    (fun hm ↦ by dsimp only at hm; simp [emptyCtrls, hm]) hcg.ctrlBytes
  -- The links' `Vec`s.
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf v hv ↦ by
    obtain ⟨v', hv', hin⟩ := hF.linkVecs.mem i hi hf
    rw [vecHdr_unique hv' hv] at hin
    exact vec_agree (fun b hb ↦ agB b (by simp [SegHdrs.blocks, hin b hb])) hv.2.2.2
  have agS0 : ∀ k, k ≤ 248 → AgreeAt d d' sa k := fun k hk' ↦ by
    have := agS 0 k (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have inB : ∀ {b : Region}, b ∈ h.blocks → AgreeAt d d' b.1 b.2 := fun hb' ↦ agB _ hb'
  obtain ⟨m', g'⟩ := s'
  dsimp only at hmem hb hsc hg ⊢
  subst hmem
  have hreads : ∀ k, segReads g' k = segReads s.seg k := fun k ↦ by
    unfold segReads segOwn segForeign; rw [hb.own, hb.next, hb.parLo]
  have seg : SegAt d' sa h.x g' := {
    events := by
      rw [hb.events]; exact VecHdrAt.agree hA.events (agS0 24 (by decide))
    event := fun i hi ↦ by
      simp only [hb.events] at hi ⊢
      exact EventAt.agree (hA.event i hi) (vec_elem_agree (fun b hb' ↦ inB (by
        simp [SegHdrs.blocks, hb'])) hA.events.2.2.2 hi)
    fixups := by
      rw [hb.fixups]; exact VecHdrAt.agree hA.fixups (agS 24 24 (by decide))
    fixup := fun i hi ↦ by
      simp only [hb.fixups] at hi ⊢
      exact FixupAt.agree (hA.fixup i hi) (vec_elem_agree (fun b hb' ↦ inB (by
        simp [SegHdrs.blocks, hb'])) hA.fixups.2.2.2 hi)
    pending := by
      rw [hb.pending]; exact VecHdrAt.agree hA.pending (agS 48 24 (by decide))
    seeds := by
      rw [hb.seeds]
      exact CellTableAt.agree hA.seeds (agS 88 32 (by decide)) tSeeds.1 tSeeds.2
    overlay := by
      rw [hb.overlay]
      exact OverTableAt.agree hA.overlay (agS 120 32 (by decide)) tOver.1 tOver.2
    links := by
      rw [hb.links]
      exact LinksAt.agree hA.links (agS 152 32 (by decide)) tLinks.1 tLinks.2 hvecs
    own := by
      rw [hb.own]
      exact ⟨wAgreeLit 224 hA.own.1 (agS0 248 le_rfl) (by decide),
        wAgreeLit 228 hA.own.2.1 (agS0 248 le_rfl) (by decide),
        wAgreeLit 232 hA.own.2.2.1 (agS0 248 le_rfl) (by decide),
        wAgreeLit 236 hA.own.2.2.2 (agS0 248 le_rfl) (by decide)⟩
    next := by
      rw [hb.next]
      exact ⟨wAgreeLit 240 hA.next.1 (agS0 248 le_rfl) (by decide),
        wAgreeLit 244 hA.next.2 (agS0 248 le_rfl) (by decide)⟩
    used := hsc.used
    parLo := hsc.parLo
    counts := hsc.counts
    abandoned := hsc.abandoned }
  have full : SegFullAt d' sa h g' pgt ga n := {
    seg := seg
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide)) tSeeds.1 tSeeds.2
    overGen := GenTableAt.agree hF.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
      (agS 120 32 (by decide)) tOver.1 tOver.2
    linksGen := GenTableAt.agree hF.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes]) (agS 152 32 (by decide))
      tLinks.1 tLinks.2
    cache := by
      rw [hb.cache]
      exact CacheAt.agree hF.cache (agS 192 32 (by decide)) tCache.1 tCache.2
    pending := by
      rw [hb.pending]
      exact PendingAt.agree hF.pending (vec_agree (fun b hb' ↦ inB (by
        simp [SegHdrs.blocks, hb'])) hA.pending.2.2.2)
    nbump := hsc.nbump
    linkVecs := LinkVecsIn.agree hF.linkVecs fun i hi hf ↦
      (tLinks.2 i hi hf).sub (o := 8) (by decide)
    pages := ⟨wAgreeLit 72 hF.pages.1 (agS0 248 le_rfl) (by decide),
      wAgreeLit 80 hF.pages.2 (agS0 248 le_rfl) (by decide)⟩
    g := wAgreeLit 184 hF.g (agS0 248 le_rfl) (by decide) }
  have hpgt : (pgt, 8 * n) ∈ segRegions sa ga pgt n pg h gh s.mem.g := by simp [segRegions]
  refine {
    full := full
    pageCount := H.pageCount
    page := fun i hi ↦ wAgreeOff (o := 8 * i) (H.page i hi) (agR _ hpgt (hapS _ (by simp)))
      (by omega)
    mapped := fun r hr i hi ↦ hk _ (.inl ⟨r, by
      simp only [segRegions, List.mem_cons, List.mem_append] at hr ⊢; tauto, ProverX64V3Clmul.Hints.inRange_off0 hi⟩) (H.mapped r hr i hi)
    cells := fun k hk' hr ↦ by
      rw [hreads] at hr
      have hpk : k / pageCells < n := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hk'
      have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
        List.mem_map.2 ⟨_, List.mem_range.2 hpk, rfl⟩
      have hag' : AgreeAt d d' (pg (k / pageCells)) (cellBytes * pageCells) :=
        agT (pg (k / pageCells), cellBytes * pageCells) (by simp [hpr])
      exact CellAt.agree (H.cells k hk' hr) (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32) (by
          unfold cellBytes pageCells
          have := Nat.mod_lt k (show 0 < 65536 by decide); omega))
    live := fun b hb' ↦ ⟨(H.live b hb').1, fun i hi ↦ hk _ (.inl ⟨b, by
      simp only [segRegions, List.mem_cons, List.mem_append]; tauto, ProverX64V3Clmul.Hints.inRange_off0 hi⟩) ((H.live b hb').2.1 i hi),
      (H.live b hb').2.2⟩
    gpow := GPowAt.of_agree H.gpow fun p hp ↦ by
      rcases hp with hp | hp
      · exact (agT (ga, gpowBytes) (by simp)).get hp
      · obtain ⟨r, hr, hp⟩ := hp
        exact (agT r (by simp [hr])).get hp
    inv := H.inv
    gLive := fun b hb' ↦ ⟨(H.gLive b hb').1, fun i hi ↦ hk _ (.inl ⟨b, by
      simp only [segRegions, List.mem_cons, List.mem_append]; tauto, ProverX64V3Clmul.Hints.inRange_off0 hi⟩) ((H.gLive b hb').2.1 i hi),
      (H.gLive b hb').2.2⟩
    table := htab
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := hoff
    empty := fun c hc ↦ by
      obtain ⟨hnw, hm, ho, hgt, hap, -, hby⟩ := H.empty c hc
      exact ⟨hnw, fun i hi ↦ hk _ (.inr ⟨c, hc, ProverX64V3Clmul.Hints.inRange_off0 hi⟩) (hm i hi), ho, hgt, hap, hoffE c hc,
        BytesAt.agree hby (by simpa using agE c hc)⟩
    pos := H.pos
    caps := H.caps
    pagesPos := H.pagesPos
    consts := H.consts
    vtable := H.vtable
    vtableOff := hvt }

/-- **The machine where memory agrees on its footprint but the scalars**, with a segment alike but
for its scalars, which memory holds. -/
theorem SegHeld.scalars (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ scalarsAt sa p → d'.get? p = d.get? p)
    (hmem : s'.mem = s.mem) (hb : SameBody s.seg s'.seg) (hsc : Scalars d' sa s'.seg) :
    SegHeld σ d' sa h s' pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have notSc : ∀ {b : BitVec 64} {k : Nat} {p : BitVec 64}, NoWrap b k → Apart sa segBytes b k →
      InRange b k p → ¬ scalarsAt sa p := fun hnw hap hp hs ↦
    not_inRange_of_apart' hnwS hnw hap (inRange_of_off (o := 248) (k := 18) hnwS (by decide) hs) hp
  refine H.scalarsT (fun p _ ↦ hk p) (fun p hp ↦ hag p (hp.elim .inl fun h ↦ .inr (.inr h))) hmem hb hsc
    (DlogTableAt.of_agree H.table fun p hp ↦ hag p (.inr (.inl hp)) fun hs ↦ ?_) H.offTable
    (fun c hc ↦ (H.empty c hc).2.2.2.2.2.1) H.vtableOff
  have hT := H.table
  obtain ⟨hTA, hTB⟩ := H.offTable (sa, segBytes) List.mem_cons_self
  rcases hp with hp | ⟨x, hx, b, hb', hp⟩
  · exact notSc hT.2.1 hTA hp hs
  · subst hx
    obtain ⟨-, -, -, -, -, -, -, -, hdj, -⟩ := hT
    exact notSc (hdj.1 b (List.mem_cons_of_mem _ hb')) (hTB x rfl b hb') hp hs

omit [Kraken.Labels] in
/-- A segment's scalars in memory, from the segment in full. -/
theorem Scalars.of_full {g : Segment} (hF : SegFullAt d sa h g pgt ga n) : Scalars d sa g :=
  ⟨hF.seg.used, hF.seg.parLo, hF.seg.counts, hF.seg.abandoned, hF.nbump⟩

omit [Kraken.Labels] in
/-- A byte's word. -/
theorem wordAt1_of {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) : WordAt d a 1 b.toNat :=
  ⟨fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a, h]; rfl,
   by
    have h' : d[a]? = some b := h
    simp [wordOf, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a, h']⟩

/-- **The abandoned flag set** (`self.abandoned = true`, `movb $1, 264(sa)`): memory changed only
in that byte, which holds `1`. -/
theorem SegHeld.abandon (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (sa + 264#64) 1)) (h1 : d'.get? (sa + 264#64) = some 1) :
    SegHeld σ d' sa h s.abandon pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 264 ∨ 265 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hs p (not_both_off hnwS (o := o) (o' := 264) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p _ hp ↦ hs p fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hout 248 8 (by decide) (by decide)),
      WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      by simpa [SegMem.abandon] using wordAt1_of h1,
      WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide))⟩
  have hb : sa + 264#64 = (sa + 248#64) + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]; rfl
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  rw [hb] at h'
  exact inRange_of_off hnw (by decide) h'

/-- **The machine where memory agrees on its footprint.** -/
theorem SegHeld.agree (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → d'.get? p = d.get? p) :
    SegHeld σ d' sa h s pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hseg : ∀ p, InRange sa segBytes p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inl ⟨_, List.mem_cons_self, hp⟩)
  have hsc : ∀ o k, o + k ≤ segBytes → AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok ↦
    AgreeAt.of_inRange fun p hp ↦ hseg p (inRange_of_off hnwS hok hp)
  have sc := Scalars.of_full H.full
  exact H.scalars hk (fun p hp _ ↦ hag p hp) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hsc 248 8 (by decide)),
      WordAt.of_agree sc.parLo (hsc 256 4 (by decide)),
      WordAt.of_agree sc.counts (hsc 260 4 (by decide)),
      WordAt.of_agree sc.abandoned (hsc 264 1 (by decide)),
      WordAt.of_agree sc.nbump (hsc 265 1 (by decide))⟩

/-- **The machine where memory agrees on its footprint but `TABLE`**, with `bounded_dlog`'s table
`tb'`, held in `d'` and off the machine's regions, its static groups and the vtable's word. -/
theorem SegHeld.agreeT (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hag : ∀ p, (InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p ∨
      ∃ c ∈ emptyCtrls h, InRange c 16 p) → d'.get? p = d.get? p)
    {tb' : Option GPowHdr} (htab : DlogTableAt σ d' tb')
    (hoff : OffTable tb' (segRegions sa ga pgt n pg h gh s.mem.g))
    (hoffE : ∀ c ∈ emptyCtrls h, OffTable tb' [(c, 16)])
    (hvt : OffTable tb' [(addrOf vtableLabel + 32#64, 8)]) :
    SegHeld σ d' sa h s pg pgt ga n gh tb' := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hsc : ∀ o k, o + k ≤ segBytes → AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨_, List.mem_cons_self, inRange_of_off hnwS hok hp⟩)
  have sc := Scalars.of_full H.full
  exact H.scalarsT (fun p hp hm ↦ (hag p hp).symm ▸ hm) (fun p hp _ ↦ hag p hp) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hsc 248 8 (by decide)),
      WordAt.of_agree sc.parLo (hsc 256 4 (by decide)),
      WordAt.of_agree sc.counts (hsc 260 4 (by decide)),
      WordAt.of_agree sc.abandoned (hsc 264 1 (by decide)),
      WordAt.of_agree sc.nbump (hsc 265 1 (by decide))⟩ htab hoff hoffE hvt

end held

end

end ProverX64V3Clmul.Execute.SegWalk
