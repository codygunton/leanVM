module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `walk::<Segment>`'s row (x86-64): the segment's machine after the drain's writes

`Machine::row`, inlined, writes three things to the segment besides the fixups' `grow_one`:

| write | lemma |
|---|---|
| the pending counts' length `0` (`Vec::drain(..)`, `movq $0, 64(sa)`) | `SegHeld.pendClear` |
| a fixup pushed (its 12 bytes, the length plus one at `40`) | `SegHeld.fixupPush` |
| `nbump = 0` (`movb $0, 265(sa)`) | `SegHeld.nbumpZero` |

The first two are `SegHeld.vecSet`: memory changed on the footprint only in a `Vec`'s header and
block, which hold the new segment's header and elements.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (Segment SegMem Fixup)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **A write to a `Vec` of the segment, its header and block**: memory changed on the footprint
only in the `Vec` `v`'s 24 header bytes and its block, which hold its header with the new segment's
length and the new segment's elements; the new segment alike but for `v`'s elements. -/
theorem SegHeld.vecSet (v : SegVec) (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    {g' : Segment} (hRest : v.Rest s.seg g')
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + BitVec.ofNat 64 v.off) 24 p →
      ¬ InRegions ((v.hdr h.x).block v.size) p → d'.get? p = d.get? p)
    (hhdr : VecHdrAt d' (sa + BitVec.ofNat 64 v.off) (v.hdr h.x) (v.len g'))
    (hel : v.ElemsAt d' (v.hdr h.x).ptr g') :
    SegHeld σ d' sa h { s with seg := g' } pg pgt ga n gh tb := by
  have hb := SegVec.blocks_split v h
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have hrest := H.rest_apart hb
  have hdisj := H.disj
  have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  have hvo : v.off + 24 ≤ segBytes := by have := v.off_le; unfold segBytes; omega
  have hhS : ∀ p, InRange (sa + BitVec.ofNat 64 v.off) 24 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off hnwS hvo hp
  -- The `Vec`'s blocks lie apart from the segment.
  have hoS : ∀ q ∈ (v.hdr h.x).block v.size, Apart sa segBytes q.1 q.2 := fun q hq ↦
    hrest (sa, segBytes) (by simp [fixedRegs]) q hq
  have hoR : ∀ q ∈ (v.hdr h.x).block v.size, q ∈ segRegions sa ga pgt n pg h gh s.mem.g :=
    fun q hq ↦ by rw [hR]; simp [hq]
  have notO : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, (∀ q ∈ (v.hdr h.x).block v.size,
      Apart x.1 x.2 q.1 q.2) → ∀ p, InRange x.1 x.2 p → ¬ InRegions ((v.hdr h.x).block v.size) p :=
    fun x hx hap p hp ⟨q, hq, hpq⟩ ↦
      not_inRange_of_apart' (hdisj.1 x hx) (hdisj.1 q (hoR q hq)) (hap q hq) hp hpq
  -- A region of the machine apart from the segment and the blocks agrees.
  have agX : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart sa segBytes x.1 x.2 →
      (∀ q ∈ (v.hdr h.x).block v.size, Apart x.1 x.2 q.1 q.2) → AgreeAt d d' x.1 x.2 :=
    fun x hx h1 h2 ↦ AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨x, hx, hp⟩)
      (fun hs ↦ not_inRange_of_apart' hnwS (hdisj.1 x hx) h1 (hhS p hs) hp)
      (notO x hx h2 p hp)
  have agO : ∀ x, x ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g → x ∈ (fixedRegs sa ga pgt n pg ++ v.before h) ++
      (v.after h ++ gh.blocks s.mem.g) → AgreeAt d d' x.1 x.2 := fun x h1 h2 ↦
    agX x (by rw [hR]; simp only [List.mem_append] at h2 ⊢; tauto) (hapS x h1) (hrest x h2)
  -- The segment's bytes but the header.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ v.off ∨ v.off + 24 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨(sa, segBytes), List.mem_cons_self, inRange_of_off hnwS hok hp⟩)
      (not_both_off hnwS (o' := v.off) (k' := 24) hok hvo (by omega) hp)
      (notO (sa, segBytes) List.mem_cons_self hoS p (inRange_of_off hnwS hok hp))
  -- The static groups.
  have agE : ∀ e ∈ emptyCtrls h, AgreeAt d d' e 16 := fun e he ↦ AgreeAt.of_inRange fun p hp ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty e he
    exact hag p (.inr (.inr ⟨e, he, hp⟩))
      (fun hs ↦ not_inRange_of_apart' hnw hnwS (hap _ List.mem_cons_self) hp (hhS p hs))
      (fun ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' hnw (hdisj.1 q (hoR q hq)) (hap q (hoR q hq)) hp hpq)
  have full : SegFullAt d' sa h g' pgt ga n := by
    have := SegFullAt.of_vec v H (y := v.hdr h.x) (g' := g') hRest agS
      (fun b hb' ↦ agO b
        (by rw [hb]; simp only [List.mem_append, List.cons_append, List.mem_cons] at hb' ⊢; tauto)
        (by simp only [List.mem_append] at hb' ⊢; tauto))
      agE hhdr hel
    rwa [SegVec.setHdr_self] at this
  refine H.of_full (s' := { s with seg := g' }) H.caps hk rfl rfl (fun p hp ↦ ?_) full rfl rfl
    fun k hk' hr ↦ ?_
  · rcases hp with hp | hp | ⟨r, hr, hp⟩ | hp | ⟨e, he, hp⟩
    · exact (agO (pgt, 8 * n) (by simp) (by simp [fixedRegs])).get hp
    · exact (agO (ga, gpowBytes) (by simp) (by simp [fixedRegs])).get hp
    · exact (agO r (by simp [hr]) (by simp [hr])).get hp
    · obtain ⟨x, hxnw, hxS, hpx⟩ : ∃ x : Region, NoWrap x.1 x.2 ∧
          (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 x.1 x.2) ∧
            InRange x.1 x.2 p := by
        have hT := H.table
        rcases hp with hp | ⟨z, rfl, b, hb, hpb⟩
        · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, fun r hr ↦ (H.offTable r hr).1, hp⟩
        · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb),
            fun r hr ↦ (H.offTable r hr).2 z rfl b hb, hpb⟩
      exact hag p (.inr (.inl hp))
        (fun hs ↦ not_inRange_of_apart' hnwS hxnw (hxS _ List.mem_cons_self) (hhS p hs) hpx)
        (fun ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' (hdisj.1 q (hoR q hq)) hxnw (hxS _ (hoR q hq))
          hpq hpx)
    · exact (agE e he).get hp
  · have hr' : segReads s.seg k = true := by
      unfold segReads segOwn segForeign at hr ⊢
      rw [hRest.own, hRest.next, hRest.parLo] at hr
      exact hr
    obtain ⟨-, -, hj⟩ := cellAddr_toNat H hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
    have hag' : AgreeAt d d' (pg (k / pageCells)) (cellBytes * pageCells) :=
      agO (pg (k / pageCells), cellBytes * pageCells) (by simp [hpr])
        (by simp [fixedRegs, hpr])
    exact CellAt.agree (H.cells k hk' hr')
      (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32) (by
          unfold cellBytes pageCells
          have := Nat.mod_lt k (show 0 < 65536 by decide); omega))

/-- A segment's byte at `o`, `k` bytes, as a byte of the segment. -/
theorem seg_off (H : SegHeld σ d sa h s pg pgt ga n gh tb) {o k : Nat} (hok : o + k ≤ segBytes)
    {p : BitVec 64} (hp : InRange (sa + BitVec.ofNat 64 o) k p) : InRange sa segBytes p :=
  inRange_of_off (H.disj.1 _ List.mem_cons_self) hok hp

/-- **The pending counts emptied** (`Vec::drain(..)` sets the length `0` at `64`): memory changed
only in the length's 8 bytes, which hold `0`. -/
theorem SegHeld.pendClear (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (sa + 64#64) 8)) (h0 : WordAt d' (sa + 64#64) 8 0) :
    SegHeld σ d' sa h { s with seg.pending := #[] } pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hA := H.full.seg
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 64 ∨ 72 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hs p (not_both_off hnwS (o' := 64) (k' := 8) hok (by decide) (by omega) hp)
  refine H.vecSet .pending hk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w hw ↦ by
      cases w <;> first | exact absurd rfl hw | exact ⟨rfl, fun _ _ h ↦ h⟩⟩
    (fun p _ h1 _ ↦ hs p fun h2 ↦ h1 ?_) ?_ (fun i hi ↦ absurd hi (by simp))
  · have e : sa + 64#64 = (sa + BitVec.ofNat 64 SegVec.pending.off) + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc]; rfl
    rw [e] at h2
    exact inRange_widen (o := 16) (k := 8) (N := 24) (by decide) (by decide) h2
  · show VecHdrAt d' (sa + 48#64) h.x.pending 0
    exact ⟨wAgree hA.pending.1 (agS 48 8 (by decide) (.inl (by decide))),
      wAgreeLit 8 hA.pending.2.1 (agS 48 16 (by decide) (.inl (by decide))) (by decide),
      by rw [show sa + 48#64 + 16#64 = sa + 64#64 by rw [BitVec.add_assoc]; rfl]; exact h0,
      Nat.zero_le _⟩

/-- **A fixup pushed** (`Vec<Fixup>`, its room there): memory changed only in the length's 8 bytes
(`40` of the segment) and the new element's 12 bytes, which hold the length plus one and the
fixup. -/
theorem SegHeld.fixupPush (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {f : Fixup}
    (hlt : s.seg.fixups.size < h.x.fixups.cap.toNat)
    (hs : SameOutside d d' (fun p ↦ InRange (sa + 40#64) 8 p ∨
      InRange (h.x.fixups.ptr + BitVec.ofNat 64 (12 * s.seg.fixups.size)) 12 p))
    (hlen : WordAt d' (sa + 40#64) 8 (s.seg.fixups.size + 1))
    (hf : FixupAt d' (h.x.fixups.ptr + BitVec.ofNat 64 (12 * s.seg.fixups.size)) f) :
    SegHeld σ d' sa h { s with seg.fixups := s.seg.fixups.push f } pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hA := H.full.seg
  have hcap : h.x.fixups.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hblk : (SegVec.fixups.hdr h.x).block SegVec.fixups.size =
      [(h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat)] := by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]
  have hb := SegVec.blocks_split .fixups h
  rw [hblk] at hb
  have hqS : Apart sa segBytes h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) :=
    H.rest_apart hb (sa, segBytes) (by simp [fixedRegs]) (h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat) List.mem_cons_self
  have hqR : (h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat) ∈
      segRegions sa ga pgt n pg h gh s.mem.g := by
    rw [segRegions_split hb]; simp
  have hnwq : NoWrap h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) := H.disj.1 _ hqR
  have hslot : ∀ p, InRange (h.x.fixups.ptr + BitVec.ofNat 64 (12 * s.seg.fixups.size)) 12 p →
      InRange h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) p := fun p hp ↦
    inRange_of_off (o := 12 * s.seg.fixups.size) (k := 12) hnwq (by omega) hp
  -- A byte of the segment is not the slot's.
  have segNot : ∀ p, InRange sa segBytes p →
      ¬ InRange (h.x.fixups.ptr + BitVec.ofNat 64 (12 * s.seg.fixups.size)) 12 p := fun p hp hq ↦
    not_inRange_of_apart' hnwS hnwq hqS hp (hslot p hq)
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 40 ∨ 48 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hs p fun h' ↦ h'.elim (not_both_off hnwS (o' := 40) (k' := 8) hok (by decide) (by omega) hp)
      (segNot p (inRange_of_off hnwS hok hp))
  have agEl : AgreeAt d d' h.x.fixups.ptr (12 * s.seg.fixups.size) :=
    AgreeAt.of_inRange fun p hp ↦ by
      have hin : InRange h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) p := by
        unfold InRange at hp ⊢; omega
      have hp0 : InRange (h.x.fixups.ptr + BitVec.ofNat 64 0) (12 * s.seg.fixups.size) p := by
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine hs p fun h' ↦ h'.elim (fun hs' ↦ not_inRange_of_apart' hnwq hnwS
        (Hints.apart_symm hqS) hin (inRange_of_off (o := 40) (k := 8) hnwS (by decide) hs')) ?_
      exact not_both_off hnwq (o := 0) (o' := 12 * s.seg.fixups.size) (k' := 12) (by omega)
        (by omega) (.inl (by omega)) hp0
  refine H.vecSet .fixups hk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w hw ↦ by
      cases w <;> first | exact absurd rfl hw | exact ⟨rfl, fun _ _ h ↦ h⟩⟩
    (fun p _ h1 h2 ↦ hs p fun h' ↦ h'.elim (fun h3 ↦ h1 ?_) fun h3 ↦ h2 ?_) ?_ ?_
  · have e : sa + 40#64 = (sa + BitVec.ofNat 64 SegVec.fixups.off) + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc]; rfl
    rw [e] at h3
    exact inRange_widen (o := 16) (k := 8) (N := 24) (by decide) (by decide) h3
  · rw [hblk]
    exact ⟨_, List.mem_singleton_self _, hslot p h3⟩
  · show VecHdrAt d' (sa + 24#64) h.x.fixups (s.seg.fixups.push f).size
    rw [Array.size_push]
    exact ⟨wAgree hA.fixups.1 (agS 24 8 (by decide) (.inl (by decide))),
      wAgreeLit 8 hA.fixups.2.1 (agS 24 16 (by decide) (.inl (by decide))) (by decide),
      by rw [show sa + 24#64 + 16#64 = sa + 40#64 by rw [BitVec.add_assoc]; rfl]; exact hlen,
      by omega⟩
  · intro i hi
    show FixupAt d' (h.x.fixups.ptr + BitVec.ofNat 64 (12 * i)) (s.seg.fixups.push f)[i]
    rw [Array.size_push] at hi
    simp only [Array.getElem_push]
    split
    · next hi' =>
      exact FixupAt.agree (hA.fixup i hi') (agEl.sub (by omega))
    · obtain rfl : i = s.seg.fixups.size := by omega
      exact hf

/-- **`nbump = 0`** (`movb $0, 265(sa)`): memory changed on the footprint only in that byte. -/
theorem SegHeld.nbumpZero (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (sa + 265#64) 1)) (h1 : WordAt d' (sa + 265#64) 1 0) :
    SegHeld σ d' sa h { s with seg.nbump := 0 } pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 265 ∨ 266 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hs p (not_both_off hnwS (o := o) (o' := 265) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p _ hp ↦ hs p fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hout 248 8 (by decide) (by decide)),
      WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      WordAt.of_agree sc.abandoned (hout 264 1 (by decide) (by decide)), h1⟩
  have hb : sa + 265#64 = (sa + 248#64) + BitVec.ofNat 64 17 := by
    rw [BitVec.add_assoc]; rfl
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  rw [hb] at h'
  exact inRange_of_off hnw (by decide) h'

end

end ProverX64V3Clmul.Execute.SegWalk
