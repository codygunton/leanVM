module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Model
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopHeld
public import ProverX64V3Clmul.Execute.Links.SegGlue

/-!
# `Segment::spread`: the segment after a cell's links are taken out

`SegHeld.eraseLinks`: where memory agrees with the segment's machine but for the links' control
bytes and the header's `growth_left` and `items` (`168`, `176`), which hold those of the table erased
at a full bucket `I` (`Mem::spread`'s `eraseT`), it holds the machine without cell `key I`'s links,
the links' `Vec`s' blocks those of the full buckets left (`eraseH`); `blocks_erase`: the blocks left,
with bucket `I`'s, are the old ones.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem.Spread (LinkT eraseT eraseDel EraseFacts eraseFacts rep_eraseT
  gen_eraseT linkBlocks_perm count_pos_of_full)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The segment's blocks but the links' table's and the links' `Vec`s'. -/
def linksOff (h : SegHdrs) : List Region :=
  Links.linksBefore h ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask

/-- The links' table's block, allocated: its buckets, then its control bytes. -/
def tableBlk (h : SegHdrs) : Region :=
  (h.x.linkCtrl - BitVec.ofNat 64 (32 * (h.x.links.mask + 1)),
    32 * (h.x.links.mask + 1) + h.x.links.mask + 1 + 16)

/-- **The tables with the links' table erased at `I`**, the links' `Vec`s' blocks those of the full
buckets left. -/
def eraseH (h : SegHdrs) (I : Nat) (lvh : Nat → VecHdr) : SegHdrs :=
  Links.setLinksH h h.x.linkCtrl (eraseT h.x.links I) (linkBlocks (eraseT h.x.links I) lvh)

end

public section

/-- **The segment's blocks**, the erase's `Vec`'s set apart. -/
theorem blocks_erase {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} {h : SegHdrs} {I : Nat} (E : EraseFacts h.x.links I g mp)
    {lvh : Nat → VecHdr} (hlv : h.lv = linkBlocks h.x.links lvh) :
    h.blocks.Perm ((eraseH h I lvh).blocks ++ (lvh I).block 4) := by
  have hp := linkBlocks_perm E lvh
  refine List.perm_iff_count.mpr fun a ↦ ?_
  have := hp.count_eq a
  simp only [List.count_append] at this
  simp only [SegHdrs.blocks, eraseH, Links.setLinksH, hlv, List.count_append, WalkMem.Spread.eraseT_mask]
  have hs : seedBlock { h.x with links := eraseT h.x.links I } = seedBlock h.x := rfl
  rw [hs]
  omega

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h h' : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The machine in fewer blocks**: the new tables' blocks, with `mb`, the old ones; memory kept but
in the segment and its blocks, the segment in full; the g-power table and memory's cells as they
were. -/
theorem SegHeld.shrink (H : SegHeld σ d sa h s pg pgt ga n gh tb) {mb : List Region}
    (hperm : h.blocks.Perm (h'.blocks ++ mb)) (hcaps : h'.x.CapsOk) (hk : Kept d d')
    (hemp : ∀ c ∈ emptyCtrls h', c ∈ emptyCtrls h)
    (hag : ∀ p, (InRange pgt (8 * n) p ∨ InRange ga gpowBytes p ∨
      InRegions (gh.blocks s.mem.g) p ∨ TableMem tb p ∨ ∃ c ∈ emptyCtrls h', InRange c 16 p) →
      d'.get? p = d.get? p)
    (full : SegFullAt d' sa h' s'.seg pgt ga n) (hmem : s'.mem = s.mem)
    (hcells : ∀ k < pageCells * n, segReads s'.seg k = true →
      CellAt d' (cellAddr pg k) (s.mem.cells k)) :
    SegHeld σ d' sa h' s' pg pgt ga n gh tb := by
  have hg : s'.mem.g = s.mem.g := by rw [hmem]
  have bsub : ∀ b ∈ h'.blocks, b ∈ h.blocks := fun b hb ↦
    hperm.mem_iff.2 (List.mem_append_left _ hb)
  have sub : ∀ r ∈ segRegions sa ga pgt n pg h' gh s'.mem.g,
      r ∈ segRegions sa ga pgt n pg h gh s.mem.g := fun r hr ↦ by
    rw [hg] at hr
    rcases mem_segRegions_iff.1 hr with hr | hr
    · exact mem_segRegions_iff.2 (.inl hr)
    · exact mem_segRegions (bsub r hr)
  have hpw : (segRegions sa ga pgt n pg h' gh s'.mem.g).Pairwise Ap := by
    have hd : (segRegions sa ga pgt n pg h gh s.mem.g).Pairwise Ap := H.disj.2
    rw [hg]
    have e : ∀ hh : SegHdrs, segRegions sa ga pgt n pg hh gh s.mem.g =
        ((sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ hh.blocks ++
          gh.blocks s.mem.g := fun _ ↦ rfl
    rw [e] at hd ⊢
    have h1 := (((hperm.append_left _).append_right (gh.blocks s.mem.g)).pairwise_iff
      fun hab ↦ Hints.apart_symm hab).1 hd
    refine h1.sublist (List.Sublist.append_right (List.Sublist.append_left ?_ _) _)
    exact List.sublist_append_left _ _
  exact {
    full := full
    pageCount := by rw [hmem]; exact H.pageCount
    page := fun i hi ↦ wAgreeOff (o := 8 * i) (H.page i hi)
      (AgreeAt.of_inRange fun p hp ↦ hag p (.inl hp)) (by omega)
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    cells := by rw [hmem]; exact hcells
    live := fun b hb ↦ ⟨(H.live b (bsub b hb)).1, fun i hi ↦ hk _ ((H.live b (bsub b hb)).2.1 i hi),
      (H.live b (bsub b hb)).2.2⟩
    gpow := by
      rw [hg]
      exact GPowAt.of_agree H.gpow fun p hp ↦ hag p (hp.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))
    inv := by rw [hg]; exact H.inv
    gLive := by
      rw [hg]
      exact fun b hb ↦ ⟨(H.gLive b hb).1, fun i hi ↦ hk _ ((H.gLive b hb).2.1 i hi),
        (H.gLive b hb).2.2⟩
    table := DlogTableAt.of_agree H.table hk fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp))))
    disj := ⟨fun r hr ↦ H.disj.1 r (sub r hr), hpw⟩
    notOwned := fun p ⟨r, hr, hp⟩ ↦ H.notOwned p ⟨r, sub r hr, hp⟩
    got := fun r hr ↦ H.got r (sub r hr)
    offTable := fun r hr ↦ H.offTable r (sub r hr)
    empty := fun c hc ↦ by
      obtain ⟨hnw, hm, ho, hgt, hap, hot, hby⟩ := H.empty c (hemp c hc)
      exact ⟨hnw, fun i hi ↦ hk _ (hm i hi), ho, hgt, fun r hr ↦ hap r (sub r hr), hot,
        BytesAt.agree hby (by
          simpa using AgreeAt.of_inRange (d := d) (d' := d') (a := c) (n := 16) fun p hp ↦
            hag p (.inr (.inr (.inr (.inr ⟨c, hc, hp⟩)))))⟩
    pos := fun b hb ↦ H.pos b (bsub b hb)
    caps := hcaps
    pagesPos := H.pagesPos
    consts := fun r hr ↦ H.consts r (sub r hr)
    vtable := fun r hr ↦ H.vtable r (sub r hr)
    vtableOff := H.vtableOff }

omit [Kraken.Labels] in
/-- The links' table with a full bucket has buckets. -/
theorem mask_ne_of_full {a ctrl : BitVec 64} {t : LinkT}
    (hg : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d a ctrl t) {I : Nat}
    (hI : I ≤ t.mask) (hf : (t.ctrl I).toNat < 0x80) : t.mask ≠ 0 := by
  intro h0
  obtain ⟨g, -, hm, -, hc, -, -, mp, hr, -⟩ := hg
  have he := (hr.empty (by rw [hm]; exact h0)).2.2 I (by omega)
  rw [hc] at he
  rw [he] at hf
  exact absurd hf (by decide)

omit [Kraken.Labels] in
/-- A table with buckets: its block, one of the segment's. -/
theorem tableBlk_mem (hm0 : h.x.links.mask ≠ 0) : tableBlk h ∈ h.blocks := by
  have hblk : HashTable.block 32 h.x.linkCtrl h.x.links.mask = [tableBlk h] := by
    simp [HashTable.block, hm0, ctrlOff_of_dvd (show (32 : Nat) % 16 = 0 by decide), tableBlk]
  unfold SegHdrs.blocks
  rw [hblk]
  simp

/-- **The machine with a cell's links taken out.** -/
theorem SegHeld.eraseLinks (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {I : Nat}
    (hI : I ≤ h.x.links.mask) (hf : (h.x.links.ctrl I).toNat < 0x80)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 168#64) 16 p →
      ¬ InRange h.x.linkCtrl (h.x.links.mask + 17) p → d'.get? p = d.get? p)
    (hctrlB : ∀ j < h.x.links.mask + 16,
      d'.get? (h.x.linkCtrl + BitVec.ofNat 64 j) = some ((eraseT h.x.links I).ctrl j))
    (hgrowth : ∀ w, w + 1 < 2 ^ 64 → WordAt d (sa + 168#64) 8 w →
      WordAt d' (sa + 168#64) 8 (if eraseDel h.x.links I then w else w + 1))
    (hitems : WordAt d' (sa + 176#64) 8 (h.x.links.items - 1)) :
    ∃ lvh : Nat → VecHdr, h.lv = linkBlocks h.x.links lvh ∧
      (∀ i ≤ h.x.links.mask, (h.x.links.ctrl i).toNat < 0x80 →
        VecHdrAt d (linkBucket h.x.linkCtrl i + 8#64) (lvh i) (h.x.links.val i).length) ∧
      h.blocks.Perm ((eraseH h I lvh).blocks ++ (lvh I).block 4) ∧
      SegHeld σ d' sa (eraseH h I lvh) (s.clearLinks (h.x.links.key I)) pg pgt ga n gh tb := by
  have hF := H.full
  have hA := hF.seg
  obtain ⟨lvh, hlv, hlvh⟩ := hF.linkVecs
  obtain ⟨g, mp, hat, E⟩ := eraseFacts hF.linksGen hI hf
  have hm0 : h.x.links.mask ≠ 0 := mask_ne_of_full hF.linksGen hI hf
  have hperm := blocks_erase E hlv
  refine ⟨lvh, hlv, hlvh, hperm, ?_⟩
  -- The table's block among the others.
  have hblk : HashTable.block 32 h.x.linkCtrl h.x.links.mask = [tableBlk h] := by
    simp [HashTable.block, hm0, ctrlOff_of_dvd (show (32 : Nat) % 16 = 0 by decide), tableBlk]
  have hTb : tableBlk h ∈ h.blocks := tableBlk_mem hm0
  have hpermT : h.blocks.Perm (tableBlk h :: (linksOff h ++ h.lv)) := by
    unfold SegHdrs.blocks linksOff Links.linksBefore
    rw [hblk]
    exact List.perm_iff_count.mpr fun a ↦ by
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
  have hnd : h.blocks.Pairwise Ap := by
    have hd : (((sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n) ++ h.blocks ++
      gh.blocks s.mem.g).Pairwise Ap := H.disj.2
    exact (List.pairwise_append.1 (List.pairwise_append.1 hd).1).2.1
  have hTQ : ∀ q ∈ linksOff h ++ h.lv, Ap (tableBlk h) q := (List.pairwise_cons.1
    ((hpermT.pairwise_iff fun hab ↦ Hints.apart_symm hab).1 hnd)).1
  have qB : ∀ {q}, q ∈ linksOff h ++ h.lv → q ∈ h.blocks := fun hq ↦
    hpermT.mem_iff.2 (List.mem_cons_of_mem _ hq)
  have hSm : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := List.mem_cons_self
  have hTm := mem_segRegions (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh)
    (t := s.mem.g) hTb
  have hnwS : NoWrap sa segBytes := H.disj.1 _ hSm
  have hnwT : NoWrap (tableBlk h).1 (tableBlk h).2 := H.disj.1 _ hTm
  have hSB : ∀ q ∈ h.blocks, Apart sa segBytes q.1 q.2 := fun q hq ↦
    fixed_apart H (.inl List.mem_cons_self) hq
  have h168 : ∀ p, InRange (sa + 168#64) 16 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 168) (k := 16) hnwS (by decide) hp
  have hctrlT : ∀ p, InRange h.x.linkCtrl (h.x.links.mask + 17) p →
      InRange (tableBlk h).1 (tableBlk h).2 p := fun p hp ↦
    inRange_of_off (o := 32 * (h.x.links.mask + 1)) (k := h.x.links.mask + 17) hnwT
      (by simp only [tableBlk]; omega) (by
        show InRange (h.x.linkCtrl - BitVec.ofNat 64 (32 * (h.x.links.mask + 1)) +
          BitVec.ofNat 64 (32 * (h.x.links.mask + 1))) _ p
        rw [← eq_base_add]; exact hp)
  -- A range of the footprint apart from the segment and the table agrees.
  have agR : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k →
      (∀ p, InRange b k p → Foot sa h s pg pgt ga n gh tb p) → Apart sa segBytes b k →
      Apart (tableBlk h).1 (tableBlk h).2 b k → AgreeAt d d' b k := fun hnw hfo h1 h2 ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (hfo p hp)
      (fun h' ↦ not_inRange_of_apart' hnwS hnw h1 (h168 p h') hp)
      fun h' ↦ not_inRange_of_apart' hnwT hnw h2 (hctrlT p h') hp
  have agQ : ∀ q ∈ linksOff h ++ h.lv, AgreeAt d d' q.1 q.2 := fun q hq ↦
    agR (H.disj.1 q (mem_segRegions (qB hq))) (fun p hp ↦ .inl ⟨q, mem_segRegions (qB hq), hp⟩)
      (hSB q (qB hq)) (hTQ q hq)
  have agF : ∀ r, (r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ∨ r ∈ gh.blocks s.mem.g) →
      AgreeAt d d' r.1 r.2 := fun r hr ↦ by
    have hr' : r ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ∨
        r ∈ gh.blocks s.mem.g := hr.imp_left (List.mem_cons_of_mem _)
    have hm : r ∈ segRegions sa ga pgt n pg h gh s.mem.g := mem_segRegions_iff.2 (.inl hr')
    refine agR (H.disj.1 r hm) (fun p hp ↦ .inl ⟨r, hm, hp⟩) ?_
      (Hints.apart_symm (fixed_apart H hr' hTb))
    refine (List.pairwise_cons.1 (show ((sa, segBytes) :: ((ga, gpowBytes) :: (pgt, 8 * n) ::
      pageRegs pg n ++ h.blocks ++ gh.blocks s.mem.g)).Pairwise Ap from H.disj.2)).1 r ?_
    rcases hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_right _ hr
  have agE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
    exact agR hnw (fun p hp ↦ .inr (.inr ⟨c, hc, hp⟩)) (Hints.apart_symm (hap _ hSm))
      (Hints.apart_symm (hap _ hTm))
  have agTab : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ by
    have hT := H.table
    refine hag p (.inr (.inl hp)) (fun h' ↦ ?_) fun h' ↦ ?_
    · rcases hp with hp | ⟨y, hy, b, hb, hp⟩
      · exact not_inRange_of_apart' hnwS hT.2.1 (H.offTable _ hSm).1 (h168 p h') hp
      · rw [hy] at hT
        exact not_inRange_of_apart' hnwS (hT.2.2.2.2.2.2.2.1 b hb).2.2
          ((H.offTable _ hSm).2 y hy b hb) (h168 p h') hp
    · rcases hp with hp | ⟨y, hy, b, hb, hp⟩
      · exact not_inRange_of_apart' hnwT hT.2.1 (H.offTable _ hTm).1 (hctrlT p h') hp
      · rw [hy] at hT
        exact not_inRange_of_apart' hnwT (hT.2.2.2.2.2.2.2.1 b hb).2.2
          ((H.offTable _ hTm).2 y hy b hb) (hctrlT p h') hp
  -- The segment's bytes but the links' header.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 152 ∨ 184 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦
    AgreeAt.of_inRange fun p hp ↦ by
      have hpS := inRange_of_off hnwS hok hp
      exact hag p (.inl ⟨_, hSm, hpS⟩)
        (fun h' ↦ not_both_off hnwS (o := o) (o' := 168) (k' := 16) hok (by decide) (by omega) hp h')
        fun h' ↦ not_inRange_of_apart' hnwS hnwT (hSB _ hTb) hpS (hctrlT p h')
  -- The buckets.
  have agBk : ∀ i ≤ h.x.links.mask, AgreeAt d d' (linkBucket h.x.linkCtrl i) 32 := by
    intro i hi
    have e : linkBucket h.x.linkCtrl i =
        (tableBlk h).1 + BitVec.ofNat 64 (32 * (h.x.links.mask + 1) - 32 * (i + 1)) :=
      sub_eq_base_add h.x.linkCtrl (c := 32 * (h.x.links.mask + 1)) (x := 32 * (i + 1)) (by omega)
    rw [e]
    refine AgreeAt.of_inRange fun p hp ↦ ?_
    have hpT : InRange (tableBlk h).1 (tableBlk h).2 p :=
      inRange_of_off hnwT (by simp only [tableBlk]; omega) hp
    refine hag p (.inl ⟨_, hTm, hpT⟩)
      (fun h' ↦ not_inRange_of_apart' hnwS hnwT (hSB _ hTb) (h168 _ h') hpT) (fun hc ↦ ?_)
    refine not_both_off (o := 32 * (h.x.links.mask + 1) - 32 * (i + 1)) (k := 32)
      (o' := 32 * (h.x.links.mask + 1)) (k' := h.x.links.mask + 17) hnwT
      (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega) (.inl (by omega)) hp ?_
    show InRange (h.x.linkCtrl - BitVec.ofNat 64 (32 * (h.x.links.mask + 1)) +
      BitVec.ofNat 64 (32 * (h.x.links.mask + 1))) _ p
    rw [← eq_base_add]
    exact hc
  have hvb : ∀ i ≤ h.x.links.mask, (h.x.links.ctrl i).toNat < 0x80 → ∀ b ∈ (lvh i).block 4,
      b ∈ linksOff h ++ h.lv := fun i hi hfi b hb ↦ by
    simp only [List.mem_append, hlv, linkBlocks, List.mem_flatMap, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    exact .inr ⟨i, ⟨by omega, hfi⟩, hb⟩
  have e168 : sa + 152#64 + 16#64 = sa + 168#64 := by rw [BitVec.add_assoc]; rfl
  have e176 : sa + 152#64 + 24#64 = sa + 176#64 := by rw [BitVec.add_assoc]; rfl
  have ag152 : AgreeAt d d' (sa + 152#64) 16 := AgreeAt.of_inRange fun p hp ↦ by
    have hpS := inRange_of_off (o := 152) (k := 16) hnwS (by decide) hp
    exact hag p (.inl ⟨_, hSm, hpS⟩)
      (fun h' ↦ not_both_off hnwS (o := 152) (k := 16) (o' := 168) (k' := 16) (by decide)
        (by decide) (.inl le_rfl) hp h')
      fun h' ↦ not_inRange_of_apart' hnwS hnwT (hSB _ hTb) hpS (hctrlT p h')
  -- The links.
  have hlinks : LinksAt d' (sa + 152#64) h.x.linkCtrl (eraseT h.x.links I)
      (s.clearLinks (h.x.links.key I)).seg.links := by
    refine ⟨⟨wAgree0 hA.links.hdr.ptr ag152 (by decide), wAgreeLit 8 hA.links.hdr.mask ag152
      (by decide), by rw [e176]; exact hitems, hctrlB⟩, fun i hi hfi ↦ ?_, ?_,
      fun i hi hfi ↦ hA.links.nonempty i hi (E.full' hi hfi).2⟩
    · obtain ⟨-, hfi0⟩ := E.full' hi hfi
      obtain ⟨hky, v, hvh, hel⟩ := hA.links.full i hi hfi0
      have hvv : v = lvh i := vecHdr_unique hvh (hlvh i hi hfi0)
      refine ⟨wAgree0 hky (agBk i hi) (by decide), v,
        VecHdrAt.agree hvh ((agBk i hi).sub (o := 8) (by decide)), fun j hj ↦ ?_⟩
      have hj' : j < (h.x.links.val i).length := hj
      exact wAgreeOff (o := 4 * j) (hel j hj)
        (vec_agree (fun b hb ↦ agQ b (hvb i hi hfi0 b (hvv ▸ hb))) hvh.2.2.2) (by omega)
    · obtain ⟨mpL, hr, hget⟩ := hA.links.rep
      refine ⟨_, rep_eraseT E hr, fun k ↦ ?_⟩
      have e : (s.clearLinks (h.x.links.key I)).seg.links k =
          if k = h.x.links.key I then [] else s.seg.links k := rfl
      rw [e]
      by_cases hk : k = h.x.links.key I
      · simp only [hk, ↓reduceIte, Option.getD_none]
      · simp only [hk, ↓reduceIte]
        exact hget k
  have hgb : g.growth + 1 < 2 ^ 64 := by
    have h1 := E.rep.growth
    have h2 := E.rep.items
    have h3 := count_pos_of_full E.hI E.full
    have h4 := HashTable.RawTable.capOf_lt g.mask
    have h5 : g.mask < 256 ^ 8 := ProverX64V3Clmul.Pool.Fixups.wordAt_lt hat.mask
    have h6 : g.mask + 1 ≤ 2 ^ 64 := h5
    have h7 : g.growth + 1 ≤ HashTable.capOf g.mask := by omega
    exact lt_of_le_of_lt h7 (lt_of_lt_of_le h4 h6)
  have hgen : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d'
      (sa + 152#64) h.x.linkCtrl (eraseT h.x.links I) :=
    gen_eraseT hat E ag152 (by rw [e168]; exact hgrowth _ hgb (by rw [← e168]; exact hat.growth))
      (by rw [e176]; exact hitems) hctrlB fun i hi hfi ↦ agBk i hi
  have hvecs : LinkVecsIn d' (eraseH h I lvh).x (eraseH h I lvh).lv :=
    ⟨lvh, rfl, fun i hi hfi ↦ by
      obtain ⟨-, hfi0⟩ := E.full' hi hfi
      exact VecHdrAt.agree (hlvh i hi hfi0) ((agBk i hi).sub (o := 8) (by decide))⟩
  have full : SegFullAt d' sa (eraseH h I lvh) (s.clearLinks (h.x.links.key I)).seg pgt ga n :=
    Links.SegFullAt.of_links H agS (fun b hb ↦ agQ b (List.mem_append_left _ hb)) agE hlinks hgen
      hvecs
  refine SegHeld.shrink H hperm H.caps hk (fun c hc ↦ hc) (fun p hp ↦ ?_) full rfl
    fun k hk' hr ↦ ?_
  · rcases hp with hp | hp | ⟨r, hr, hp⟩ | hp | ⟨c, hc, hp⟩
    · exact (agF (pgt, 8 * n) (.inl (by simp))).get hp
    · exact (agF (ga, gpowBytes) (.inl (by simp))).get hp
    · exact (agF r (.inr hr)).get hp
    · exact agTab p hp
    · exact (agE c hc).get hp
  · have hpk : k / pageCells < n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hpk, rfl⟩
    exact CellAt.agree (H.cells k hk' hr) ((agF _ (.inl (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hpr)))).sub (o := cellBytes * (k % pageCells)) (k := 32) (by
        unfold cellBytes pageCells
        have := Nat.mod_lt k (show 0 < 65536 by decide); omega))

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
