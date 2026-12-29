module

public import ProverX64V3Clmul.Execute.Links.SegGlue

/-!
# `Segment::link` (x86-64): a run on the links' blocks is a step of the segment's machine

- `LinkPlan`: the segment's blocks, the links' (`B`) and the others, and how they lie;
- `LinkKeep`: what a run on the links' blocks keeps of the machine;
- `SegOn.link_step`: such a run (`LStep`) that leaves no empty entry is a step of the segment's
  machine (`SegStep`) with the new links.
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

/-- The cache's table's block. -/
def cacheR (h : SegHdrs) : List Region := HashTable.block 16 h.cx.ctrl h.cx.t.mask
/-- The regions besides the segment's bytes and its blocks. -/
def fixR (ga pgt : BitVec 64) (n : Nat) (pg : Nat → BitVec 64) : List Region :=
  (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n
/-- The blocks from the links' table on. -/
def tailR (h : SegHdrs) : List Region :=
  HashTable.block 32 h.x.linkCtrl h.x.links.mask ++ cacheR h ++ h.lv

/-- **How the links' blocks `B` lie** among the machine's regions. -/
structure LinkPlan (sa ga pgt : BitVec 64) (n : Nat) (pg : Nat → BitVec 64) (h : SegHdrs)
    (gh : GPowHdr) (g : GPow) (B : List Region) : Prop where
  mem : ∀ b, b ∈ h.blocks ↔ b ∈ B ∨ b ∈ linksBefore h ++ cacheR h
  tail : ∀ b, b ∈ tailR h ↔ b ∈ B ∨ b ∈ cacheR h
  reg : ∀ b ∈ B, b ∈ segRegions sa ga pgt n pg h gh g
  self : ∀ x ∈ fixR ga pgt n pg ++ linksBefore h ++ tailR h ++ gh.blocks g, Apart sa segBytes x.1 x.2
  fix : ∀ x ∈ fixR ga pgt n pg ++ linksBefore h, ∀ b ∈ B, Apart b.1 b.2 x.1 x.2
  tabs : ∀ x ∈ gh.blocks g, ∀ b ∈ B, Apart b.1 b.2 x.1 x.2
  cache : ∀ x ∈ cacheR h, ∀ b ∈ B, Apart b.1 b.2 x.1 x.2
  cachePw : (cacheR h).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

/-- **What a run on the links' blocks keeps.** -/
structure LinkKeep [Kraken.Labels] (sa ga pgt : BitVec 64) (n : Nat) (pg : Nat → BitVec 64)
    (h : SegHdrs) (gh : GPowHdr) (g : GPow) (tb : Option GPowHdr) (d d' : DataMem) : Prop where
  self : ∀ p, InRange sa segBytes p → ¬ InRange (sa + 152#64) 32 p → d'.get? p = d.get? p
  blk : ∀ b ∈ linksBefore h ++ cacheR h, ∀ p, InRange b.1 b.2 p → d'.get? p = d.get? p
  fix : ∀ x ∈ fixR ga pgt n pg, ∀ p, InRange x.1 x.2 p → d'.get? p = d.get? p
  tabs : ∀ x ∈ gh.blocks g, ∀ p, InRange x.1 x.2 p → d'.get? p = d.get? p
  empty : ∀ c ∈ emptyCtrls h, ∀ p, InRange c 16 p → d'.get? p = d.get? p
  table : ∀ p, TableMem tb p → d'.get? p = d.get? p

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {d d' : DataMem}
  {sa F : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n T : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m m' : MachineData} {B : List Region}

/-- The machine's links' blocks, planned. -/
theorem SegHeld.plan (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hB : B = HashTable.block 32 h.x.linkCtrl h.x.links.mask ++ h.lv) :
    LinkPlan sa ga pgt n pg h gh s.mem.g B := by
  have hmem : ∀ b, b ∈ h.blocks ↔ b ∈ B ∨ b ∈ linksBefore h ++ cacheR h := fun b ↦ by
    rw [hB, blocks_links, cacheR]; simp only [List.mem_append, List.append_nil]; tauto
  have htail : ∀ b, b ∈ tailR h ↔ b ∈ B ∨ b ∈ cacheR h := fun b ↦ by
    rw [hB, tailR]; simp only [List.mem_append]; tauto
  have hR : segRegions sa ga pgt n pg h gh s.mem.g =
      (sa, segBytes) :: (fixR ga pgt n pg ++ linksBefore h) ++ tailR h ++ gh.blocks s.mem.g := by
    unfold segRegions fixR tailR cacheR
    rw [blocks_links h]
    simp only [List.append_assoc, List.cons_append, List.append_nil]
  have hdj := H.disj.2
  rw [hR, List.pairwise_append, List.pairwise_append] at hdj
  have h1 := hdj.1.2.1
  rw [tailR, List.pairwise_append, List.pairwise_append] at h1
  have hself := H.disj.2
  rw [hR, List.cons_append, List.cons_append, List.pairwise_cons] at hself
  refine ⟨hmem, htail, fun b hb ↦ mem_segRegions ((hmem b).2 (.inl hb)), hself.1, fun x hx b hb ↦
    apart_symm (hdj.1.2.2 x (List.mem_cons_of_mem _ hx) b ((htail b).2 (.inl hb))), fun x hx b hb ↦
    hdj.2.2 b (List.mem_append_right _ ((htail b).2 (.inl hb))) x hx, fun x hx b hb ↦ ?_, h1.1.2.1⟩
  rw [hB] at hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h1.1.2.2 b hb x hx
  · exact apart_symm (h1.2.2 x (List.mem_append_right _ hx) b hb)

/-- **A run that touches the links' blocks, their header and the stack only.** -/
theorem SegOn.link_keep (O : SegOn rt T σ sa h s pg pgt ga n gh tb m)
    (A : LinkPlan sa ga pgt n pg h gh s.mem.g B)
    (keep : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → ¬ InRegions B p →
      ¬ scratchRet m T p → ¬ InRange (sa + 152#64) 32 p → d'.get? p = m.dmem.get? p) :
    LinkKeep sa ga pgt n pg h gh s.mem.g tb m.dmem d' := by
  have H := O.held
  have hself : (sa, segBytes) ∈ segRegions sa ga pgt n pg h gh s.mem.g := by simp [segRegions]
  have hsn : NoWrap sa segBytes := H.disj.1 _ hself
  have hstn := stack_noWrap O.rt.1
  have h152 : ∀ {p}, InRange (sa + 152#64) 32 p → InRange sa segBytes p := fun hp ↦
    inRange_of_off (o := 152) hsn (by decide) hp
  have keepR : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, Mapped m.dmem x.1 x.2 →
      Apart sa segBytes x.1 x.2 → (∀ b ∈ B, Apart b.1 b.2 x.1 x.2) →
      ∀ p, InRange x.1 x.2 p → d'.get? p = m.dmem.get? p := fun x hx hmx hax hbx p hp ↦
    keep p (SegWalk.mapped_byte hmx hp) (H.notOwned p ⟨x, hx, hp⟩)
      (fun ⟨b, hb, h'⟩ ↦
        not_inRange_of_apart' (H.disj.1 b (A.reg b hb)) (H.disj.1 x hx) (hbx b hb) h' hp)
      (fun h' ↦ not_inRange_of_apart' (H.disj.1 x hx) hstn (O.stack x hx) hp h')
      fun h' ↦ not_inRange_of_apart' hsn (H.disj.1 x hx) hax (h152 h') hp
  have offT : ∀ {b : BitVec 64} {k : Nat} {p}, NoWrap b k → InRange b k p → Mapped m.dmem b k →
      ¬ σ.own p → Apart b k (rspOf m - BitVec.ofNat 64 T) (T + 8) →
      (∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 b k) →
      d'.get? p = m.dmem.get? p := fun h1 h2 h3 h4 h5 h6 ↦
    keep _ (SegWalk.mapped_byte h3 h2) h4
      (fun ⟨b, hb, h'⟩ ↦
        not_inRange_of_apart' (H.disj.1 b (A.reg b hb)) h1 (h6 b (A.reg b hb)) h' h2)
      (fun h' ↦ not_inRange_of_apart' h1 hstn h5 h2 h')
      fun h' ↦ not_inRange_of_apart' hsn h1 (h6 _ hself) (h152 h') h2
  refine ⟨fun p hp hn ↦ ?_, fun b hb ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun c hc p hp ↦ ?_, ?_⟩
  · refine keep p (SegWalk.mapped_byte (H.mapped _ List.mem_cons_self) hp)
      (H.notOwned p ⟨_, hself, hp⟩) (fun ⟨b, hb, h'⟩ ↦ ?_)
      (fun h' ↦ not_inRange_of_apart' hsn hstn (O.stack _ hself) hp h') hn
    exact not_inRange_of_apart' hsn (H.disj.1 b (A.reg b hb)) (A.self b (List.mem_append_left _
      (List.mem_append_right _ ((A.tail b).2 (.inl hb))))) hp h'
  · have hbh : b ∈ h.blocks := (A.mem b).2 (.inr hb)
    rcases List.mem_append.1 hb with hb | hb
    · exact keepR b (mem_segRegions hbh) (H.live b hbh).2.1 (A.self b (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hb)))) (A.fix b (List.mem_append_right _ hb))
    · exact keepR b (mem_segRegions hbh) (H.live b hbh).2.1 (A.self b (List.mem_append_left _
        (List.mem_append_right _ ((A.tail b).2 (.inr hb))))) (A.cache b hb)
  · have hx' : x ∈ (sa, segBytes) :: fixR ga pgt n pg := List.mem_cons_of_mem _ hx
    refine keepR x ?_ (H.mapped x hx') (A.self x (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hx)))) (A.fix x (List.mem_append_left _ hx))
    rw [segRegions]
    simp only [fixR, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
    tauto
  · exact keepR x (by simp [segRegions, hx]) (H.gLive x hx).2.1 (A.self x (List.mem_append_right _ hx))
      (A.tabs x hx)
  · obtain ⟨hcn, hcm, hco, -, hcr, -, -⟩ := H.empty c hc
    exact keep p (SegWalk.mapped_byte hcm hp) (hco p ⟨_, List.mem_singleton_self _, hp⟩)
      (fun ⟨b, hb, h'⟩ ↦
        not_inRange_of_apart' hcn (H.disj.1 b (A.reg b hb)) (hcr b (A.reg b hb)) hp h')
      (fun h' ↦ not_inRange_of_apart' hcn hstn (O.emptyStack c hc) hp h')
      fun h' ↦ not_inRange_of_apart' hcn hsn (hcr _ hself) hp (h152 h')
  · have hT := H.table
    rintro p (hp | ⟨y, hy, b, hb, hp⟩)
    · exact offT (b := addrOf tableLabel) (k := tableBytes) hT.2.1 hp hT.1
        (hT.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩) O.tableOff.1 fun x hx ↦ (H.offTable x hx).1
    · have hTy := hT.2.2.2.2
      rw [hy] at hTy
      have hbl := (hTy.2.2.2.1 b hb).1
      have hL := O.rt.2.2.1.2.2 b hbl
      exact offT hL.2.1 hp hL.1 (not_own_of_live O.rt.2.2.1 hbl hp) (O.tableOff.2 y hy b hb)
        fun x hx ↦ (H.offTable x hx).2 y hy b hb

/-- The pages' cells are kept. -/
theorem LinkKeep.cells (K : LinkKeep sa ga pgt n pg h gh s.mem.g tb d d')
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) {k : Nat} (hk : k < pageCells * n)
    {x : ProverAsm.Model.Execute.Cell} (hc : CellAt d (cellAddr pg k) x) :
    CellAt d' (cellAddr pg k) x := by
  have hj : k / pageCells < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
  have hpm : (pg (k / pageCells), cellBytes * pageCells) ∈ fixR ga pgt n pg :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩))
  refine CellAt.agree hc (AgreeAt.of_inRange fun p hp ↦ K.fix _ hpm p ?_)
  refine inRange_of_off (H.disj.1 _ (page_mem hj s.mem.g)) (o := cellBytes * (k % pageCells))
    (k := cellBytes) ?_ hp
  have := Nat.mod_lt k (show 0 < pageCells by decide)
  simp only [cellBytes] at *; omega

/-- **The segment in full** after the run. -/
theorem LinkKeep.full (K : LinkKeep sa ga pgt n pg h gh s.mem.g tb d d')
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) {ctrl' : BitVec 64} {g' : LinkG}
    {mp' : UInt32 → Option (List Nat)} {lvh' : Nat → VecHdr}
    (ht1 : LTab d' (sa + 152#64) ctrl' g' mp' lvh')
    (hne : ∀ i ≤ g'.mask, g'.Full i → g'.val i ≠ []) :
    SegFullAt d' sa (setLinksH h ctrl' (segT g') (gBlocks g' lvh')) (setLinksS s (linksOf mp')).seg
      pgt ga n := by
  have hsn : NoWrap sa segBytes := H.disj.1 (sa, segBytes) (by simp [segRegions])
  refine SegFullAt.of_links H (fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦ ?_)
    (fun b hb ↦ AgreeAt.of_inRange (K.blk b hb)) (fun c hc ↦ AgreeAt.of_inRange (K.empty c hc))
    (ht1.links hne) ht1.gen ⟨lvh', rfl, fun i hi hf ↦ ht1.hdr i hi hf⟩
  exact K.self p (inRange_of_off hsn hok hp)
    (not_both_off (o' := 152) (k' := 32) hsn hok (by decide) (by omega) hp)

/-- The blocks from the links' table on, after the run. -/
theorem LinkPlan.disj (A : LinkPlan sa ga pgt n pg h gh s.mem.g B)
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) {A' C' : List Region}
    (hd1 : (A' ++ C').Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hnw : ∀ b ∈ A' ++ C', NoWrap b.1 b.2)
    (hcl : ∀ b ∈ cacheR h, ∀ b' ∈ A' ++ C', Apart b.1 b.2 b'.1 b'.2) :
    Disjoint (A' ++ cacheR h ++ C') := by
  rw [List.pairwise_append] at hd1
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact hnw b (List.mem_append_left _ hb)
      · exact (H.live b ((A.mem b).2 (.inr (List.mem_append_right _ hb)))).2.2
    · exact hnw b (List.mem_append_right _ hb)
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hd1.1, A.cachePw, fun a ha b hb ↦ apart_symm (hcl b hb a (List.mem_append_left _ ha))⟩,
      hd1.2.1, fun a ha b hb ↦ ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hd1.2.2 a ha b hb
    · exact hcl a ha b (List.mem_append_right _ hb)

variable {L : Lay} {g g' : LinkG} {mp mp' : UInt32 → Option (List Nat)} {lvh lvh' : Nat → VecHdr}
  {ctrl' : BitVec 64}

omit [Kraken.Labels] in
/-- What the run writes: the callees' stack and the links' header. -/
theorem lctx_wr (hF : rspOf m = F + 64#64) (ho : L.o = 152) {p : BitVec 64}
    (hp : (⟨rt, S, F, sa, L⟩ : LCtx).Wr p) :
    scratchRet m (S + 64) p ∨ InRange (sa + 152#64) 32 p := by
  rcases hp with hp | hp
  · refine .inl ?_
    have e : rspOf m - BitVec.ofNat 64 (S + 64) = F - BitVec.ofNat 64 S := by
      rw [hF, BitVec.ofNat_add]
      show F + 64#64 - (BitVec.ofNat 64 S + BitVec.ofNat 64 64) = _
      ring
    show InRange (rspOf m - BitVec.ofNat 64 (S + 64)) (S + 64 + 8) p
    rw [e]
    exact inRange_mono hp (by show S + 8 ≤ S + 64 + 8; omega)
  · refine .inr ?_
    have hp' : InRange (sa + BitVec.ofNat 64 L.o) 32 p := hp
    rwa [ho] at hp'

/-- **The segment's machine is held** after the run. -/
theorem SegOn.link_held (O : SegOn rt (S + 64) σ sa h s pg pgt ga n gh tb m)
    (A : LinkPlan sa ga pgt n pg h gh s.mem.g B)
    (K : LinkKeep sa ga pgt n pg h gh s.mem.g tb m.dmem m'.dmem) (ho : L.o = 152)
    (hs : LStep ⟨rt, S, F, sa, L⟩ σ B σ' (lb ctrl' g' lvh') m m')
    (H1 : LH ⟨rt, S, F, sa, L⟩ σ' m'.dmem ctrl' g' mp' lvh')
    (hne : ∀ i ≤ g'.mask, g'.Full i → g'.val i ≠ []) (hm' : g'.mask ≠ 0) :
    SegHeld σ' m'.dmem sa (setLinksH h ctrl' (segT g') (gBlocks g' lvh'))
        (setLinksS s (linksOf mp')) pg pgt ga n gh tb ∧
      ∀ c ∈ emptyCtrls (setLinksH h ctrl' (segT g') (gBlocks g' lvh')), c ∈ emptyCtrls h := by
  have H := O.held
  have ht1 : LTab m'.dmem (sa + 152#64) ctrl' g' mp' lvh' := by
    have h1 : LTab m'.dmem (sa + BitVec.ofNat 64 L.o) ctrl' g' mp' lvh' := H1.tab
    rwa [ho] at h1
  set nw : List Region := HashTable.block 32 ctrl' g'.mask ++ cacheR h ++ gBlocks g' lvh' with hnw
  have hnwM : ∀ b, b ∈ nw ↔ b ∈ lb ctrl' g' lvh' ∨ b ∈ cacheR h := fun b ↦ by
    rw [hnw, lb]; simp only [List.mem_append]; tauto
  have hKh : ∀ b ∈ cacheR h, b ∈ h.blocks := fun b hb ↦
    (A.mem b).2 (.inr (List.mem_append_right _ hb))
  have hrl : ∀ {p}, InRegions B p → InRegions (tailR h) p := fun ⟨b, hb, hp⟩ ↦
    ⟨b, (A.tail b).2 (.inl hb), hp⟩
  have hcl : ∀ b ∈ cacheR h, ∀ b' ∈ lb ctrl' g' lvh', Apart b.1 b.2 b'.1 b'.2 := fun b hb b' hb' ↦ by
    have hbk := H.live b (hKh b hb)
    refine apart_of_bytes hbk.2.2 (H1.blk hb').2.1 (H.pos b (hKh b hb)) (H1.blk hb').2.2.1
      fun p h1 h2 ↦ ?_
    rcases hs.src p ⟨b', hb', h2⟩ with h3 | h3 | ⟨r, hr, h3⟩
    · exact not_own_of_live O.rt.2.2.1 hbk.1 h1 h3
    · exact not_isNone_of_isSome (SegWalk.mapped_byte hbk.2.1 h1) h3
    · exact not_inRange_of_apart' (H.disj.1 r (A.reg r hr)) hbk.2.2 (A.cache b hb r hr) h3 h1
  have hlive : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ tailR h) ∨ b ∈ nw := fun b ↦ by
    rw [hs.live b, hnwM b, A.tail b]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · by_cases hk : b ∈ cacheR h
        · exact .inr (.inr hk)
        · exact .inl ⟨h1, fun h3 ↦ h3.elim h2 hk⟩
      · exact .inr (.inl h1)
    · rintro (⟨h1, h2⟩ | h1 | h1)
      · exact .inl ⟨h1, fun h3 ↦ h2 (.inl h3)⟩
      · exact .inr h1
      · exact .inl ⟨(H.live b (hKh b h1)).1, fun h3 ↦
          not_apart_self (H.pos b (hKh b h1)) (A.cache b h1 b h3)⟩
  have hempt : ∀ c ∈ emptyCtrls (setLinksH h ctrl' (segT g') (gBlocks g' lvh')),
      c ∈ emptyCtrls h := by
    intro c hc
    have : (segT g').mask ≠ 0 := hm'
    simp only [emptyCtrls, setLinksH, this, ↓reduceIte, List.append_nil, List.mem_append] at hc ⊢
    tauto
  refine ⟨?_, hempt⟩
  refine SegHeld.swap O (h' := setLinksH h ctrl' (segT g') (gBlocks g' lvh')) H.caps
    (blocks_links h) (blocks_links _) (A.disj H H1.disj (fun b hb ↦ (H1.blk hb).2.1) hcl)
    (fun b hb ↦ ?_) (.inr fun b hb p hp ↦ ?_) hlive
    (fun p hp ↦ (hs.frame.2.2.2.2.1 p hp).imp_right (Or.imp_right hrl)) hs.frame.2.2.1
    hs.frame.2.2.2.2.2.1 (fun p hp ↦ hs.frame.1 p fun h ↦ hp (h.imp_right hrl)) hempt rfl (K.full H ht1 hne)
    (fun k hk hr ↦ K.cells H hk (H.cells k hk hr)) fun p hp ↦ ?_
  · rcases (hnwM b).1 hb with hb | hb
    · exact (H1.blk hb).2.2.1
    · exact H.pos b (hKh b hb)
  · rcases (hnwM b).1 hb with hb | hb
    · exact (hs.src p ⟨b, hb, hp⟩).imp_right (Or.imp_right hrl)
    · exact .inr (.inr ⟨b, (A.tail b).2 (.inr hb), hp⟩)
  · rcases hp with hp | hp | ⟨x, hx, hp⟩ | hp | ⟨c, hc, hp⟩
    · exact K.fix (pgt, 8 * n) (by simp [fixR]) p hp
    · exact K.fix (ga, gpowBytes) (by simp [fixR]) p hp
    · exact K.tabs x hx p hp
    · exact K.table p hp
    · exact K.empty c (hempt c hc) p hp

/-- **A run on the links' blocks is a step of the segment's machine**, no entry left empty and the
table no longer hashbrown's empty one. -/
theorem SegOn.link_step (O : SegOn rt (S + 64) σ sa h s pg pgt ga n gh tb m)
    (hF : rspOf m = F + 64#64) (ho : L.o = 152)
    (H0 : LH ⟨rt, S, F, sa, L⟩ σ m.dmem h.x.linkCtrl g mp lvh) (hg : segT g = h.x.links)
    (hlv : h.lv = gBlocks g lvh)
    (hs : LStep ⟨rt, S, F, sa, L⟩ σ (lb h.x.linkCtrl g lvh) σ' (lb ctrl' g' lvh') m m')
    (H1 : LH ⟨rt, S, F, sa, L⟩ σ' m'.dmem ctrl' g' mp' lvh')
    (hne : ∀ i ≤ g'.mask, g'.Full i → g'.val i ≠ []) (hm' : g'.mask ≠ 0) :
    SegStep rt (S + 64) σ sa h s pg pgt ga n gh tb (InRange (F - BitVec.ofNat 64 S) (S + 8)) σ'
      (setLinksH h ctrl' (segT g') (gBlocks g' lvh')) (setLinksS s (linksOf mp')) tb m m' := by
  have H := O.held
  have hmask : g.mask = h.x.links.mask := by rw [← hg]; rfl
  have A : LinkPlan sa ga pgt n pg h gh s.mem.g (lb h.x.linkCtrl g lvh) := SegHeld.plan H (by
    rw [lb, hmask, ← hlv])
  have K := SegOn.link_keep O A (d' := m'.dmem) fun p h1 h2 h3 h4 h5 ↦
    hs.get ⟨h1, h2, h3⟩ fun h' ↦ (lctx_wr hF ho h').elim h4 h5
  obtain ⟨held, hempt⟩ := SegOn.link_held O A K ho hs H1 hne hm'
  have hsn : NoWrap sa segBytes := H.disj.1 (sa, segBytes) (by simp [segRegions])
  have hmemB' : ∀ b, b ∈ (setLinksH h ctrl' (segT g') (gBlocks g' lvh')).blocks ↔
      b ∈ lb ctrl' g' lvh' ∨ b ∈ linksBefore h ++ cacheR h := fun b ↦ by
    rw [blocks_links, lb]
    show b ∈ linksBefore h ++ (HashTable.block 32 ctrl' g'.mask ++ cacheR h ++ gBlocks g' lvh') ++
      [] ↔ _
    simp only [List.mem_append, List.append_nil]; tauto
  have hlbB : ∀ {p}, InRegions (lb h.x.linkCtrl g lvh) p → InRegions h.blocks p := fun ⟨b, hb, hp⟩ ↦
    ⟨b, (A.mem b).2 (.inl hb), hp⟩
  refine ⟨hs.frame.mono (fun p hp ↦ ?_) fun p hp ↦ hlbB hp, held, rfl, fun _ ↦ rfl, fun b ↦ ?_,
    fun b hb ↦ ?_, fun b hb ↦ ?_, hempt, hs.hole⟩
  · rcases hp with hp | hp
    · exact .inr (.inr hp)
    · refine .inl (.inl (inRange_of_off (o := 152) (k := 32) hsn (by decide) ?_))
      have hp' : InRange (sa + BitVec.ofNat 64 L.o) 32 p := hp
      rwa [ho] at hp'
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self, List.append_nil, hs.live b, A.mem b, hmemB' b]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · by_cases hk : b ∈ linksBefore h ++ cacheR h
        · exact .inr (.inr hk)
        · exact .inl ⟨h1, fun h3 ↦ h3.elim h2 hk⟩
      · exact .inr (.inl h1)
    · rintro (⟨h1, h2⟩ | h1 | h1)
      · exact .inl ⟨h1, fun h3 ↦ h2 (.inl h3)⟩
      · exact .inr h1
      · have hbh := (A.mem b).2 (.inr h1)
        refine .inl ⟨(H.live b hbh).1, fun h3 ↦ not_apart_self (H.pos b hbh) ?_⟩
        rcases List.mem_append.1 h1 with h1 | h1
        · exact A.fix b (List.mem_append_right _ h1) b h3
        · exact A.cache b h1 b h3
  · rcases (hmemB' b).1 hb with h1 | h1
    · refine .inr ⟨(H1.blk h1).1, (H1.blk h1).2.1, fun i hi ↦ ?_⟩
      have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_of_lt b.1 hi
      refine ⟨(hs.src _ ⟨b, h1, hin⟩).imp_right (Or.imp_right hlbB),
        not_own_of_live hs.frame.2.2.1 (H1.live b h1) hin, fun hst ↦ ?_⟩
      have hstk : (⟨rt, S, F, sa, L⟩ : LCtx).stk =
          (rspOf m - BitVec.ofNat 64 (S + 64), S + 64 + 8) := by
        rw [hF, BitVec.ofNat_add]
        refine Prod.ext ?_ (by simp only [LCtx.stk, frameBytes])
        show F - BitVec.ofNat 64 S = F + 64#64 - (BitVec.ofNat 64 S + BitVec.ofNat 64 64)
        ring
      have hc := hs.clear (p := b.1 + BitVec.ofNat 64 i) (H0.off _ (.inl (by rw [hstk]; exact hst)))
      exact hc.2.2 ⟨b, h1, hin⟩
    · exact .inl ((A.mem b).2 (.inr h1))
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self] at hb
    exact absurd hb List.not_mem_nil

end

end ProverX64V3Clmul.Execute.Links
