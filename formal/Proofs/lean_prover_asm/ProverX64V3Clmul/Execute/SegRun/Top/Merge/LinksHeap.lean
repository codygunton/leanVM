module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaTab
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt

/-!
# The merge's links in `segments::run` (x86-64): output `j` with its links taken

`std::mem::take(&mut seg.links)` leaves hashbrown's empty table in output `j` (`2767`).

- `noLinks`: the empty table, as the segments' model holds it;
- `heapAt_taken`: the output's heap then holds the segment without links (`taken`), its blocks the old ones
  but the links' table's and `Vec`s', which the merge now holds.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (ctrlEmpty)

open ProverAsm.Model.Execute (Run)

open ProverAsm.Model.Segments (Segment)

open LeanVM.Semantics (KeccakState)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegWalk

open ProverX64V3Clmul.Execute.SegWalk.Loop

open ProverX64V3Clmul.Execute.SegWalk.Kit (HeapAt)

@[expose] public section

/-- hashbrown's empty table, as the segments' links. -/
def noLinks : ProverAsm.Model.Segments.RawTable (List Nat) :=
  ⟨0, 0, fun _ ↦ ctrlEmpty, fun _ ↦ 0, fun _ ↦ []⟩

end

public section

theorem noLinks_nf (i : Nat) : ¬ (noLinks.ctrl i).toNat < 0x80 := by
  show ¬ ctrlEmpty.toNat < 0x80
  decide

theorem noLinks_rep : noLinks.Rep fun _ ↦ none where
  full i _ hf := absurd hf (noLinks_nf i)
  reach _ _ h := by cases h
  items _ _ := rfl

variable {d d' : DataMem}

/-- **The heap with the links taken**: memory as before but the links' header, now hashbrown's empty table's
(`e` its static group, 16-aligned, `EMPTY`, among the read-only data). The table taken, `t` at `ctrl` with the
`Vec`s `lvh`, is in memory as it was. -/
theorem heapAt_taken {ro : List Region} {ra sa la e : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl)
    (hnw : NoWrap sa segBytes)
    (hag : ∀ q, InRange ra runBytes q ∨ InRange sa segBytes q ∧ ¬ InRange (sa + 152#64) 32 q ∨
      InRange la 24 q ∨ InRegions ro q ∨ InRegions bl q → d'.get? q = d.get? q)
    (w0 : WordAt d' (sa + 152#64) 8 e.toNat) (w8 : WordAt d' (sa + 152#64 + 8#64) 8 0)
    (w16 : WordAt d' (sa + 152#64 + 16#64) 8 0) (w24 : WordAt d' (sa + 152#64 + 24#64) 8 0)
    (hal : e.toNat % 16 = 0) (hby : BytesAt d' e (List.replicate 16 ctrlEmpty))
    (hro : ∀ q, InRange e 16 q → InRegions ro q) :
    ∃ (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr)
      (bl' : List Region), bl'.Sublist bl ∧
      bl.Perm (bl' ++ (HashTable.block 32 ctrl t.mask ++ linkBlocks t lvh)) ∧
      HeapAt ro d' ra sa la r (taken g) ks bl' ∧ LinksAt d (sa + 152#64) ctrl t g.links ∧
      GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d (sa + 152#64) ctrl t ∧
      (∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
        VecHdrAt d (linkBucket ctrl i + 8#64) (lvh i) (t.val i).length) ∧
      (t.mask = 0 → ∀ q, InRange ctrl 16 q → InRegions ro q) ∧
      ∃ rs : Nat → RowTable, (∀ i < 6, RowTableAt d (ra + BitVec.ofNat 64 (48 + 32 * i)) (rs i)) ∧
        (rowBlocks rs).Sublist bl' := by
  obtain ⟨hs0, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, rfl, hE⟩ := H
  have hx := hP.hx
  subst hx
  obtain ⟨lvh, hlv, hvh⟩ := hP.linkVecs
  let x' : SegTables := { h.x with links := noLinks, linkCtrl := e }
  let h' : SegHdrs := { h with x := x', lv := [] }
  let P := hs0.block 40 ++ hc.block 4 ++ h.x.events.block 32 ++ h.x.fixups.block 12 ++
    h.x.pending.block 8 ++ seedBlock h.x ++ HashTable.block 48 h.x.overCtrl h.x.over.mask
  let L := HashTable.block 32 h.x.linkCtrl h.x.links.mask
  let C := HashTable.block 16 h.cx.ctrl h.cx.t.mask
  let R := rowBlocks rs ++ lb
  have hbl : heapBlocks hs0 hc h rs lb = P ++ (L ++ (C ++ (h.lv ++ R))) := by
    simp only [heapBlocks, SegHdrs.blocks, P, L, C, R, List.append_assoc]
  have hbl' : heapBlocks hs0 hc h' rs lb = P ++ (C ++ R) := by
    have e0 : HashTable.block 32 e noLinks.mask = [] := by simp [HashTable.block, noLinks]
    have e1 : seedBlock x' = seedBlock h.x := rfl
    show hs0.block 40 ++ hc.block 4 ++ (h.x.events.block 32 ++ h.x.fixups.block 12 ++
      h.x.pending.block 8 ++ seedBlock x' ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++
      HashTable.block 32 e noLinks.mask ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ []) ++
      rowBlocks rs ++ lb = _
    rw [e0, e1]
    simp only [P, C, R, List.append_assoc, List.append_nil]
  -- What is as before.
  have hB : ∀ y ∈ P ++ (C ++ R), AgreeAt d d' y.1 y.2 := fun y hy ↦ AgreeAt.of_inRange fun q hq ↦
    hag q (.inr (.inr (.inr (.inr ⟨y, by
      rw [hbl]
      simp only [List.mem_append] at hy ⊢
      tauto, hq⟩))))
  have hr : AgreeAt d d' ra runBytes := AgreeAt.of_inRange fun q hq ↦ hag q (.inl hq)
  have hl : AgreeAt d d' la 24 := AgreeAt.of_inRange fun q hq ↦ hag q (.inr (.inr (.inl hq)))
  have he : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc' ↦
    AgreeAt.of_inRange fun q hq ↦ hag q (.inr (.inr (.inr (.inl (hE c hc' q hq)))))
  have sg : ∀ o k, o + k ≤ 152 ∨ 184 ≤ o → o + k ≤ segBytes →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k h1 h2 ↦ AgreeAt.of_inRange fun q hq ↦
    hag q (.inr (.inl ⟨inRange_of_off hnw h2 hq,
      not_both_off (o' := 152) (k' := 32) hnw h2 (by decide) (by omega) hq⟩))
  have sg0 : AgreeAt d d' sa 24 := by
    have := sg 0 24 (by omega) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have mP : ∀ {y}, y ∈ P → y ∈ P ++ (C ++ R) := fun hy ↦ List.mem_append_left _ hy
  have mC : ∀ {y}, y ∈ C → y ∈ P ++ (C ++ R) := fun hy ↦
    List.mem_append_right _ (List.mem_append_left _ hy)
  have mR : ∀ {y}, y ∈ R → y ∈ P ++ (C ++ R) := fun hy ↦
    List.mem_append_right _ (List.mem_append_right _ hy)
  have tSeeds := table_agree (size := 40) (ctrl := h.x.seedCtrl) (mask := h.x.seeds.mask)
    (ctrlB := h.x.seeds.ctrl) (d := d) (d' := d')
    (fun hm ↦ hB (_, _) (mP (by simp [P, seedBlock, hm, Args.cellTableBlock])))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), Kit.GenTableAt.ctrl_empty hP.seedsGen hm⟩)
  have tOver := table_agree (size := 48) (ctrl := h.x.overCtrl) (mask := h.x.over.mask)
    (ctrlB := h.x.over.ctrl) (d := d) (d' := d')
    (fun hm ↦ hB (_, _) (mP (by
      simp [P, SegWalk.block_of_dvd (size := 48) (by decide) hm])))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), Kit.GenTableAt.ctrl_empty hP.overGen hm⟩)
  obtain ⟨-, mpc, hrepc, -⟩ := id hP.cache
  have tCache := table_agree (size := 16) (ctrl := h.cx.ctrl) (mask := h.cx.t.mask)
    (ctrlB := h.cx.t.ctrl) (d := d) (d' := d')
    (fun hm ↦ hB (_, _) (mC (by simp [C, SegWalk.block_of_dvd (size := 16) (by decide) hm])))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), fun j hj ↦ (hrepc.empty hm).2.2 j (by omega)⟩)
  have hev : ∀ b ∈ h.x.events.block 32, AgreeAt d d' b.1 b.2 := fun b hb ↦ hB b (mP (by simp [P, hb]))
  have hfx : ∀ b ∈ h.x.fixups.block 12, AgreeAt d d' b.1 b.2 := fun b hb ↦ hB b (mP (by simp [P, hb]))
  have sw : ∀ {o n v : Nat}, WordAt d (sa + BitVec.ofNat 64 o) n v → 184 ≤ o → o + n ≤ segBytes →
      WordAt d' (sa + BitVec.ofNat 64 o) n v := fun hw h1 h2 ↦ WordAt.of_agree hw (sg _ _ (.inr h1) h2)
  have hlinks : LinksAt d' (sa + 152#64) e noLinks fun _ ↦ [] :=
    ⟨⟨w0, w8, w24, fun j hj ↦ by
        rw [hby j (by simpa [noLinks] using hj), List.getElem_replicate]
        rfl⟩,
      fun i _ hf ↦ absurd hf (noLinks_nf i), ⟨_, noLinks_rep, fun _ ↦ rfl⟩,
      fun i _ hf ↦ absurd hf (noLinks_nf i)⟩
  have hseg' : SegAt d' sa x' (taken g) := {
    events := Kit.vecHdr_mv hseg.events (Kit.AgreeAt.moved sg0)
    event := fun i hi ↦ EventAt.agree (hseg.event i hi) (vec_elem_agree hev hseg.events.2.2.2 hi)
    fixups := Kit.vecHdr_mv hseg.fixups (Kit.AgreeAt.moved (sg 24 24 (by omega) (by decide)))
    fixup := fun i hi ↦ FixupAt.agree (hseg.fixup i hi) (vec_elem_agree hfx hseg.fixups.2.2.2 hi)
    pending := Kit.vecHdr_mv hseg.pending (Kit.AgreeAt.moved (sg 48 24 (by omega) (by decide)))
    seeds := Kit.cellTable_mv hseg.seeds (Kit.AgreeAt.moved (sg 88 32 (by omega) (by decide)))
      tSeeds.1 tSeeds.2
    overlay := Kit.overTable_mv hseg.overlay (Kit.AgreeAt.moved (sg 120 32 (by omega) (by decide)))
      tOver.1 tOver.2
    links := hlinks
    own := ⟨sw (o := 224) hseg.own.1 (by decide) (by decide),
      sw (o := 228) hseg.own.2.1 (by decide) (by decide),
      sw (o := 232) hseg.own.2.2.1 (by decide) (by decide),
      sw (o := 236) hseg.own.2.2.2 (by decide) (by decide)⟩
    next := ⟨sw (o := 240) hseg.next.1 (by decide) (by decide),
      sw (o := 244) hseg.next.2 (by decide) (by decide)⟩
    used := sw (o := 248) hseg.used (by decide) (by decide)
    parLo := sw (o := 256) hseg.parLo (by decide) (by decide)
    counts := sw (o := 260) hseg.counts (by decide) (by decide)
    abandoned := sw (o := 264) hseg.abandoned (by decide) (by decide) }
  refine ⟨h.x.linkCtrl, h.x.links, lvh, heapBlocks hs0 hc h' rs lb, ?_, ?_,
    ⟨hs0, es, hc, pcs, x', h', rs, lb,
      Kit.runAt_mv hrun (Kit.AgreeAt.moved hr) (fun b hb' ↦ hB b (mP (by simp [P, hb'])))
        (fun b hb' ↦ hB b (mP (by simp [P, hb']))), hseg', ?_, rfl, ?_⟩, hseg.links, hP.linksGen, hvh,
    fun h0 ↦ hE _ (by simp [emptyCtrls, h0]), rs, hP.rows, by
      rw [hbl']
      exact ((List.sublist_append_left _ lb).trans (List.sublist_append_right C _)).trans
        (List.sublist_append_right P _)⟩
  · rw [hbl, hbl']
    exact (List.Sublist.refl P).append (((List.Sublist.refl C).append
      (List.sublist_append_right _ _)).trans (List.sublist_append_right L _))
  · rw [hbl, hbl', ← hlv]
    refine List.perm_iff_count.2 fun a ↦ ?_
    simp only [L, List.count_append]
    omega
  · exact {
      hx := rfl
      seedsGen := Kit.genTable_mv hP.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
        (Kit.AgreeAt.moved (sg 88 32 (by omega) (by decide))) tSeeds.1 tSeeds.2
      overGen := Kit.genTable_mv hP.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
        (Kit.AgreeAt.moved (sg 120 32 (by omega) (by decide))) tOver.1 tOver.2
      linksGen := Kit.genTable_empty w0 w8 w16 w24 hal hby rfl rfl (fun _ ↦ rfl) (fun _ ↦ 0)
        (fun _ ↦ rfl) (Vector.replicate 28 0)
      cache := Kit.cache_mv hP.cache (Kit.AgreeAt.moved (sg 192 32 (by omega) (by decide))) tCache.1
        tCache.2
      pending := PendingAt.agree hP.pending
        (vec_agree (v := h.x.pending) (fun b hb' ↦ hB b (mP (by simp [P, hb']))) hseg.pending.2.2.2)
      nbump := sw (o := 265) hP.nbump (by decide) (by decide)
      linkVecs := ⟨fun _ ↦ ⟨0, 0⟩, by simp [linkBlocks, x', h', noLinks, ctrlEmpty],
        fun i _ hf ↦ absurd hf (noLinks_nf i)⟩
      rows := fun t ht' ↦ Kit.rowTable_mv (hP.rows t ht')
        ((Kit.AgreeAt.moved hr).sub (o := 48 + 32 * t) (by unfold runBytes; omega))
        fun b hb' ↦ hB b (mR (List.mem_append_left _
          (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht', List.mem_append_left _ hb'⟩)))
      counts := hP.counts
      prof := Kit.wordMv 240 hP.prof (Kit.AgreeAt.moved hr) (by decide)
      lanes := Kit.lanesAt_mv hP.lanes (Kit.AgreeAt.moved hl) fun b hb' ↦
        hB b (mR (List.mem_append_right _ hb')) }
  · -- the empty tables' groups are read-only
    intro c hc' q hq
    simp only [emptyCtrls, List.mem_append] at hc'
    rcases hc' with ((hc' | hc') | hc') | hc'
    · exact hE c (by simp only [emptyCtrls, List.mem_append]; exact .inl (.inl (.inl hc'))) q hq
    · exact hE c (by simp only [emptyCtrls, List.mem_append]; exact .inl (.inl (.inr hc'))) q hq
    · have h0 : c = e := by simpa [h', x', noLinks] using hc'
      exact hro q (h0 ▸ hq)
    · exact hE c (by simp only [emptyCtrls, List.mem_append]; exact .inr hc') q hq

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
