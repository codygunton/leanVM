module

public import ProverX64V3Clmul.Execute.SegDrop.Out
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.DropGlue.RowSet.Spec

/-!
# `drop_glue::<Out>` meets `OutDropSpec` (x86-64)

For the worker's kit, whose `Heap` is `HeapAt walkConsts`:

- `sf_of_heap`: the segment of `HeapParts` as its drop reads it (`SF`);
- `outB`, `of_heap`, `outD_perm`: the out of `HeapAt` as its drop reads it (`OF`), the blocks it frees those
  of `heapBlocks` in another order;
- `outDrop_spec`: the contract, from `drop_glue::<RowSet>`'s and `free`'s; `outDrop_placed`: with the
  three glues placed, from `free`'s with `Sf + 80 ≤ S` bytes of stack.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Blk)
open ProverAsm.Model.Segments (Segment)
open ProverX64V3Clmul.Execute.SegRun (SegAt RunAt SegTables seedBlock OutDropSpec outBytes)
open ProverX64V3Clmul.Execute.SegWalk (SegHdrs RowTable rowBlocks)
open ProverX64V3Clmul.Execute.SegWalk.Loop (HeapParts heapBlocks)
open ProverX64V3Clmul.Execute.SegWalk.Kit (HeapAt loopKit rowHdrs rowSetAt_rowHdrs workerKit)
open ProverX64V3Clmul.Execute.ExecOnce (rowSetDrop rowSetDrop_perm)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview shape_of eraseAll_perm inBlocks_perm)
open ProverX64V3Clmul.Execute.Ends (mem_eraseAll_iff nodup_of_apart)
open ProverAsm.Runtime.HashTable (RawTable)

@[expose] public section

/-- An out's headers, from its heap's. -/
def outB (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (hl : VecHdr) : OutB :=
  ⟨hs, hc, rowHdrs rs, h, hl⟩

end

public section

/-- **The links' table as the drop reads it**, from the segment's. -/
theorem lf_of_heap {d : DataMem} {ra sa la : BitVec 64} {g : Segment} {ks : Array KeccakState} {x : SegTables}
    {h : SegHdrs} {rs : Nat → RowTable} {lb : List Region} (hP : HeapParts loopKit d ra sa la g ks x h rs lb) :
    ∃ lvh, LF h sa d lvh := by
  obtain ⟨g', hRT, hgm, hgi, hgc, -, -, mp, hrep, -⟩ := hP.linksGen
  obtain ⟨lvh, hlv, hvec⟩ := hP.linkVecs
  have hx := hP.hx
  subst hx
  have hs : (lview h.x.links).Shape := shape_of (t := g') hgm.symm (fun j ↦ (hgc j).symm) hrep.shape
  have hcnt : g'.count none = (lview h.x.links).fullList.length := by
    simp only [RawTable.count, RawTable.fullList, RawTable.Full, lview, hgm, hgc]
    congr 1
  refine ⟨lvh, ⟨hRT.ptr, ?_, ?_, hRT.align, fun _ j hj ↦ ?_, hs, ?_, fun h0 j hj ↦ ?_, hlv, hvec⟩⟩
  · have := hRT.mask
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgm] at this
    exact this
  · have := hRT.items
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgi] at this
    exact this
  · rw [hRT.ctrlBytes j (by simp only [HashTable.ctrlLen, hgm]; exact hj), hgc]
  · rw [← hgi, hrep.items, hcnt]
  · rw [← hgc]
    exact (hrep.empty (by rw [hgm]; exact h0)).2.2 j hj

/-- **The segment as its drop reads it**, from its heap's parts. -/
theorem sf_of_heap {d : DataMem} {ra sa la : BitVec 64} {g : Segment} {ks : Array KeccakState} {x : SegTables}
    {h : SegHdrs} {rs : Nat → RowTable} {lb : List Region} (hS : SegAt d sa x g)
    (hP : HeapParts loopKit d ra sa la g ks x h rs lb) : SF h sa d := by
  have hl := lf_of_heap hP
  obtain ⟨gs, hsT, hsm, -, -, -, -, mps, hsr, -⟩ := hP.seedsGen
  have hsO := hP.overGen
  obtain ⟨go, hoT, hom, -⟩ := hsO
  obtain ⟨hcT, -⟩ := hP.cache
  have hx := hP.hx
  subst hx
  -- a word at `sa + (o + 8)`, from one at `sa + o + 8`
  have mv : ∀ {o v : Nat}, WordAt d (sa + BitVec.ofNat 64 o + 8#64) 8 v →
      WordAt d (sa + BitVec.ofNat 64 (o + 8)) 8 v := fun {o v} hw ↦ by
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
  refine
    { seedC := hsT.ptr
      seedM := by have := mv (o := 88) hsT.mask; rw [hsm] at this; exact this
      seedOdd := fun h0 ↦ ?_
      overC := hoT.ptr
      overM := by have := mv (o := 120) hoT.mask; rw [hom] at this; exact this
      links := hl
      events := ⟨_, by rw [show sa + BitVec.ofNat 64 0 = sa from BitVec.add_zero _]; exact hS.events⟩
      fixups := ⟨_, hS.fixups⟩
      pending := ⟨_, hS.pending⟩
      cacheC := hcT.ptr
      cacheM := mv (o := 192) hcT.mask }
  obtain ⟨n, hn⟩ := hsr.pow2
  rw [hsm] at hn
  rcases n with _ | n
  · exact absurd (by omega : h.x.seeds.mask = 0) h0
  · rw [Nat.pow_succ] at hn
    omega

/-- The segment's blocks, in the order its drop frees them. -/
theorem segD_perm (h : SegHdrs) : (segD h).Perm h.blocks := by
  unfold segD SegHdrs.blocks
  exact List.perm_iff_count.mpr fun x ↦ by simp only [List.count_append]; omega

/-- The rows' blocks, in the order `drop_glue::<RowSet>` frees them. -/
theorem rows_perm (rs : Nat → RowTable) : (rowSetDrop (rowHdrs rs)).Perm (rowBlocks rs) := by
  refine (rowSetDrop_perm _).trans (List.Perm.of_eq ?_)
  simp [WalkMem.rowSetBlocks, rowHdrs, rowBlocks, WalkMem.RowsHdr.blocks, RowTable.blocks, WalkMem.rowBytes,
    SegWalk.rowBytes, List.range_succ, List.flatMap_map]

/-- **The drop's blocks are the heap's**, in another order. -/
theorem outD_perm (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (hl : VecHdr) :
    (outD (outB hs hc h rs hl)).Perm (heapBlocks hs hc h rs (hl.block 200)) := by
  have h1 := segD_perm h
  have h2 := rows_perm rs
  unfold outD outB heapBlocks
  refine List.perm_iff_count.mpr fun x ↦ ?_
  have e1 := List.perm_iff_count.mp h1 x
  have e2 := List.perm_iff_count.mp h2 x
  simp only [List.count_append]
  omega

/-- **The out of the worker's heap as its drop reads it**, with the blocks in its order. -/
theorem of_heap {ro : List Region} {d : DataMem} {o : BitVec 64} {r : ProverAsm.Model.Execute.Run}
    {g : Segment} {ks : Array KeccakState} {bl : List Region}
    (H : HeapAt ro d o (o + 288#64) (o + 560#64) r g ks bl) :
    ∃ b, OF b o d ∧ (outD b).Perm bl := by
  obtain ⟨hs, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, rfl, -⟩ := H
  obtain ⟨hl, hv, rfl, -, -⟩ : SegWalk.Kit.LanesAt d (o + 560#64) ks lb := hP.lanes
  have hs0 : VecHdrAt d (o + BitVec.ofNat 64 0) hs r.streams.size := by
    rw [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _]
    exact hrun.streams
  exact ⟨outB hs hc h rs hl, ⟨⟨_, hs0⟩, ⟨_, hrun.counts⟩, rowSetAt_rowHdrs hP.rows, hP.prof, sf_of_heap hseg hP,
    ⟨_, hv⟩⟩, outD_perm hs hc h rs hl⟩

variable [Host] {rt : Runtime} {S Sf : Nat}

/-- **`drop_glue::<(Run, Segment, Vec<Lanes>)>` meets `OutDropSpec`** at the worker's kit, placed at `k`, with
`drop_glue::<Segment>` at `ks`, given `free`'s contract with `Sf` bytes of stack, `Sf + 80 ≤ S`, and
`drop_glue::<RowSet>`'s with the hole left alone. -/
theorem outDrop_spec {k ks : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code k)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 80 ≤ S)
    (hrs : ProverX64V3Clmul.DropGlue.RowSetDropSpecH rt (S - 16)) (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    OutDropSpec (workerKit reads E) rt S := by
  intro σ g bl m ⟨hrt, hdf, _, hH, hlive, hdisj, hpl⟩
  obtain ⟨hmap, hnw, hgot, hoff, hstk⟩ := hpl
  obtain ⟨b, hF, hperm⟩ := of_heap hH
  have hlm := hrt.2.2.1.2.2
  have hposl : ∀ x ∈ bl, 0 < x.2 := fun x hx ↦ (hlm x (hlive x hx).1).2.2.2.2.1
  have hpos : ∀ x ∈ outD b, 0 < x.2 := fun x hx ↦ hposl x (hperm.subset hx)
  have eS : S - 16 + oF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
  have hself : ∀ (a : BitVec 64) {n i : Nat}, i < n → InRange a n (a + BitVec.ofNat 64 i) := fun a n i hi ↦ by
    show (a + BitVec.ofNat 64 i - a).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  have V : Pre oF rt (S - 16) σ [(reg m .rdi, outSz)] (outD b) m :=
    { ok := oF_ok
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ by
        rw [List.mem_singleton] at ho
        subst ho
        exact ⟨hmap, hnw, fun i hi ↦ ⟨(hoff _ (hself _ hi)).1, by rw [eS]; exact (hoff _ (hself _ hi)).2.1⟩, hgot⟩
      objsApart := List.pairwise_singleton _ _
      live := fun x hx ↦ (hlive x (hperm.subset hx)).1
      nodup := hperm.nodup_iff.mpr (nodup_of_apart hdisj.2 hposl)
      blocks := fun x hx i hi ↦ ⟨by
          rw [eS]; exact hstk _ ⟨x, hperm.subset hx, hself _ hi⟩, fun o ho hin ↦ by
          rw [List.mem_singleton] at ho
          subst ho
          exact (hoff _ hin).2.2 ⟨x, hperm.subset hx, hself _ hi⟩⟩ }
  refine (out_spec hp hps hdk hfree (Sr := S - 24) (by omega) (by rwa [show S - 24 + 8 = S - 16 by omega])
    (by omega) b σ m ⟨V, hpos, hF⟩).mono fun st ⟨hpc, hsp, ⟨σ', hpost, hl, hdf'⟩, hk⟩ ↦
      .inl ⟨hpc, hsp, σ', ?_, fun x ↦ ?_, hdf', hk⟩
  · rw [eS] at hpost
    have e : InBlocks (outD b) = InRegions bl := funext fun a ↦ propext (inBlocks_perm hperm a)
    rw [← e]
    exact hpost
  · rw [hl, eraseAll_perm hperm, mem_eraseAll_iff hrt.2.2.1.2.1 hposl]
    simp

/-- **`OutDropSpec` from the placements and `free`'s contract**: the three glues placed, `Sf + 80 ≤ S`. -/
theorem outDrop_placed {k ks kr : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code k)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 80 ≤ S) (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    OutDropSpec (workerKit reads E) rt S :=
  outDrop_spec hp hps hdk hfree hS
    (ProverX64V3Clmul.DropGlue.RowSet.rowSetDropH_spec hpr hdk hfree (by omega)) reads E

end

end ProverX64V3Clmul.Execute.SegDrop

#guard_axioms ProverX64V3Clmul.Execute.SegDrop.outDrop_placed
