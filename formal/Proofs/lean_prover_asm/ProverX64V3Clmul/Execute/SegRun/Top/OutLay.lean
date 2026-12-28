module

public import ProverX64V3Clmul.Execute.SegRun.Top.OutHeap
public import ProverX64V3Clmul.Trace.Append.Table
public import ProverX64V3Clmul.Execute.WalkMem.Rows
import ProverAsm.Heavy

/-!
# Where a segment's output keeps its parts (x86-64)

`OutLay`: of a segment worker's output at `o`, what `finish` and the drop after it need: the counts' and the Keccak steps' `Vec`s, the six tables of
rows, and the output's blocks `bl` in the order its drop frees them, with their kinds (`split`): the counts', the chunks of rows, the steps', the blocks
`hd` that the drop reads, and others. `outLay_of_heap` gives it from the output's heap (`HeapAt`), its blocks in another order.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (RowTable RowTableAt)
open ProverX64V3Clmul.Execute.SegWalk.Kit (HeapAt)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt)
open ProverX64V3Clmul.DropGlue.RunVec2 (runVec2Free runVec2Reads RunVec2Ok)
open ProverX64V3Clmul.Shim.Drop (Within)
open ProverX64V3Clmul.Trace.Append (Tbl)

@[expose] public section

/-- The chunks of rows of the tables `X`. -/
def chunksOfTabs (X : Tbl → RowsHdr) : List Region := Tbl.all.flatMap fun tb ↦ (X tb).chunks.flatMap (·.block tb.kind.size)

/-- **An output at `o`**: its counts' `Vec` `hc` (`pcs` of them), its Keccak steps' `hl` (`n`), its tables `X` with `N tb` rows, its blocks `bl`. -/
structure OutLay (d : DataMem) (o : BitVec 64) (bl : List Region) (hc hl : VecHdr) (X : Tbl → RowsHdr) (N : Tbl → Nat) (pcs n : Nat)
    (hd : List Region) : Prop where
  counts : VecHdrAt d (o + 24#64) hc pcs
  lanes : VecHdrAt d (o + 560#64) hl n
  tabs : ∀ tb : Tbl, RowsAt d (o + 48#64 + BitVec.ofNat 64 tb.H) (X tb) (N tb)
  split : ∃ z, bl.Perm (hc.block 4 ++ (chunksOfTabs X ++ (hl.block 200 ++ (hd ++ z))))
  outer : ∀ tb, ∀ b ∈ (X tb).outer.block 24, b ∈ hd
  free : bl.map (·.1) = runVec2Free d o
  ok : (∀ b ∈ bl, b.2 < 2 ^ 63) → RunVec2Ok d o
  reads : ∀ r ∈ runVec2Reads d o, ∃ b ∈ hd, Within r.1 r.2 b.1 b.2

end

public section

/-- Table `t` of rows as `finish` reads it. -/
theorem rowsAt_of_tab {d : DataMem} {a : BitVec 64} {x : RowTable} (h : RowTableAt d a x) : RowsAt d a ⟨x.outer, x.chunks.map Prod.fst⟩ x.count := by
  refine ⟨?_, h.count, ?_, fun i hi ↦ ?_⟩
  · show VecHdrAt d a x.outer (x.chunks.map Prod.fst).length
    rw [List.length_map]
    exact h.outer
  · show (x.chunks.map Prod.fst).length = _
    rw [List.length_map]
    exact h.nChunks
  · have hi' : i < x.chunks.length := by simpa using hi
    show (x.chunks.map Prod.fst)[i].cap.toNat = _ ∧ VecHdrAt d _ (x.chunks.map Prod.fst)[i] _
    rw [List.getElem_map]
    have hc := h.chunks i hi'
    rw [h.lens i hi'] at hc
    exact ⟨h.caps i hi', hc⟩

/-- **An output's heap has the layout `OutLay`**, its blocks in the order of its drop. -/
theorem outLay_of_heap {ro : List Region} {d : DataMem} {o : BitVec 64} {r : ProverAsm.Model.Execute.Run} {g : ProverAsm.Model.Segments.Segment}
    {ks : Array LeanVM.Semantics.KeccakState} {bl : List Region} (H : HeapAt ro d o (o + 288#64) (o + 560#64) r g ks bl) :
    ∃ bl' hc hl X N pcs hd, bl'.Perm bl ∧ OutLay d o bl' hc hl X N pcs ks.size hd := by
  obtain ⟨hs, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, rfl, -⟩ := H
  obtain ⟨hl, hv, rfl, -, -⟩ : SegWalk.Kit.LanesAt d (o + 560#64) ks lb := hP.lanes
  obtain ⟨z, hz⟩ := dropBlocks_split hs hc h rs hl
  have hsub : ∀ b ∈ segDrop h, b ∈ dropBlocks hs hc h rs hl := fun b hb ↦
    List.mem_append_left _ (List.mem_append_right _ hb)
  have e : (List.range 6).flatMap (chunkBlocks rs) = chunksOfTabs fun tb ↦ ⟨(rs tb.idx).outer, (rs tb.idx).chunks.map Prod.fst⟩ := by
    simp only [chunksOfTabs, Tbl.all, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map, chunkBlocks]
    simp only [List.append_assoc]
    rfl
  refine ⟨dropBlocks hs hc h rs hl, hc, hl, fun tb ↦ ⟨(rs tb.idx).outer, (rs tb.idx).chunks.map Prod.fst⟩, fun tb ↦ (rs tb.idx).count, pcs,
    headBlocks h rs, dropBlocks_perm hs hc h rs hl,
    { counts := hrun.counts
      lanes := hv
      tabs := fun tb ↦ ?_
      split := ⟨z, e ▸ hz⟩
      outer := fun tb b hb ↦ List.mem_append_left _ (List.mem_flatMap.2 ⟨tb.idx, List.mem_range.2 (Nat.lt_succ_of_le tb.idx_le), hb⟩)
      free := drop_free hrun hseg hP hv
      ok := fun h63 ↦ drop_ok hP fun b hb ↦ h63 b (hsub b hb)
      reads := drop_reads hP }⟩
  have hT := rowsAt_of_tab (hP.rows tb.idx (Nat.lt_succ_of_le tb.idx_le))
  rwa [show o + BitVec.ofNat 64 (48 + 32 * tb.idx) = o + 48#64 + BitVec.ofNat 64 tb.H by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl] at hT

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.outLay_of_heap
