module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.Ends.Basic

/-!
# A `RowSet` moved

`rowsAt_move`, `rowSetAt_move`: a `Rows<_>` and a `RowSet` hold at a copy of their bytes, their blocks kept. The walk's entry copies the `Run`'s to its frame,
its exit copies it back.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.Ends (wordAt_moveOff vecHdrAt_move)

public section

/-- **A `Rows<_>` moves** with its 32 bytes, its chunks' `Vec`'s block kept. -/
theorem rowsAt_move {d d' : DataMem} {a a' : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n)
    (hc : ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (h.outer.block 24) p → d'.get? p = d.get? p) : RowsAt d' a' h n := by
  obtain ⟨ho, hn, hl, hch⟩ := H
  refine ⟨vecHdrAt_move ho fun i hi ↦ hc i (by omega),
    wordAt_moveOff (o := 24) hn fun i hi ↦ hc _ (by omega), hl, fun i hi ↦ ⟨(hch i hi).1,
      ProverX64V3Clmul.Hints.VecHdrAt.of_agree (hch i hi).2 fun p hp ↦ hb p (VecHdr.inBlock_of ?_ hp)⟩⟩
  have := ho.2.2.2
  omega

/-- **A `RowSet` moves** with its 192 bytes, its blocks kept. -/
theorem rowSetAt_move {d d' : DataMem} {a a' : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh)
    (hc : ∀ i < 192, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p) : RowSetAt d' a' rh := by
  obtain ⟨hlen, hr⟩ := H
  refine ⟨hlen, fun j hj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hr j hj
  refine ⟨n, rowsAt_move hn (fun i hi ↦ ?_) fun p hp ↦ hb p ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc _ (by omega)
  · refine inRegions_mono (fun r hr ↦ ?_) hp
    have hz : j < (rh.zip rowBytes).length := by simp [hlen, rowBytes]; omega
    have hm := List.getElem_mem hz
    rw [List.getElem_zip] at hm
    exact List.mem_flatMap.mpr ⟨_, hm, List.mem_append_left _ hr⟩

end

end ProverX64V3Clmul.Execute.WalkMem
