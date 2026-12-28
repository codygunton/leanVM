module

public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.WalkMem.RowPush

/-!
# One step's rows and lanes, from the kit's laws for many (x86-64)

`MemWalkKit.held_append` and `held_lanes_append` append any number of steps' rows and lane states. A
step of `walk::<Mem>` pushes one row (`RowsPushed`) and at most one lane state (`LanesPushed`):

- `RowsPushed.appended`: the row pushed is one step's rows appended, where the `RowSet`'s bytes and
  its blocks are apart before and after;
- `MemWalkKit.held_rows`, `MemWalkKit.held_lanes`: the kit's laws for one step.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open LeanVM.Semantics (KeccakState)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (inRange_off inRange_sub)

open ProverAsm.Model.Trace (Emit esCnt esBc)

public section

theorem tableHdr_eq {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6) :
    tableHdr rh j = rh[j]'(by omega) := by
  have : j < rh.length := by omega
  simp [tableHdr, List.getD_eq_getElem?_getD, this]

/-- A row's byte is a chunk's block's. -/
theorem row_block {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n k size : Nat} (H : RowsAt d a h n) (hk : k < n)
    {p : BitVec 64} (hp : InRange (rowAddr h size k) size p) :
    ∃ b ∈ h.chunks.flatMap (·.block size), InRange b.1 b.2 p := by
  obtain ⟨-, -, hlen, hch⟩ := H
  have hi : k / chunkRows < h.chunks.length := by rw [hlen]; unfold chunkRows; omega
  have hc := (hch _ hi).1
  have h0 : h.chunks[k / chunkRows].cap ≠ 0 := fun e ↦ by
    rw [e] at hc; exact absurd hc (by decide)
  refine ⟨((h.chunks[k / chunkRows]).ptr, size * chunkRows),
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩, ?_⟩
  · simp only [VecHdr.block, h0, ↓reduceIte, hc, List.mem_singleton]
  · unfold rowAddr at hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp
    refine inRange_sub ?_ hp
    have hm := Nat.mod_lt k (show 0 < chunkRows by decide)
    calc size * (k % chunkRows) + size = size * (k % chunkRows + 1) := (Nat.mul_succ ..).symm
      _ ≤ size * chunkRows := Nat.mul_le_mul_left _ hm

end

end ProverX64V3Clmul.Execute.WalkMem
