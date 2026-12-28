module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap
public import ProverX64V3Clmul.Execute.SegWalk.RowsHold

/-!
# The rows `walk::<Segment>` leaves in the run (x86-64)

`outRows_of`: the rows' tables in the run's `RowSet` (`ra + 48`) that hold the walk's rows
(`RowsHold`) are an `OutRows`; `rowHdrs_blocks`: their blocks are the rows'.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk.Kit (rowHdrs)

public section

/-- **The tables' blocks, as their headers give them.** -/
theorem rowHdrs_blocks (rs : Nat → RowTable) : WalkMem.rowSetBlocks (rowHdrs rs) = rowBlocks rs := by
  simp [WalkMem.rowSetBlocks, rowHdrs, rowBlocks, WalkMem.RowsHdr.blocks, RowTable.blocks,
    WalkMem.rowBytes, rowBytes, List.range_succ, List.flatMap_map]

/-- A row's size, as the `RowSet`'s. -/
theorem rowBytes_eq {t : Nat} (ht : t < 6) : WalkMem.rowBytes.getD t 0 = rowBytes t := by
  rcases t with _ | _ | _ | _ | _ | _ | t <;> first | rfl | exact absurd ht (by omega)

theorem tableHdr_rowHdrs (rs : Nat → RowTable) {t : Nat} (ht : t < 6) :
    WalkMem.tableHdr (rowHdrs rs) t = ⟨(rs t).outer, (rs t).chunks.map Prod.fst⟩ := by
  simp [WalkMem.tableHdr, rowHdrs, ht]

/-- A row's address, as its table's headers give it. -/
theorem rowAddr_eq (rs : Nat → RowTable) {t : Nat} (ht : t < 6) (n : Nat) :
    WalkMem.rowAddr (WalkMem.tableHdr (rowHdrs rs) t) (WalkMem.rowBytes.getD t 0) n =
      rowAt (rs t) t n := by
  rw [tableHdr_rowHdrs rs ht, rowBytes_eq ht]
  unfold WalkMem.rowAddr rowAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (rs t).chunks[n / chunkRows]? <;> rfl

/-- **The run's `RowSet` holds the walk's rows.** -/
theorem outRows_of {d : DataMem} {ra : BitVec 64} {rs : Nat → RowTable}
    {l : List ProverAsm.Model.Execute.PassRow}
    (hT : ∀ t < 6, RowTableAt d (ra + BitVec.ofNat 64 (48 + 32 * t)) (rs t))
    (h : RowsHold d rs l) : OutRows d (ra + 48#64) (rowHdrs rs) l := by
  refine ⟨by simp [rowHdrs], fun t ht ↦ ⟨?_, fun i fs hi f hf ↦ ?_⟩⟩
  · obtain ⟨hl, hs⟩ := Kit.rowSetAt_rowHdrs hT
    obtain ⟨n, hn⟩ := hs t (by rw [hl]; exact ht)
    have ea : ra + 48#64 + BitVec.ofNat 64 (32 * t) = ra + BitVec.ofNat 64 (48 + 32 * t) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (rowHdrs rs)[t]'(by rw [hl]; exact ht) = WalkMem.tableHdr (rowHdrs rs) t := by
      simp [WalkMem.tableHdr, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show t < (rowHdrs rs).length by rw [hl]; exact ht)]
    have hnc : n = (rs t).count := by
      have h1 := hn.2.1
      rw [ea] at h1
      exact h1.2.symm.trans (hT t ht).count.2
    rw [e] at hn
    rw [← (h t ht).1, ← hnc]
    exact hn
  · rw [rowAddr_eq rs ht]
    exact ((h t ht).2 i fs hi f hf).2

/-- **The tables' `Vec`s are aligned, as their headers give them.** -/
theorem rhAligned_rowHdrs {rs : Nat → RowTable} (h : ∀ t < 6, (rs t).Aligned) : RhAligned (rowHdrs rs) := fun x hx ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := h t (List.mem_range.1 ht)
  refine ⟨h1, fun v hv ↦ ?_⟩
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hv
  exact h2 ch hch

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
