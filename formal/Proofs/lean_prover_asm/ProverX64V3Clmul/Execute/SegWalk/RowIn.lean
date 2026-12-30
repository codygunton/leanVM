module

public import ProverX64V3Clmul.Execute.SegWalk.Op

/-!
# A row in its table's blocks (x86-64)

- `row_in`: a table's row lies in its chunk's block;
- `RowsOld.of_bytes`, `RowNew.keep`: memory that keeps the rows' blocks keeps the rows, a pushed one
  too;
- `RowNew.from_entry`: a row pushed from where the rows are the entry's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

public section

/-- **Row `n` of a table lies in its chunk's block.** -/
theorem row_in {d : DataMem} {a : BitVec 64} {x : RowTable} {t n : Nat} (h : RowTableAl d a x)
    (hn : n < x.count) : ∃ hk : n / chunkRows < x.chunks.length,
      (x.chunks[n / chunkRows].1.ptr, rowBytes t * chunkRows) ∈
        x.chunks[n / chunkRows].1.block (rowBytes t) ∧
      ∀ i < rowBytes t, InRange x.chunks[n / chunkRows].1.ptr (rowBytes t * chunkRows)
        (rowAt x t n + BitVec.ofNat 64 i) := by
  have hk : n / chunkRows < x.chunks.length := by rw [h.nChunks]; unfold chunkRows; omega
  have hcap := h.caps _ hk
  have h0 : x.chunks[n / chunkRows].1.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; cases hcap
  refine ⟨hk, by simp only [VecHdr.block, h0, ↓reduceIte, hcap, List.mem_singleton], fun i hi ↦ ?_⟩
  have hmod : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  have hle : rowBytes t * (n % chunkRows) + rowBytes t ≤ rowBytes t * chunkRows := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hmod
  simp only [rowAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off0 (by omega)

/-- A row's chunk's block is one of its table's, `t < 6` one of the rows'. -/
theorem chunk_mem {x : RowTable} {t k : Nat} (hk : k < x.chunks.length) {y : Region}
    (hy : y ∈ x.chunks[k].1.block (rowBytes t)) : y ∈ x.blocks t :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hk, hy⟩)

/-- **The rows where memory keeps their blocks.** -/
theorem RowsOld.of_bytes {d d' : DataMem} {rs : Nat → RowTable} {a : Nat → BitVec 64}
    (hT : ∀ t < 6, RowTableAl d (a t) (rs t))
    (h : ∀ p, InRegions (rowBlocks rs) p → d'.get? p = d.get? p) : RowsOld d d' rs rs :=
  fun u hu n hn ↦ ⟨rfl, fun i hi ↦ by
    obtain ⟨hk, hmem, hin⟩ := row_in (t := u) (hT u hu) hn
    exact h _ ⟨_, List.mem_flatMap.2 ⟨u, List.mem_range.2 hu, chunk_mem hk hmem⟩, hin i hi⟩⟩

/-- **A pushed row where memory keeps the rows' blocks after the push** (the new row's among them). -/
theorem RowNew.keep {d0 d d' : DataMem} {rs rs' : Nat → RowTable} {t : Nat}
    {fs : List (Nat × Nat × Nat)} {a : Nat → BitVec 64} (ht : t < 6) (h : RowNew d0 d rs rs' t fs)
    (hT : ∀ u < 6, RowTableAl d (a u) (rs' u))
    (hb : ∀ p, InRegions (rowBlocks rs') p → d'.get? p = d.get? p) : RowNew d0 d' rs rs' t fs where
  old u hu n hn := by
    obtain ⟨h1, h2⟩ := h.old u hu n hn
    refine ⟨h1, fun i hi ↦ ?_⟩
    have h3 := (RowsOld.of_bytes hT hb u hu n (by have := h.count u hu; omega)).2 i hi
    rw [h1] at h3
    exact h3.trans (h2 i hi)
  count := h.count
  new f hf := by
    obtain ⟨h1, hw⟩ := h.new f hf
    refine ⟨h1, hw.of_agree fun i hi ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (RowsOld.of_bytes hT hb t ht _ (by rw [h.count t ht, ite_eq_left rfl]; omega)).2 (f.1 + i)
      (by omega)

/-- **A row pushed from `d`, where the rows' bytes are `d0`'s**, is one pushed from `d0`. -/
theorem RowNew.from_entry {d0 d d' : DataMem} {rs rs' : Nat → RowTable} {t : Nat}
    {fs : List (Nat × Nat × Nat)} {a : Nat → BitVec 64} (h : RowNew d d' rs rs' t fs)
    (hT : ∀ u < 6, RowTableAl d0 (a u) (rs u))
    (hb : ∀ p, InRegions (rowBlocks rs) p → d.get? p = d0.get? p) : RowNew d0 d' rs rs' t fs where
  old u hu n hn := by
    obtain ⟨h1, h2⟩ := h.old u hu n hn
    refine ⟨h1, fun i hi ↦ (h2 i hi).trans ?_⟩
    exact ((RowsOld.of_bytes hT hb) u hu n hn).2 i hi
  count := h.count
  new := h.new

end

end ProverX64V3Clmul.Execute.SegWalk
