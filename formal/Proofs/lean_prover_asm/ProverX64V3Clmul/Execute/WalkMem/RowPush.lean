module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `Rows::push` in memory (x86-64)

Each op handler of `walk::<Mem>` inlines `Rows::push` (`trace.rs`) on its table of the `RowSet` in
the loop's frame: when the table's `n` rows fill its chunks (`n % CHUNK = 0`), a new chunk
(`malloc` of `CHUNK` rows, the chunks' `Vec` perhaps grown); then the row at the end of the last
chunk, the chunk's length and the table's row count advanced.

`RowPushed.of_inChunk`: the push without a new chunk, from the memory it leaves: the row's fields,
the chunk's length `n % CHUNK + 1`, the row count `n + 1`, every other byte kept. It is
`RowPushed` (`WalkMem/Rows.lean`) when the `RowSet`'s bytes and its blocks are apart
(`Disjoint ((rw, 192) :: rowSetBlocks rh)`, which the loop's `Held.disj` gives).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (inRange_off inRange_sub)

open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-! ## The `RowSet`'s blocks -/

theorem zip_get {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6) :
    (rh.zip rowBytes)[j]'(by simp [hl, rowBytes]; omega) = (rh[j]'(by omega), rowBytes.getD j 0) := by
  simp only [List.getElem_zip, List.getD_eq_getElem?_getD]
  congr
  have : j < rowBytes.length := by simp [rowBytes]; omega
  simp [List.getElem?_eq_getElem this]

/-- A block of the `RowSet`'s tables is one of `rowSetBlocks`. -/
theorem mem_rowSetBlocks {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6)
    {b : Region} (hb : b ∈ (rh[j]'(by omega)).blocks (rowBytes.getD j 0)) : b ∈ rowSetBlocks rh :=
  List.mem_flatMap.mpr ⟨_, List.getElem_mem (l := rh.zip rowBytes) (n := j)
    (by simp [hl, rowBytes]; omega), by rw [zip_get hl hj]; exact hb⟩

/-! ## Ranges as intervals -/

/-- Two offsets from one base, as one. -/
theorem add_ofNat_ofNat (a : BitVec 64) (o o' : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 o' = a + BitVec.ofNat 64 (o + o') := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end ProverX64V3Clmul.Execute.WalkMem
