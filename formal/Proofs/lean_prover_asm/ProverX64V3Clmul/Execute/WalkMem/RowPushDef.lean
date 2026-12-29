module

public import ProverX64V3Clmul.Execute.SegRun.Launch.KeepPart

/-!
# Part of `RowPush` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.RowPush`:
`add_ofNat_ofNat`, `mem_rowSetBlocks`, `zip_get`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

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

/-- Two offsets from one base, as one. -/
theorem add_ofNat_ofNat (a : BitVec 64) (o o' : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 o' = a + BitVec.ofNat 64 (o + o') := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end ProverX64V3Clmul.Execute.WalkMem
