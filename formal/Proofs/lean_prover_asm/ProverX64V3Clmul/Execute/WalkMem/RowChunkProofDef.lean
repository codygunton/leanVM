module

public import ProverX64V3Clmul.Execute.WalkMem.RowsAppendDef

/-!
# Part of `RowChunkProof` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.RowChunkProof`:
`of_shift`, `of_shift`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- **A word read at another address** where the bytes are the same. -/
theorem WordAt.of_shift {d d' : DataMem} {a b : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' b n v := by
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hag i (List.mem_range.mp hi)]

/-- **A `Vec` header read at another address** where its 24 bytes are the same. -/
theorem VecHdrAt.of_shift {d d' : DataMem} {a b : BitVec 64} {v : VecHdr} {len : Nat}
    (h : VecHdrAt d a v len)
    (hag : ∀ i < 24, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    VecHdrAt d' b v len := by
  obtain ⟨h0, h8, h16, hl⟩ := h
  have sh : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d'.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [add_ofNat_ofNat, add_ofNat_ofNat]; exact hag _ (by omega)
  exact ⟨WordAt.of_shift h0 fun i hi ↦ hag i (by omega), WordAt.of_shift h8 (sh 8 (by decide)),
    WordAt.of_shift h16 (sh 16 (by decide)), hl⟩

end

end ProverX64V3Clmul.Execute.WalkMem
