module

public import ProverX64V3Clmul.Hints.Extend.KeepDef
public import ProverX64V3Clmul.Pool.Basic

/-!
# Part of `Grow` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.Extend.Grow`:
`wordAt_of_copy`.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

public section

/-- **A word copied**: the `k` bytes at `o` of a copy of `N ≥ o + k` bytes hold the word they held. -/
theorem wordAt_of_copy {d d' : DataMem} {a a' : BitVec 64} {N o k v : Nat}
    (hc : BytesAt d' a' (NativeRustcX64.bytesOf d a N)) (hw : WordAt d (a + BitVec.ofNat 64 o) k v)
    (hle : o + k ≤ N) : WordAt d' (a' + BitVec.ofNat 64 o) k v := by
  have he : ∀ i < k, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hc (o + i) (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hs := hw.1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    rw [hx, Option.getD_some]
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.mp hi)]

end

end ProverX64V3Clmul.Hints.ExtendProof
