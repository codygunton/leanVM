module

public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeDef
public import ProverX64V3Clmul.Execute.SegRun.Top.CutsDef

/-!
# Part of `AgreeObjs` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs`:
`vec_elem_in`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

public section

/-- **An element's byte of a `Vec`** (`len` elements of `size` bytes) is in the `Vec`'s block. -/
theorem vec_elem_in {d : DataMem} {a : BitVec 64} {h : VecHdr} {len size i j : Nat}
    (hv : VecHdrAt d a h len) (hi : i < len) (hj : j < size) :
    InRegions (h.block size) (h.ptr + BitVec.ofNat 64 (size * i) + BitVec.ofNat 64 j) := by
  have hcap : i + 1 ≤ h.cap.toNat := by have := hv.2.2.2; omega
  have hne : h.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap
  have hle : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hcap
  unfold VecHdr.block
  rw [ite_eq_right hne]
  refine ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Hints.inRange_off ?_⟩
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Top
