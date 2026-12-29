module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Bridge`:
`errBytesAt_mapped`, `inBlock`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section
open ProverX64V3Clmul.Hints (inRange_off)

variable {d d' : DataMem}

/-- A `Vec`'s block holds its element `i < cap`'s bytes. -/
theorem VecHdr.inBlock {h : VecHdr} {size i j : Nat} (hi : i < h.cap.toNat) (hj : j < size) :
    InRegions (h.block size) (h.ptr + BitVec.ofNat 64 (size * i) + BitVec.ofNat 64 j) := by
  have hc : h.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi
  refine ⟨(h.ptr, size * h.cap.toNat), by simp only [VecHdr.block, hc, ite_false, List.mem_singleton],
    inRange_off ?_⟩
  have : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega

/-- The strings `ExecError::new` reads are data memory. -/
theorem errBytesAt_mapped [Kraken.Labels] (h : ErrBytesAt d) {r : Region}
    (hr : r ∈ errConstRegions) : Mapped d r.1 r.2 := by
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
  intro i hi
  show (d.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome
  rw [h pr hpr i hi]; rfl

end

end ProverX64V3Clmul.Execute.WalkMem
