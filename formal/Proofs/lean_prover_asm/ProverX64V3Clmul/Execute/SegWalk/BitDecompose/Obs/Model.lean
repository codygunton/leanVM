module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Model
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.BitsBase

/-!
# `walk::<Segment>`'s `BitDecompose` handler: the model's outcomes

`bitDecomposeM` by the value's cell and the bits' base (`bitsBaseS`), each as the code's tests
decide it:

- `bd_cell_err`: the value's cell past `MAX_CELLS`;
- `bd_ok`, `bd_err`: past the cell, the bits' base `bb` and the machine `s1`, or its fault.

The bits' base's cases are the bit and limb handlers' (`ObsKit/BitsBase.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault cellAt runAt bitsBaseS heapBaseS wordBit wordOf maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

public section

variable {fp value nbits : Nat} {bits : Exec.BitsDest} {s : SegMem GPow}

/-- **The value's cell past `MAX_CELLS`.** -/
theorem bd_cell_err (h : maxCells ≤ fp + value) :
    bitDecomposeM fp value bits nbits s = .error .outOfMemory := by
  simp only [bitDecomposeM, Arith.cellAt_err (show ¬ fp + value < maxCells by omega)]; rfl

/-- **The bits' base and the machine after it**: the loop's writes from there. -/
theorem bd_ok {bb : Nat} {s1 : SegMem GPow} (h : fp + value < maxCells)
    (hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe (fp + value)).2 = .ok (bb, s1)) :
    bitDecomposeM fp value bits nbits s = .ok (putEachSeg s1 bb
      (fun j ↦ wordOf (wordBit (s.observe (fp + value)).1.word j)) nbits) := by
  simp [bitDecomposeM, Arith.cellAt_ok h, hb]

/-- **The bits' base's fault.** -/
theorem bd_err {f : Fault} (h : fp + value < maxCells)
    (hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe (fp + value)).2 = .error f) :
    bitDecomposeM fp value bits nbits s = .error f := by
  simp [bitDecomposeM, Arith.cellAt_ok h, hb]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
