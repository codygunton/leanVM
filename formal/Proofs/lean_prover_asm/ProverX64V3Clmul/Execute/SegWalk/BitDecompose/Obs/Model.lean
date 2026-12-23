module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Model

/-!
# `walk::<Segment>`'s `BitDecompose` handler: the model's outcomes

`bitDecomposeM` by the value's cell and the bits' base (`bitsBaseS`), each as the code's tests
decide it:

- `bd_cell_err`: the value's cell past `MAX_CELLS`;
- `bd_ok`, `bd_err`: past the cell, the bits' base `bb` and the machine `s1`, or its fault;
- `bits_stack_ok`, `bits_stack_err`: a stack destination, its run below `MAX_CELLS` or not;
- `bits_heap_cell_err`, `bits_heap_err`, `bits_heap_ok`, `bits_heap_run_err`: a heap destination,
  its pointer's cell, `heap_base`'s fault or result, the run from it.

`heapBaseS` stays folded: its result is the hypothesis.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault cellAt runAt bitsBaseS heapBaseS wordBit wordOf maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach

public section

variable {fp value nbits : Nat} {bits : Exec.BitsDest} {s : SegMem GPow}

theorem cellAt_ok {b o : Nat} (h : b + o < maxCells) : cellAt b o = .ok (b + o) := by
  simp only [ProverAsm.Model.Execute.cellAt, runAt, show b + o + 1 ≤ maxCells by omega, ↓reduceIte]; rfl

theorem cellAt_err {b o : Nat} (h : maxCells ≤ b + o) : cellAt b o = .error .outOfMemory := by
  simp only [ProverAsm.Model.Execute.cellAt, runAt, show ¬ b + o + 1 ≤ maxCells by omega, ↓reduceIte]; rfl

/-- **The value's cell past `MAX_CELLS`.** -/
theorem bd_cell_err (h : maxCells ≤ fp + value) :
    bitDecomposeM fp value bits nbits s = .error .outOfMemory := by
  simp only [bitDecomposeM, cellAt_err h]; rfl

/-- **The bits' base and the machine after it**: the loop's writes from there. -/
theorem bd_ok {bb : Nat} {s1 : SegMem GPow} (h : fp + value < maxCells)
    (hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe (fp + value)).2 = .ok (bb, s1)) :
    bitDecomposeM fp value bits nbits s = .ok (putEachSeg s1 bb
      (fun j ↦ wordOf (wordBit (s.observe (fp + value)).1.word j)) nbits) := by
  simp [bitDecomposeM, cellAt_ok h, hb]

/-- **The bits' base's fault.** -/
theorem bd_err {f : Fault} (h : fp + value < maxCells)
    (hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe (fp + value)).2 = .error f) :
    bitDecomposeM fp value bits nbits s = .error f := by
  simp [bitDecomposeM, cellAt_ok h, hb]

theorem bits_stack_ok {b : Nat} (h : fp + b + nbits ≤ maxCells) :
    bitsBaseS (M := SegMem GPow) fp (.stack b) nbits s = .ok (fp + b, s) := by
  simp only [bitsBaseS, runAt, h, ↓reduceIte]; rfl

theorem bits_stack_err {b : Nat} (h : maxCells < fp + b + nbits) :
    bitsBaseS (M := SegMem GPow) fp (.stack b) nbits s = .error .outOfMemory := by
  simp only [bitsBaseS, runAt, show ¬ fp + b + nbits ≤ maxCells by omega, ↓reduceIte]; rfl

theorem bits_heap_cell_err {p : Nat} (h : maxCells ≤ fp + p) :
    bitsBaseS (M := SegMem GPow) fp (.heap p) nbits s = .error .outOfMemory := by
  simp only [bitsBaseS, cellAt_err h]; rfl

theorem bits_heap_err {p : Nat} {f : Fault} (h : fp + p < maxCells)
    (hh : heapBaseS (M := SegMem GPow) (fp + p) s = .error f) :
    bitsBaseS (M := SegMem GPow) fp (.heap p) nbits s = .error f := by
  simp [bitsBaseS, cellAt_ok h, hh, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
    StateT.lift, Except.bind]

theorem bits_heap_ok {p hb : Nat} {s' : SegMem GPow} (h : fp + p < maxCells)
    (hh : heapBaseS (M := SegMem GPow) (fp + p) s = .ok (hb, s')) (hr : hb + nbits ≤ maxCells) :
    bitsBaseS (M := SegMem GPow) fp (.heap p) nbits s = .ok (hb, s') := by
  simp [bitsBaseS, cellAt_ok h, hh, runAt, hr, bind, StateT.bind, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, Except.bind]

theorem bits_heap_run_err {p hb : Nat} {s' : SegMem GPow} (h : fp + p < maxCells)
    (hh : heapBaseS (M := SegMem GPow) (fp + p) s = .ok (hb, s')) (hr : maxCells < hb + nbits) :
    bitsBaseS (M := SegMem GPow) fp (.heap p) nbits s = .error .outOfMemory := by
  simp [bitsBaseS, cellAt_ok h, hh, runAt, show ¬ hb + nbits ≤ maxCells by omega, bind,
    StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, Except.bind]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
