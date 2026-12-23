module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model

/-!
# A bit or limb hint's bits' base: the model's outcomes

`bitsBaseS fp bits nbits s` (`bits_base`, on a segment's machine), each case as the handlers' code
tests it:

- `bits_stack_ok`, `bits_stack_err`: a stack destination, its run below `MAX_CELLS` or not;
- `bits_heap_cell_err`, `bits_heap_err`, `bits_heap_ok`, `bits_heap_run_err`: a heap destination,
  its pointer's cell past `MAX_CELLS`, `heap_base`'s fault, its base and the run from it.

`heapBaseS` stays folded: its result is the hypothesis.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault runAt bitsBaseS heapBaseS maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellAt_ok cellAt_err)

public section

variable {fp nbits : Nat} {s : SegMem GPow}

theorem bits_stack_ok {b : Nat} (h : fp + b + nbits ≤ maxCells) :
    bitsBaseS (M := SegMem GPow) fp (.stack b) nbits s = .ok (fp + b, s) := by
  simp only [bitsBaseS, runAt, h, ↓reduceIte]; rfl

theorem bits_stack_err {b : Nat} (h : maxCells < fp + b + nbits) :
    bitsBaseS (M := SegMem GPow) fp (.stack b) nbits s = .error .outOfMemory := by
  simp only [bitsBaseS, runAt, show ¬ fp + b + nbits ≤ maxCells by omega, ↓reduceIte]; rfl

theorem bits_heap_cell_err {p : Nat} (h : maxCells ≤ fp + p) :
    bitsBaseS (M := SegMem GPow) fp (.heap p) nbits s = .error .outOfMemory := by
  simp only [bitsBaseS, cellAt_err (show ¬ fp + p < maxCells by omega)]; rfl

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

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
