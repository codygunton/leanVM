module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Model

/-!
# `walk::<Segment>`'s `AllocFrames`, `AllocDyn` and `AllocArm` hints: the outcomes

`dynE`, `armE`, `framesE`: the new `next_free` and the machine, or the fault, built from
`AllocKit.Model`'s `cellThen`, `logThen` (at the bound `MAX_CELLS`) and `allocE`. Only here does
`maxCells` meet `logThen`; no lemma unfolds `logThen` at it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (maxCells Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`AllocDyn { ptr, size }`'s outcome**: the size `g_log(x)` of the cell `fp + size`. -/
def dynE (s : SegMem GPow) (fp nf ptr size : Nat) : Except Fault (Nat × SegMem GPow) :=
  cellThen s fp size fun x s1 ↦ logThen maxCells s1 x fun n s2 ↦ allocE s2 fp nf ptr n

/-- **`AllocArm { ptr, sel, sizes }`'s outcome**: the size `sizes[g_log(x)]` of the cell
`fp + sel`. -/
def armE (s : SegMem GPow) (fp nf ptr sel : Nat) (sizes : List Nat) :
    Except Fault (Nat × SegMem GPow) :=
  cellThen s fp sel fun x s1 ↦ logThen maxCells s1 x fun n s2 ↦
    match sizes[n]? with
    | some m => allocE s2 fp nf ptr m
    | none => .error (.notAGPower x)

/-- **`AllocFrames { ptr, size, end, start_inverse, tail }`'s outcome**: the span
`x · start_inverse` of the cell `fp + end`, `NotAGPower(0)` if it is `0`; its logarithm `n`;
`size · n + tail` cells, `OutOfMemory` past 32 bits. -/
def framesE (s : SegMem GPow) (fp nf ptr size stop : Nat) (si : K) (tail : Nat) :
    Except Fault (Nat × SegMem GPow) :=
  cellThen s fp stop fun x s1 ↦
    if x * si = 0 then .error (.notAGPower (x * si)) else
    logThen maxCells s1 (x * si) fun n s2 ↦
      if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then allocE s2 fp nf ptr (size * n + tail)
      else .error .outOfMemory

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
