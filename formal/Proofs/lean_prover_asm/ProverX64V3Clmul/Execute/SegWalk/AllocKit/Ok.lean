module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Outcome

/-!
# `walk::<Segment>`'s `AllocFrames`, `AllocDyn` and `AllocArm` hints: the outcomes past the read

For any machine `s`: the cell below `MAX_CELLS`, its word `x` in `K`, an outcome is its
continuation at `x` and `observe`'s machine (`cellThen_ok`, `dynE_ok`, `armE_ok`, `framesE_ok`).
A handler's proof rewrites with these; it never unfolds `cellThen` at its own machine, whose
`g_log_below` the kernel would evaluate.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (maxCells Fault inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`cellThen` at a cell below `MAX_CELLS` whose word is `x` in `K`**: `then_` at `x` and
`observe`'s machine. -/
theorem cellThen_ok {s : SegMem GPow} {fp a : Nat} {x : K}
    {then_ : K → SegMem GPow → Except Fault (Nat × SegMem GPow)} (h : fp + a < maxCells)
    (hx : inK (obsW s (fp + a)) = .ok x) : cellThen s fp a then_ = then_ x (obsS s (fp + a)) := by
  unfold cellThen
  rw [ite_eq_left_of_eq_true _ _ (eq_true h), hx]

/-- **`dynE` past the cell's read**: `g_log_below(x, MAX_CELLS)` on `observe`'s machine, then the
allocation. -/
theorem dynE_ok {s : SegMem GPow} {fp nf ptr size : Nat} {x : K} (h : fp + size < maxCells)
    (hx : inK (obsW s (fp + size)) = .ok x) :
    dynE s fp nf ptr size =
      logThen maxCells (obsS s (fp + size)) x fun n s2 ↦ allocE s2 fp nf ptr n := by
  unfold dynE
  exact cellThen_ok h hx

/-- **`armE` past the cell's read**: `g_log_below(x, MAX_CELLS)` on `observe`'s machine, then the
size `sizes[n]` and the allocation. -/
theorem armE_ok {s : SegMem GPow} {fp nf ptr sel : Nat} {sizes : List Nat} {x : K}
    (h : fp + sel < maxCells) (hx : inK (obsW s (fp + sel)) = .ok x) :
    armE s fp nf ptr sel sizes =
      logThen maxCells (obsS s (fp + sel)) x fun n s2 ↦
        match sizes[n]? with
        | some m => allocE s2 fp nf ptr m
        | none => .error (.notAGPower x) := by
  unfold armE
  exact cellThen_ok h hx

/-- **`framesE` past the cell's read**: `NotAGPower(0)` if the span `x · start_inverse` is `0`,
else `g_log_below(x · start_inverse, MAX_CELLS)` on `observe`'s machine, then the size
`size · n + tail` and the allocation. -/
theorem framesE_ok {s : SegMem GPow} {fp nf ptr size stop tail : Nat} {si x : K}
    (h : fp + stop < maxCells) (hx : inK (obsW s (fp + stop)) = .ok x) :
    framesE s fp nf ptr size stop si tail =
      if x * si = 0 then .error (.notAGPower (x * si)) else
      logThen maxCells (obsS s (fp + stop)) (x * si) fun n s2 ↦
        if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then allocE s2 fp nf ptr (size * n + tail)
        else .error .outOfMemory := by
  unfold framesE
  exact cellThen_ok h hx

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
