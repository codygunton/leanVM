module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Model
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Model

/-!
# `walk::<Segment>`'s `AllocFrames`, `AllocDyn` and `AllocArm` hints: the model's steps

`runHintS` of the three hints on a segment's machine, in the order the code runs them: the cell
(`fp + stop`, `fp + size`, `fp + sel`) and its `OutOfMemory` check; the cell's word read
(`Segment::observe`, `obsW`, `obsS`); `in_k`; for `AllocFrames` the span `x · start_inverse`,
`NotAGPower(0)` if it is `0`; `g_log_below` on the segment (`SegMem.gLogBelow`: the shared index,
the segment's cache, else `GPow::find` and the cache's insert), `NotAGPower` without a logarithm
below `MAX_CELLS`; for `AllocFrames` `size · n + tail` (`OutOfMemory` past 32 bits), for
`AllocArm` `sizes[k]` (`NotAGPower` past the list); then the allocation (`allocE`, the model's
`allocateS`, `Alloc.allocate_step`).

`framesE`, `dynE`, `armE` are the outcomes: the new `next_free` and the machine, or the fault;
`frames_step`, `dyn_step`, `arm_step` say each is `runHintS`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine MachineM runHintS allocateS cellAt runAt maxCells Fault Run RHint inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Alloc (allocTail allocate_step)

@[expose] public section

/-- The word `observe` reads at cell `c`. -/
abbrev obsW (s : SegMem GPow) (c : Nat) : E := (s.observe c).1.word

/-- The machine after `observe` of cell `c`. -/
abbrev obsS (s : SegMem GPow) (c : Nat) : SegMem GPow := (s.observe c).2

/-- **The allocation** of `size` cells at `next_free = nf` for the pointer `fp + ptr`: the new
`next_free` and `allocTail`'s machine, or `OutOfMemory`. -/
def allocE (s : SegMem GPow) (fp nf ptr size : Nat) : Except Fault (Nat × SegMem GPow) :=
  if fp + ptr < maxCells then
    if nf + size ≤ maxCells then .ok (nf + size, allocTail s nf (nf + size) (fp + ptr))
    else .error .outOfMemory
  else .error .outOfMemory

/-- **`g_log_below(x, N)` on the segment, then `then_`**. -/
def logThen (N : Nat) (s : SegMem GPow) (x : K)
    (then_ : Nat → SegMem GPow → Except Fault (Nat × SegMem GPow)) :
    Except Fault (Nat × SegMem GPow) :=
  gLogThen (s.gLogBelow x N) (.notAGPower x) then_

/-- **The cell `fp + a`'s value in `K`**, then `then_`: `OutOfMemory` past `MAX_CELLS`, `NotInK`
for a word not in `K`. -/
def cellThen (s : SegMem GPow) (fp a : Nat)
    (then_ : K → SegMem GPow → Except Fault (Nat × SegMem GPow)) :
    Except Fault (Nat × SegMem GPow) :=
  if fp + a < maxCells then
    match inK (obsW s (fp + a)) with
    | .ok x => then_ x (obsS s (fp + a))
    | .error f => .error f
  else .error .outOfMemory

end

public section

/-- **`allocateS` is `allocE`.** -/
theorem allocate_eq (r : Run) (ptr size : Nat) (s : SegMem GPow) :
    allocateS (M := SegMem GPow) r ptr size s =
      (allocE s r.fp r.nextFree ptr size).map fun p ↦ ({ r with nextFree := p.1 }, p.2) := by
  rw [allocate_step]
  unfold allocE
  split <;> [split; skip] <;> rfl

/-- The `Run` a hint's allocation leaves: `next_free` moved. -/
abbrev withNf (r : Run) (p : Nat × SegMem GPow) : Run × SegMem GPow := ({ r with nextFree := p.1 }, p.2)

/-- `gLogThen` of a mapped continuation is the mapped `gLogThen`, for any result. -/
theorem gLogThen_map {α β : Type} (p : Option Nat × SegMem GPow) (e : Fault)
    (g : Nat → SegMem GPow → Except Fault α) (w : α → β) :
    gLogThen p e (fun n s2 ↦ (g n s2).map w) = (gLogThen p e g).map w := by
  rcases p with ⟨_ | n, s2⟩ <;> rfl

/-- **`gLogOrS` on a segment's machine, bound to `f`**, for any bound `N`: `logThen`. Through
`GLog.Model`'s one matcher `gLogThen`. -/
theorem logThen_map (N : Nat) (s : SegMem GPow) (x : K) (r : Run)
    (f : Nat → SegMem GPow → Except Fault (Run × SegMem GPow))
    (then_ : Nat → SegMem GPow → Except Fault (Nat × SegMem GPow))
    (hf : ∀ n s2, f n s2 = (then_ n s2).map (withNf r)) :
    (Machine.gLogOrS (M := SegMem GPow) x N (.notAGPower x) s).bind (fun p ↦ f p.1 p.2) =
      (logThen N s x then_).map (withNf r) := by
  rw [gLogOrS_bind, logThen, ← gLogThen_map, funext fun n ↦ funext fun s2 ↦ hf n s2]

/-- `logThen` on `g_log_below`'s logarithm `e` below the bound. -/
theorem logThen_some {N : Nat} {s s2 : SegMem GPow} {x : K} {e : Nat}
    {then_ : Nat → SegMem GPow → Except Fault (Nat × SegMem GPow)}
    (h : s.gLogBelow x N = (some e, s2)) : logThen N s x then_ = then_ e s2 := by
  rw [logThen, h]; rfl

/-- `logThen` without a logarithm below the bound: `NotAGPower(x)`. -/
theorem logThen_none {N : Nat} {s : SegMem GPow} {x : K}
    {then_ : Nat → SegMem GPow → Except Fault (Nat × SegMem GPow)}
    (h : (s.gLogBelow x N).1 = none) : logThen N s x then_ = .error (.notAGPower x) := by
  rw [logThen]
  rcases hp : s.gLogBelow x N with ⟨_ | e, s2⟩
  · rfl
  · rw [hp] at h; cases h

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
