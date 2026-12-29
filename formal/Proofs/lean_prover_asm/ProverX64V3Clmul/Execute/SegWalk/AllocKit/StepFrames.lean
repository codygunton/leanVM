module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.StepDyn

/-!
# `walk::<Segment>`'s `AllocFrames` hint: the model's step

`frames_step`: `runHintS` of `AllocFrames { ptr, size, end, start_inverse, tail }` on a segment's
machine is `framesE`. The proof
rewrites the hint's `do` block one bind at a time (no `simp` over `runHintS`: the kernel would
evaluate `SegMem.gLogBelow`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine MachineM runHintS allocateS cellAt runAt maxCells Fault Run
  RHint inK)
open ProverAsm.Model.Execute.MachineM (bind_apply lift_apply)
open ProverAsm.Model.Execute.Except (ok_bind' error_bind')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **The model's `AllocFrames`** on a segment's machine is `framesE`. -/
theorem frames_step (r : Run) (ptr size stop sid : Nat) (si : K) (tail : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.allocFrames ptr size stop si tail) sid s =
      (framesE s r.fp r.nextFree ptr size stop si tail).map (withNf r) := by
  rw [runHintS, bind_apply, lift_apply]
  unfold framesE cellThen
  by_cases h : r.fp + stop < maxCells
  · rw [cellAt_ok h, ok_bind', ok_bind', bind_apply, getS_eq, ok_bind', bind_apply,
      lift_apply]
    simp only [h, ↓reduceIte]
    rcases inK (obsW s (r.fp + stop)) with e | x
    · rfl
    · rw [ok_bind', ok_bind']
      by_cases h0 : x * si = 0
      · simp only [h0, ↓reduceIte]
        rfl
      · simp only [h0, ↓reduceIte, bind_apply]
        refine logThen_map maxCells (obsS s (r.fp + stop)) (x * si) r
          (fun n s2 ↦ (if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then
            allocateS r ptr (size * n + tail) else throw Fault.outOfMemory) s2)
          (fun n s2 ↦ if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then
            allocE s2 r.fp r.nextFree ptr (size * n + tail) else .error .outOfMemory) fun n s2 ↦ ?_
        by_cases hc : size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32
        · simp only [hc]
          exact allocate_eq r ptr _ s2
        · simp only [hc]
          rfl
  · rw [cellAt_err h, error_bind', error_bind']
    simp only [h, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
