module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.StepDyn

/-!
# `walk::<Segment>`'s `AllocArm` hint: the model's step

`arm_step`: `runHintS` of `AllocArm { ptr, sel, sizes }` on a segment's machine is `armE`. The proof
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

/-- **The model's `AllocArm`** on a segment's machine is `armE`. -/
theorem arm_step (r : Run) (ptr sel sid : Nat) (sizes : List Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.allocArm ptr sel sizes) sid s =
      (armE s r.fp r.nextFree ptr sel sizes).map (withNf r) := by
  rw [runHintS, bind_apply, lift_apply]
  unfold armE cellThen
  by_cases h : r.fp + sel < maxCells
  · rw [cellAt_ok h, ok_bind', ok_bind', bind_apply, getS_eq, ok_bind', bind_apply,
      lift_apply]
    simp only [h, ↓reduceIte]
    rcases inK (obsW s (r.fp + sel)) with e | x
    · rfl
    · rw [ok_bind', ok_bind', bind_apply]
      refine logThen_map maxCells (obsS s (r.fp + sel)) x r
        (fun n s2 ↦ (match sizes[n]? with
          | some n => allocateS r ptr n
          | _ => throw (Fault.notAGPower x)) s2)
        (fun n s2 ↦ match sizes[n]? with
          | some m => allocE s2 r.fp r.nextFree ptr m
          | none => .error (.notAGPower x)) fun n s2 ↦ ?_
      cases sizes[n]? with
      | none => rfl
      | some m => exact allocate_eq r ptr m s2
  · rw [cellAt_err h, error_bind', error_bind']
    simp only [h, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
