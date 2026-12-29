module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Outcome

/-!
# `walk::<Segment>`'s `AllocDyn` hint: the model's step

`dyn_step`: `runHintS` of `AllocDyn { ptr, size }` on a segment's machine is `dynE`. The proof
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

/-- `getS` on a segment's machine is `observe`'s. -/
theorem getS_eq (s : SegMem GPow) (c : Nat) :
    Machine.getS c s = .ok (obsW s c, obsS s c) := by
  rw [show Machine.getS c s = .ok (Machine.get s c) from rfl, get_seg]

/-- The cell below `MAX_CELLS`. -/
theorem cellAt_ok {fp a : Nat} (h : fp + a < maxCells) : cellAt fp a = .ok (fp + a) := by
  unfold cellAt runAt
  have h' : fp + a + 1 ≤ maxCells := by omega
  simp only [h', ↓reduceIte]
  rfl

/-- The cell past `MAX_CELLS`. -/
theorem cellAt_err {fp a : Nat} (h : ¬ fp + a < maxCells) : cellAt fp a = .error .outOfMemory := by
  unfold cellAt runAt
  have h' : ¬ fp + a + 1 ≤ maxCells := by omega
  simp only [h', ↓reduceIte]
  rfl

/-- **The model's `AllocDyn`** on a segment's machine is `dynE`. -/
theorem dyn_step (r : Run) (ptr size sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.allocDyn ptr size) sid s =
      (dynE s r.fp r.nextFree ptr size).map (withNf r) := by
  rw [runHintS, bind_apply, lift_apply]
  unfold dynE cellThen
  by_cases h : r.fp + size < maxCells
  · rw [cellAt_ok h, ok_bind', ok_bind', bind_apply, getS_eq, ok_bind', bind_apply,
      lift_apply]
    simp only [h, ↓reduceIte]
    rcases inK (obsW s (r.fp + size)) with e | x
    · rfl
    · rw [ok_bind', ok_bind', bind_apply]
      exact logThen_map maxCells (obsS s (r.fp + size)) x r (fun n s2 ↦ allocateS r ptr n s2) _
        fun n s2 ↦ allocate_eq r ptr n s2
  · rw [cellAt_err h, error_bind', error_bind']
    simp only [h, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
