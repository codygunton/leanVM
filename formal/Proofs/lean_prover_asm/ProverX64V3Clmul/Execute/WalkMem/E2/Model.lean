module

public import ProverAsm.Model.Execute.Model

/-!
# The model's steps of B-E2's hints

`runHint` (`ProverAsm.Model.Execute.Model`) of `FieldLimbs`, `BitDecompose`, `BitDecomposeExp`,
`DigitDecomposeExp`, `WindowsExp` and `Log2Ceil`, in the order the code takes its checks, and the
loops `putEach` one cell at a time (`putEach_succ`), as the handlers' cuts meet them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute

@[expose] public section

variable {T : Type} [GPowTable T]

omit [GPowTable T] in
/-- **`putEach` one more cell**: the first `n` cells, then cell `b + n`. -/
theorem putEach_succ (m : Mem T) (b n : Nat) (f : Nat → E) :
    putEach m b (n + 1) f = (do let m ← putEach m b n f; m.put (b + n) (f n)) := by
  unfold putEach
  rw [List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]

omit [GPowTable T] in
theorem putEach_zero (m : Mem T) (b : Nat) (f : Nat → E) : putEach m b 0 f = .ok m := rfl

/-- `cell_at`'s check. -/
theorem cellAt_eq (base offset : Nat) :
    cellAt base offset = if base + offset < maxCells then .ok (base + offset) else .error .outOfMemory := by
  unfold cellAt runAt
  by_cases h : base + offset < maxCells
  · simp only [show base + offset + 1 ≤ maxCells by omega, h, ↓reduceIte]; rfl
  · simp only [show ¬ base + offset + 1 ≤ maxCells by omega, h, ↓reduceIte]; rfl

/-- `run_at`'s check. -/
theorem runAt_eq (base offset len : Nat) :
    runAt base offset len =
      if base + offset + len ≤ maxCells then .ok (base + offset) else .error .outOfMemory := rfl

/-- A limb of a word, as `FieldLimbs` writes it. -/
def limbOf (v : E) (j : Nat) : E := ofK ([v.c0, v.c1, v.c2].getD j 0)

/-- **`FieldLimbs`**: the value's cell and the run's checks, then the limbs put one by one. -/
theorem runHint_fieldLimbs (m : Mem T) (r : Run) (value base len sid : Nat) :
    runHint m r (.fieldLimbs value base len) sid =
      if r.fp + value < maxCells then
        if r.fp + base + len ≤ maxCells then
          (putEach m (r.fp + base) len (limbOf (m.word (r.fp + value)))).map (·, r)
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq, runAt_eq]
  by_cases h1 : r.fp + value < maxCells
  · by_cases h2 : r.fp + base + len ≤ maxCells
    · simp only [h1, h2, ↓reduceIte]
      change (putEach m (r.fp + base) len (limbOf (m.word (r.fp + value))) >>= fun x ↦
        pure (x, r)) = _
      cases putEach m (r.fp + base) len (limbOf (m.word (r.fp + value))) <;> rfl
    · simp only [h1, h2, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]; rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E2
