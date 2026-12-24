module

public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model

/-!
# `walk::<Segment>`'s `FieldLimbs` handler: the model's outcomes

`fieldLimbsM` by the value's cell and the run of `len` cells from `fp + base`, as the code's tests
decide them:

- `limb`: the loop's word `j`, the word's limb `j` (`0` past the third);
- `fl_cell_err`: the value's cell past `MAX_CELLS`;
- `fl_run_err`, `fl_ok`: the run past `MAX_CELLS`; else the loop's writes from `fp + base` on the
  observe's machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellAt_ok cellAt_err)

@[expose] public section

/-- **The loop's word `j`**: the word `w`'s limb `j`, `0` past the third. -/
def limb (w : E) (j : Nat) : E := ofK ([w.c0, w.c1, w.c2].getD j 0)

end

public section

variable {fp value base len : Nat} {s : SegMem GPow}

/-- **The value's cell past `MAX_CELLS`.** -/
theorem fl_cell_err (h : maxCells ≤ fp + value) :
    fieldLimbsM fp value base len s = .error .outOfMemory := by
  simp only [fieldLimbsM, cellAt_err (show ¬ fp + value < maxCells by omega)]; rfl

/-- **The run past `MAX_CELLS`.** -/
theorem fl_run_err (h : fp + value < maxCells) (hr : maxCells < fp + base + len) :
    fieldLimbsM fp value base len s = .error .outOfMemory := by
  simp [fieldLimbsM, cellAt_ok h, ProverAsm.Model.Execute.runAt,
    show ¬ fp + base + len ≤ maxCells by omega]

/-- **The run below `MAX_CELLS`**: the loop's writes of the observed word's limbs from
`fp + base`. -/
theorem fl_ok (h : fp + value < maxCells) (hr : fp + base + len ≤ maxCells) :
    fieldLimbsM fp value base len s = .ok (putEachSeg (s.observe (fp + value)).2 (fp + base)
      (limb (s.observe (fp + value)).1.word) len) := by
  simp [fieldLimbsM, cellAt_ok h, ProverAsm.Model.Execute.runAt, hr]
  rfl

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
