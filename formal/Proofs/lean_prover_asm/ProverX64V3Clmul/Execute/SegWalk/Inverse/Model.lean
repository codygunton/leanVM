module

public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# `walk::<Segment>`'s `Inverse` handler: the model's step

`runHintS` of `RHint.inverse value dst` on a segment's machine (`inverse_step`): the cell
`fp + value` read (`Segment`'s `get`, `observe`: a cell not its own the segment sees unwritten is
an event), then `put(fp + dst, v⁻¹)`, `0` for `v = 0` (`invOr0`); each cell an `OutOfMemory` fault
past `MAX_CELLS`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine runHintS cellAt runAt maxCells Fault Run RHint)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The inverse the hint writes: `v⁻¹`, `0` for `v = 0`. -/
def invOr0 (v : E) : E := if v = 0 then 0 else v⁻¹

end

public section

/-- **The model's `Inverse`** on a segment's machine: `value`'s cell read, then `put(dst, v⁻¹)`;
`OutOfMemory` for a cell past `MAX_CELLS`. -/
theorem inverse_step (r : Run) (value dst sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.inverse value dst) sid s =
      if r.fp + value < maxCells then
        if r.fp + dst < maxCells then
          .ok (r, (s.observe (r.fp + value)).2.put (r.fp + dst)
            (invOr0 (s.observe (r.fp + value)).1.word))
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHintS, cellAt, runAt]
  by_cases hv : r.fp + value < maxCells
  · by_cases hd : r.fp + dst < maxCells
    · simp only [show r.fp + value + 1 ≤ maxCells from hv, show r.fp + dst + 1 ≤ maxCells from hd,
        hv, hd, ↓reduceIte]
      rfl
    · simp only [show r.fp + value + 1 ≤ maxCells from hv,
        show ¬ r.fp + dst + 1 ≤ maxCells by omega, hv, hd, ↓reduceIte]
      rfl
  · simp only [show ¬ r.fp + value + 1 ≤ maxCells by omega, hv, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
