module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverAsm.Model.Execute.Machine

/-!
# `walk::<Segment>`'s `Set` handler: the model's step

`runOpS` of `Op.set o k` on a segment's machine (`set_step`): the cell `c = fp + o`, an
`OutOfMemory` fault from `c ≥ MAX_CELLS`, else `put_counted(c, k)` (`SegMem.put`, then
`SegMem.bump`) and the row of table `2` (`SegMem.row`), the pc advanced. The code inlines the
three in that order (`Set/Cuts.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine runOpS cellAt runAt maxCells Fault Run Op Plan)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- The machine after `SET`'s cell `c`: `put`, `bump`, the row of table `2`. -/
def setMem (s : SegMem GPow) (c : Nat) (k : E) : SegMem GPow := ((s.put c k).bump c).2.row 2

theorem setMem_eq (s : SegMem GPow) (c : Nat) (k : E) :
    setMem s c k = ((s.put c k).bump c).2.row 2 := by
  unfold setMem; rfl

/-- **The model's `SET`** on a segment's machine: `put_counted(fp + o, k)` and the row, or
`OutOfMemory` past `MAX_CELLS`. -/
theorem set_step (plan : Plan) (ks : Array KeccakState) (r : Run) (o : Nat) (k : E)
    (s : SegMem GPow) :
    runOpS (M := SegMem GPow) plan ks r (.set o k) s =
      if r.fp + o < maxCells then .ok (({ r with pc := r.pc + 1 }, ks), setMem s (r.fp + o) k)
      else .error .outOfMemory := by
  simp only [runOpS, cellAt, runAt]
  by_cases h : r.fp + o < maxCells
  · simp only [show r.fp + o + 1 ≤ maxCells from h, h, ↓reduceIte]
    rfl
  · simp only [show ¬ r.fp + o + 1 ≤ maxCells by omega, h, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Set
