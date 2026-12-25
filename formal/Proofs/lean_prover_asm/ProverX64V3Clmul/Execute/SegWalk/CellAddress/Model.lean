module

public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# `walk::<Segment>`'s `CellAddress` handler: the model's step

`runHintS` of `RHint.cellAddress ptr cell` on a segment's machine (`cellAddress_step`): the cell
`c = fp + cell` and the cell `p = fp + ptr`, each an `OutOfMemory` fault past `MAX_CELLS`;
`g_grow(c)` then `g_pow(c)` (`growPow`: the table's `pow c` where the shared table covers `c`, else
`1` and the segment gives up), then `put(p, g^c)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine runHintS cellAt runAt maxCells Fault Run RHint)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `g_grow(c)` then `g_pow(c)` on a segment: the table's power where it covers `c`, else `1`,
the segment given up. -/
def growPow (s : SegMem GPow) (c : Nat) : K × SegMem GPow :=
  if s.mem.g.covers c then (s.mem.g.pow c, s) else (1, s.abandon)

end

public section

/-- `g_grow` then `g_pow` on a segment is `growPow`. -/
theorem gGrow_gPow (s : SegMem GPow) (c : Nat) : (s.gGrow c).gPow c = growPow s c := by
  unfold SegMem.gGrow SegMem.gPow growPow
  by_cases h : s.mem.g.covers c = true
  · have h' : SharedGPowTable.covers s.mem.g c = true := h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : ¬ SharedGPowTable.covers s.mem.g c = true := h
    have h'' : ¬ SharedGPowTable.covers s.abandon.mem.g c = true := h
    simp only [h, h', Bool.false_eq_true, ↓reduceIte]
    split
    next hx => exact absurd hx h''
    next => rfl

/-- **The model's `CellAddress`** on a segment's machine: `c = fp + cell` and `p = fp + ptr`
below `MAX_CELLS`, then `put(p, g^c)` after `growPow`; else `OutOfMemory`. -/
theorem cellAddress_step (r : Run) (ptr cell sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.cellAddress ptr cell) sid s =
      if r.fp + cell < maxCells then
        if r.fp + ptr < maxCells then
          .ok (r, (growPow s (r.fp + cell)).2.put (r.fp + ptr) (ofK (growPow s (r.fp + cell)).1))
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHintS, cellAt, runAt]
  by_cases hc : r.fp + cell < maxCells
  · by_cases hp : r.fp + ptr < maxCells
    · simp only [show r.fp + cell + 1 ≤ maxCells from hc, show r.fp + ptr + 1 ≤ maxCells from hp,
        hc, hp, ↓reduceIte]
      show (pure _ : Except Fault _) = _
      rw [← gGrow_gPow]
      rfl
    · simp only [show r.fp + cell + 1 ≤ maxCells from hc, show ¬ r.fp + ptr + 1 ≤ maxCells by omega,
        hc, hp, ↓reduceIte]
      rfl
  · simp only [show ¬ r.fp + cell + 1 ≤ maxCells by omega, hc, ↓reduceIte]
    rfl

/-- `growPow` keeps the table. -/
theorem growPow_g (s : SegMem GPow) (c : Nat) : (growPow s c).2.mem.g = s.mem.g := by
  unfold growPow; split <;> rfl

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
