module

public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# `walk::<Segment>`'s `Alloc` handlers: the model's allocation

`allocateS` (`ProverAsm/Model/Execute/Machine.lean`) on a segment's machine, in the order of the
code's shared allocation path (`.LBB520_579`, directive 4242): the pointer's cell `fp + ptr`, an
`OutOfMemory` fault from `fp + ptr ≥ MAX_CELLS`; the new `next_free = base + size`, an
`OutOfMemory` fault past `MAX_CELLS`; then `allocTail`: `g_grow(next_free)`, `g_note(base)`,
`ensure(next_free - 1)` where the region is not empty, `g_pow(base)`, `put(cell, g^base)`. The
model takes `g_pow` before `ensure`; the two commute (`gPow_ensure`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine allocateS cellAt runAt maxCells Fault Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The allocation's machine steps in the code's order**, from `s`, the region `[nf, nf')`, the
pointer's cell `cell`: `g_grow(nf')`, `g_note(nf)`, `ensure(nf' - 1)` where `nf < nf'`, then the
put of `g_pow(nf)` into `cell`. -/
def allocTail (s : SegMem GPow) (nf nf' cell : Nat) : SegMem GPow :=
  let s := (s.gGrow nf').gNote nf
  let s1 := if nf < nf' then s.ensure (nf' - 1) else s
  let (p, s2) := s1.gPow nf
  s2.put cell (ofK p)

end

public section

/-- `g_pow` and `ensure` commute: `g_pow` reads the shared table and may only give up. -/
theorem gPow_ensure (s : SegMem GPow) (k i : Nat) :
    (s.ensure i).gPow k = ((s.gPow k).1, (s.gPow k).2.ensure i) := by
  unfold SegMem.gPow SegMem.ensure SegMem.abandon
  split <;> rfl

/-- **The model's allocation** on a segment's machine: `OutOfMemory` for the pointer's cell, then
for the region; else the run's `next_free` moved past the region and `allocTail`. -/
theorem allocate_step (r : Run) (ptr size : Nat) (s : SegMem GPow) :
    allocateS (M := SegMem GPow) r ptr size s =
      if r.fp + ptr < maxCells then
        if r.nextFree + size ≤ maxCells then
          .ok ({ r with nextFree := r.nextFree + size },
            allocTail s r.nextFree (r.nextFree + size) (r.fp + ptr))
        else .error .outOfMemory
      else .error .outOfMemory := by
  have hl : ∀ {α : Type} (x : Nat) (f : Nat → ProverAsm.Model.Execute.MachineM (SegMem GPow) α),
      (liftM (pure x : Except Fault Nat) >>= f) = f x := fun _ _ ↦ rfl
  simp only [allocateS, cellAt, runAt]
  by_cases h1 : r.fp + ptr < maxCells
  · simp only [show r.fp + ptr + 1 ≤ maxCells from h1, h1, ↓reduceIte, hl]
    by_cases h2 : r.nextFree + size ≤ maxCells
    · simp only [Nat.add_zero, h2, ↓reduceIte, hl, allocTail]
      by_cases h3 : r.nextFree < r.nextFree + size
      · simp only [h3, ↓reduceIte, gPow_ensure]
        rfl
      · simp only [h3, ↓reduceIte]
        rfl
    · simp only [Nat.add_zero, h2, ↓reduceIte]
      rfl
  · simp only [show ¬ r.fp + ptr + 1 ≤ maxCells by omega, h1, ↓reduceIte]
    rfl
end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
