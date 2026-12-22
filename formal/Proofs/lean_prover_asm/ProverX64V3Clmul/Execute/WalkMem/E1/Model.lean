module

public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Hints.Equiv

/-!
# Group B-E1's hints: the model's steps

`runHint` (`ProverAsm.Model.Execute.Model`) of the hints group B-E1 proves on `walk::<Mem>`
(`FrameAddress`, `CellAddress`, `Print`, `Inverse`, `WitnessStack`, the `Alloc*` hints), each
written as the machine code meets it: first the cell checks (`cellAt`, an `OutOfMemory` fault past
`MAX_CELLS`), then the hint's effect. The handlers' proofs rewrite with these.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Run RHint Fault runHint cellAt runAt maxCells allocate)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable {T : Type} [ProverAsm.Model.Execute.GPowTable T]

/-- `cell_at`: the cell, or `OutOfMemory` at `MAX_CELLS` or past it. -/
theorem cellAt_eq (b o : Nat) :
    cellAt b o = if b + o < maxCells then .ok (b + o) else .error .outOfMemory := by
  unfold cellAt runAt
  by_cases h : b + o < maxCells
  · simp only [show b + o + 1 ≤ maxCells by omega, h, ↓reduceIte]; rfl
  · simp only [show ¬ b + o + 1 ≤ maxCells by omega, h, ↓reduceIte]; rfl

/-- **`FrameAddress`**: `g_note` of the cell `fp + offset`. -/
theorem frameAddress_step (m : Mem T) (r : Run) (o sid : Nat) :
    runHint m r (.frameAddress o) sid =
      if r.fp + o < maxCells then .ok (m.gNote (r.fp + o), r) else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  split <;> rfl

/-- **`Print`**: the cell checked, nothing written (its output is stderr's). -/
theorem print_step (m : Mem T) (r : Run) (c sid : Nat) :
    runHint m r (.print c) sid =
      if r.fp + c < maxCells then .ok (m, r) else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  split <;> rfl

/-- **`CellAddress`**: the cell `fp + cell` covered, its power `g^cell` put at `fp + ptr`. -/
theorem cellAddress_step (m : Mem T) (r : Run) (p c sid : Nat) :
    runHint m r (.cellAddress p c) sid =
      if r.fp + c < maxCells then
        if r.fp + p < maxCells then
          do
            let m' ← (m.gGrow (r.fp + c)).put (r.fp + p) (ofK ((m.gGrow (r.fp + c)).gPow (r.fp + c)))
            pure (m', r)
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  by_cases hc : r.fp + c < maxCells <;> by_cases hp : r.fp + p < maxCells <;>
    simp only [hc, hp, ↓reduceIte] <;> rfl

/-- **`Inverse`**: the word at `fp + value` (zero if unwritten), its inverse (zero's is zero) put
at `fp + dst`. -/
theorem inverse_step (m : Mem T) (r : Run) (v d sid : Nat) :
    runHint m r (.inverse v d) sid =
      if r.fp + v < maxCells then
        if r.fp + d < maxCells then
          do
            let m' ← m.put (r.fp + d) (if m.word (r.fp + v) = 0 then 0 else (m.word (r.fp + v))⁻¹)
            pure (m', r)
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [runHint, cellAt_eq]
  by_cases hv : r.fp + v < maxCells <;> by_cases hd : r.fp + d < maxCells <;>
    simp only [hv, hd, ↓reduceIte] <;> rfl

/-- **`Alloc`**: the allocation's tail. -/
theorem alloc_step (m : Mem T) (r : Run) (p s sid : Nat) :
    runHint m r (.alloc p s) sid = allocate m r p s := rfl

/-- **The allocation's tail**: the pointer cell checked, the region `[next_free, next_free + size)`
below `MAX_CELLS`, then the g-power table covering its end and noting its base, the cells reserved,
the base's power put in the pointer cell. -/
theorem allocate_eq (m : Mem T) (r : Run) (p s : Nat) :
    allocate m r p s =
      if r.fp + p < maxCells then
        if r.nextFree + s ≤ maxCells then
          let m1 := (m.gGrow (r.nextFree + s)).gNote r.nextFree
          let m2 := if r.nextFree < r.nextFree + s then m1.ensure (r.nextFree + s - 1) else m1
          do
            let m' ← m2.put (r.fp + p) (ofK (m2.gPow r.nextFree))
            pure (m', { r with nextFree := r.nextFree + s })
        else .error .outOfMemory
      else .error .outOfMemory := by
  simp only [allocate, cellAt_eq, runAt, Nat.add_zero]
  by_cases hp : r.fp + p < maxCells <;> by_cases hs : r.nextFree + s ≤ maxCells <;>
    simp only [hp, hs, ↓reduceIte] <;> rfl

end

/-! ## `g_note`, as `FrameAddress` and the allocations run it -/

public section

open ProverAsm.Model.Hints (GPow)

/-- `grow_to` of a covered index is no change. -/
theorem GPow.growTo_of_covers {t : GPow} {k : Nat} (h : t.covers k = true) : t.growTo k = t := by
  unfold GPow.growTo
  rw [if_neg]
  rw [ProverAsm.Model.Hints.GPow.covers_iff] at h
  rw [ProverAsm.Model.Hints.stride_eq]
  omega

/-- **`g_note` after the cover**: `g^k` (the covered table's `pow`) announced unless the index has
it, the table first grown to cover `k`. -/
theorem gNote_eq (m : Mem GPow) (k : Nat) :
    m.gNote k = if ((m.gGrow k).g.index.find ((m.gGrow k).g.pow k)).isNone then
      { m.gGrow k with g := { (m.gGrow k).g with
        index := (m.gGrow k).g.index.insert ((m.gGrow k).g.pow k) k } }
      else m.gGrow k := by
  simp only [Mem.gNote, Mem.gGrow]
  show { m with g := GPow.note m.g k } = _
  unfold GPow.note
  split <;> rfl

/-- `g_grow` of a covered index is no change. -/
theorem gGrow_of_covers {m : Mem GPow} {k : Nat} (h : m.g.covers k = true) : m.gGrow k = m := by
  show { m with g := m.g.growTo k } = m
  rw [GPow.growTo_of_covers h]

/-- `g_grow` twice is once, on a sound table below `MAX_INDEX`. -/
theorem gGrow_gGrow {m : Mem GPow} {k : Nat} (ht : m.g.Inv)
    (hk : k < ProverAsm.Model.Hints.maxIndex) : (m.gGrow k).gGrow k = m.gGrow k :=
  gGrow_of_covers (ht.growTo hk).2.1

/-- `g_note` after `g_grow` is `g_note`. -/
theorem gNote_gGrow {m : Mem GPow} {k : Nat} (ht : m.g.Inv)
    (hk : k < ProverAsm.Model.Hints.maxIndex) : (m.gGrow k).gNote k = m.gNote k := by
  rw [gNote_eq, gNote_eq, gGrow_gGrow ht hk]

/-- **`g_note` where the index has `g^k`**: only the cover. -/
theorem gNote_found {m : Mem GPow} {k : Nat}
    (h : ((m.gGrow k).g.index.find ((m.gGrow k).g.pow k)).isSome) : m.gNote k = m.gGrow k := by
  rw [gNote_eq, if_neg (by simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using h)]

end

end ProverX64V3Clmul.Execute.WalkMem.E1
