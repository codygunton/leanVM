module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverAsm.Model.Execute.Machine

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler: the model's step

`runArithS isXor r a b c` on a segment's machine (`arith_step`): the three cells `fp + a`,
`fp + b`, `fp + c`, each past `MAX_CELLS` an `OutOfMemory` fault; then `arithRun`, in the code's
order:

1. `MUL` only (the back-solve, `backRun`): if `c` is written and exactly one of `a`, `b` is, the
   other is put to `c / k` (`k` the written one), a `BackSolveThroughZero` fault if `k = 0`;
2. `read a`, `read b` (each `ensure`, the slot, `abandon` if unwritten, `bump`);
3. `put_counted(c, a ⊕ b)` (`put`, then `bump`), the sum for `XOR`, the product for `MUL`;
4. the row of table `0` (`XOR`) or `1` (`MUL`), the pc advanced.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM runArithS cellAt maxCells Fault Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`MUL`'s back-solve** (nothing for `XOR`): with `c` written and exactly one of `a`, `b`
written, the other put to `c · k⁻¹`, `k` the written one's, a fault if `k = 0`. -/
def backRun (isXor : Bool) (aa ab ac : Nat) : MachineM (SegMem GPow) Unit :=
  if !isXor then do
    if ← Machine.writtenS ac then
      let ha ← Machine.writtenS aa
      let hb ← Machine.writtenS ab
      if ha != hb then
        let vk ← Machine.getS (if ha then aa else ab)
        if vk = 0 then throw .backSolveThroughZero
        let vc ← Machine.getS ac
        Machine.putS (if ha then ab else aa) (vc * vk⁻¹)
  else pure ()

/-- **The arithmetic** on a segment's machine, its cells `aa`, `ab`, `ac` in range (the code
of `runArithS` after `cell_at`): `MUL`'s back-solve (`backRun`'s steps, inline), the two reads,
`put_counted`, the row, the pc advanced. -/
def arithRun (isXor : Bool) (r : Run) (aa ab ac : Nat) : MachineM (SegMem GPow) Run := do
  if !isXor then
    if ← Machine.writtenS ac then
      let ha ← Machine.writtenS aa
      let hb ← Machine.writtenS ab
      if ha != hb then
        let vk ← Machine.getS (if ha then aa else ab)
        if vk = 0 then throw .backSolveThroughZero
        let vc ← Machine.getS ac
        Machine.putS (if ha then ab else aa) (vc * vk⁻¹)
  let va ← Machine.readS aa
  let vb ← Machine.readS ab
  Machine.putCountedS ac (if isXor then va + vb else va * vb)
  Machine.rowS (if isXor then 0 else 1)
  pure { r with pc := r.pc + 1 }

theorem cellAt_ok {fp o : Nat} (h : fp + o < maxCells) : cellAt fp o = .ok (fp + o) := by
  simp [cellAt, ProverAsm.Model.Execute.runAt, show fp + o + 1 ≤ maxCells from h]

theorem cellAt_err {fp o : Nat} (h : ¬ fp + o < maxCells) : cellAt fp o = .error .outOfMemory := by
  simp [cellAt, ProverAsm.Model.Execute.runAt, show ¬ fp + o + 1 ≤ maxCells by omega]

/-- **The model's `XOR`/`MUL`** on a segment's machine: the three cells, `OutOfMemory` past
`MAX_CELLS`, else `arithRun`. -/
theorem arith_step (isXor : Bool) (r : Run) (a b c : Nat) (s : SegMem GPow) :
    runArithS (M := SegMem GPow) isXor r a b c s =
      if r.fp + a < maxCells ∧ r.fp + b < maxCells ∧ r.fp + c < maxCells then
        arithRun isXor r (r.fp + a) (r.fp + b) (r.fp + c) s
      else .error .outOfMemory := by
  unfold runArithS
  by_cases ha : r.fp + a < maxCells
  · by_cases hb : r.fp + b < maxCells
    · by_cases hc : r.fp + c < maxCells
      · simp only [cellAt_ok ha, cellAt_ok hb, cellAt_ok hc, ha, hb, hc, and_self, ↓reduceIte]
        rfl
      · simp only [cellAt_ok ha, cellAt_ok hb, cellAt_err hc, hc, and_false, ↓reduceIte]
        rfl
    · simp only [cellAt_ok ha, cellAt_err hb, hb, false_and, and_false, ↓reduceIte]
      rfl
  · simp only [cellAt_err ha, ha, false_and, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
