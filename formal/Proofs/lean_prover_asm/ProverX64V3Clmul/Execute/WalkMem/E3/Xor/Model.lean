module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# The model's `Xor` and `Mul` steps

`runOp`'s `Op::Xor { a, b, c }` and `Op::Mul { a, b, c }` (`ProverAsm.Model.Execute.Model`, both
`runArith`) in the order the shared handler takes its checks: the three cells `fp + a`, `fp + b`,
`fp + c` against `MAX_CELLS` (`runArith_oomA`, `runArith_oomB`, `runArith_oomC`), then, the three in
range, a `Mul`'s back-solve (`runArith_mul_zero`, `runArith_mul_solve`; none: `runArith_mul`, and
never for `Xor`: `runArith_xor`), the two reads and the result's `put_counted` (`finish`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

variable {T : Type}

/-- **`Xor`'s step** is `runArith`'s with `isXor`, the Keccak steps kept. -/
theorem runOp_xor [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (a b c : Nat) :
    runOp plan ks x r (.xor a b c) = (runArith true x r a b c).map fun p ↦ (p.1, p.2, ks) := by
  simp only [runOp, bind, Except.bind, pure, Except.pure]
  cases runArith true x r a b c <;> rfl

/-- **`Mul`'s step** is `runArith`'s without `isXor`, the Keccak steps kept. -/
theorem runOp_mul [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (a b c : Nat) :
    runOp plan ks x r (.mul a b c) = (runArith false x r a b c).map fun p ↦ (p.1, p.2, ks) := by
  simp only [runOp, bind, Except.bind, pure, Except.pure]
  cases runArith false x r a b c <;> rfl

/-- The op the shared handler runs: `Xor` or `Mul`. -/
def arithOp (isXor : Bool) (a b c : Nat) : Op := if isXor then .xor a b c else .mul a b c

/-- **The shared handler's step** is `runArith`'s, the Keccak steps kept. -/
theorem runOp_arith [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (isXor : Bool) (a b c : Nat) :
    runOp plan ks x r (arithOp isXor a b c) =
      (runArith isXor x r a b c).map fun p ↦ (p.1, p.2, ks) := by
  cases isXor
  · exact runOp_mul plan ks x r a b c
  · exact runOp_xor plan ks x r a b c

/-- **`a`'s cell out of range**: `OutOfMemory`. -/
theorem runArith_oomA (isXor : Bool) (x : Mem T) (r : Run) (a b c : Nat)
    (h : maxCells ≤ r.fp + a) : runArith isXor x r a b c = .error .outOfMemory := by
  simp only [runArith, cellAt_of_ge h]
  rfl

/-- **`b`'s cell out of range**, `a`'s in: `OutOfMemory`. -/
theorem runArith_oomB (isXor : Bool) (x : Mem T) (r : Run) (a b c : Nat)
    (ha : r.fp + a < maxCells) (h : maxCells ≤ r.fp + b) :
    runArith isXor x r a b c = .error .outOfMemory := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_ge h]
  rfl

/-- **`c`'s cell out of range**, `a`'s and `b`'s in: `OutOfMemory`. -/
theorem runArith_oomC (isXor : Bool) (x : Mem T) (r : Run) (a b c : Nat)
    (ha : r.fp + a < maxCells) (hb : r.fp + b < maxCells) (h : maxCells ≤ r.fp + c) :
    runArith isXor x r a b c = .error .outOfMemory := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_ge h]
  rfl

/-- **Past the back-solve**: the reads of `aa` and `ab`, the result's `put_counted` at `ac`, the pc
one more. -/
def finish (isXor : Bool) (x : Mem T) (r : Run) (aa ab ac : Nat) : Except Fault (Mem T × Run) := do
  let (va, _, x) := x.read aa
  let (vb, _, x) := x.read ab
  let (_, x) ← x.putCounted ac (if isXor then va + vb else va * vb)
  pure (x, { r with pc := r.pc + 1 })

/-- **An `Xor`, the three cells in range**: no back-solve. -/
theorem runArith_xor (x : Mem T) (r : Run) (a b c : Nat) (ha : r.fp + a < maxCells)
    (hb : r.fp + b < maxCells) (hc : r.fp + c < maxCells) :
    runArith true x r a b c = finish true x r (r.fp + a) (r.fp + b) (r.fp + c) := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind, finish]
  rfl

/-- **A `Mul` that does not back-solve** (the result not written, or both operands written or
neither), the three cells in range. -/
theorem runArith_mul (x : Mem T) (r : Run) (a b c : Nat) (ha : r.fp + a < maxCells)
    (hb : r.fp + b < maxCells) (hc : r.fp + c < maxCells)
    (h : x.isWritten (r.fp + c) = true → x.isWritten (r.fp + a) = x.isWritten (r.fp + b)) :
    runArith false x r a b c = finish false x r (r.fp + a) (r.fp + b) (r.fp + c) := by
  by_cases hw : x.isWritten (r.fp + c) = true
  · simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind,
      finish]
    simp [hw, h hw]
    rfl
  · simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind,
      finish]
    simp [hw]
    rfl

/-- **A `Mul`'s back-solve through zero**: the result written, exactly one operand, its word
zero. -/
theorem runArith_mul_zero (x : Mem T) (r : Run) (a b c : Nat) (ha : r.fp + a < maxCells)
    (hb : r.fp + b < maxCells) (hc : r.fp + c < maxCells) (hw : x.isWritten (r.fp + c) = true)
    (hne : x.isWritten (r.fp + a) ≠ x.isWritten (r.fp + b))
    (hz : x.word (if x.isWritten (r.fp + a) then r.fp + a else r.fp + b) = 0) :
    runArith false x r a b c = .error .backSolveThroughZero := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind]
  simp [hw, hne, hz]
  rfl

/-- **A `Mul`'s back-solve**: the result written, exactly one operand, its word `vk` not zero; the
other operand `put` with the result's word over `vk`, then `finish`. -/
theorem runArith_mul_solve (x : Mem T) (r : Run) (a b c : Nat) (ha : r.fp + a < maxCells)
    (hb : r.fp + b < maxCells) (hc : r.fp + c < maxCells) (hw : x.isWritten (r.fp + c) = true)
    (hne : x.isWritten (r.fp + a) ≠ x.isWritten (r.fp + b))
    (hz : x.word (if x.isWritten (r.fp + a) then r.fp + a else r.fp + b) ≠ 0) :
    runArith false x r a b c = (do
      let x ← x.put (if x.isWritten (r.fp + a) then r.fp + b else r.fp + a)
        (x.word (r.fp + c) * (x.word (if x.isWritten (r.fp + a) then r.fp + a else r.fp + b))⁻¹)
      finish false x r (r.fp + a) (r.fp + b) (r.fp + c)) := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind,
    finish]
  simp [hw, hne, hz]

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
