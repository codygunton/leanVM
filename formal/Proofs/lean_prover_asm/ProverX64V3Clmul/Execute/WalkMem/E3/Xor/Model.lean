module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# The model's `Xor` and `Mul` steps

`runOp`'s `Op::Xor { a, b, c }` and `Op::Mul { a, b, c }` (`ProverAsm.Model.Execute.Model`, both
`runArith`) in the order the shared handler takes its checks: the three cells `fp + a`, `fp + b`,
`fp + c` against `MAX_CELLS` (`runArith_oomA`, `runArith_oomB`, `runArith_oomC`), then, the three in
range, a `Mul`'s back-solve (`backSolve`), the two reads and the result's `put_counted`
(`runArith_ok`).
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

/-- **A `Mul`'s back-solve** of cells `aa`, `ab`, `ac` (`execute.rs:1278`): with the result
written and exactly one operand, the other operand `put` with the result over the written one's
word, a zero word failing; else the `Mem` unchanged. -/
def backSolve (isXor : Bool) (x : Mem T) (aa ab ac : Nat) : Except Fault (Mem T) :=
  if !isXor && x.isWritten ac then
    let ha := x.isWritten aa
    let hb := x.isWritten ab
    if ha != hb then do
      let vk := x.word (if ha then aa else ab)
      if vk = 0 then throw .backSolveThroughZero
      x.put (if ha then ab else aa) (x.word ac * vk⁻¹)
    else pure x
  else pure x

/-- An `Xor` never back-solves. -/
theorem backSolve_xor (x : Mem T) (aa ab ac : Nat) : backSolve true x aa ab ac = .ok x := rfl

/-- **The three cells in range**: the back-solve, the reads of `a` and `b`, the result's
`put_counted`, the pc one more. -/
theorem runArith_ok (isXor : Bool) (x : Mem T) (r : Run) (a b c : Nat)
    (ha : r.fp + a < maxCells) (hb : r.fp + b < maxCells) (hc : r.fp + c < maxCells) :
    runArith isXor x r a b c = (do
      let x ← backSolve isXor x (r.fp + a) (r.fp + b) (r.fp + c)
      let (va, _, x) := x.read (r.fp + a)
      let (vb, _, x) := x.read (r.fp + b)
      let (_, x) ← x.putCounted (r.fp + c) (if isXor then va + vb else va * vb)
      pure (x, { r with pc := r.pc + 1 })) := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, backSolve]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
