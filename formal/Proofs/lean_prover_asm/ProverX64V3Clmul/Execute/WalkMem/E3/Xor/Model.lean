module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model
public import ProverAsm.Model.Segments.SerialInv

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
  · simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind,
      finish]
    simp [hw]

/-- **A `Mul`'s back-solve through zero**: the result written, exactly one operand, its word
zero. -/
theorem runArith_mul_zero (x : Mem T) (r : Run) (a b c : Nat) (ha : r.fp + a < maxCells)
    (hb : r.fp + b < maxCells) (hc : r.fp + c < maxCells) (hw : x.isWritten (r.fp + c) = true)
    (hne : x.isWritten (r.fp + a) ≠ x.isWritten (r.fp + b))
    (hz : x.word (if x.isWritten (r.fp + a) then r.fp + a else r.fp + b) = 0) :
    runArith false x r a b c = .error .backSolveThroughZero := by
  simp only [runArith, cellAt_of_lt ha, cellAt_of_lt hb, cellAt_of_lt hc, bind, Except.bind]
  simp [hw, hne, hz]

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

/-! ## The counts -/

theorem counts_le_read {x : Mem T} (h : x.CountsLe) (c : Nat) :
    (x.read c).2.2.counts ≤ x.counts + 1 := by
  rw [Mem.read_counts]
  have := h c
  omega

theorem counts_le_bump {x : Mem T} (h : x.CountsLe) (c : Nat) :
    (x.bump c).2.counts ≤ x.counts + 1 := by
  rw [Mem.bump_counts]
  have := h c
  omega

/-- **`finish` and the counts**: from a machine with every count at most the highest, the two
reads and the result's `put_counted` keep that and raise the highest by at most `3`; the pc one
more. -/
theorem finish_counts {isXor : Bool} {x x' : Mem T} {r r' : Run} {aa ab ac : Nat}
    (hle : x.CountsLe) (h : finish isXor x r aa ab ac = .ok (x', r')) :
    x'.CountsLe ∧ x'.counts ≤ x.counts + 3 ∧ r' = { r with pc := r.pc + 1 } := by
  unfold finish at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hpc
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold Mem.putCounted at hpc
    simp only [bind, Except.bind] at hpc
    split at hpc
    · cases hpc
    · rename_i x2 hput
      simp only [pure, Except.pure, Except.ok.injEq] at hpc
      subst hpc
      have h1 := hle.read aa
      have h2 := h1.read ab
      have hs := Mem.sameCounts_put hput
      have h3 := hs.countsLe h2
      refine ⟨h3.bump ac, ?_, rfl⟩
      have e1 := counts_le_read hle aa
      have e4 : x2.counts ≤ (x.read aa).2.2.counts + 1 := by
        rw [hs.2]; exact counts_le_read h1 ab
      have e3 := counts_le_bump h3 ac
      omega

/-- **`Xor`'s and `Mul`'s step and the counts**: as `finish_counts`, the back-solve's `put` keeping
every count. -/
theorem runArith_counts {isXor : Bool} {x x' : Mem T} {r r' : Run} {a b c : Nat}
    (hle : x.CountsLe) (h : runArith isXor x r a b c = .ok (x', r')) :
    x'.CountsLe ∧ x'.counts ≤ x.counts + 3 ∧ r' = { r with pc := r.pc + 1 } := by
  by_cases ha : r.fp + a < maxCells
  swap
  · rw [runArith_oomA _ _ _ _ _ _ (by omega)] at h; cases h
  by_cases hb : r.fp + b < maxCells
  swap
  · rw [runArith_oomB _ _ _ _ _ _ ha (by omega)] at h; cases h
  by_cases hc : r.fp + c < maxCells
  swap
  · rw [runArith_oomC _ _ _ _ _ _ ha hb (by omega)] at h; cases h
  cases isXor
  · by_cases hs : x.isWritten (r.fp + c) = true ∧ x.isWritten (r.fp + a) ≠ x.isWritten (r.fp + b)
    · by_cases hz : x.word (if x.isWritten (r.fp + a) then r.fp + a else r.fp + b) = 0
      · rw [runArith_mul_zero _ _ _ _ _ ha hb hc hs.1 hs.2 hz] at h; cases h
      · rw [runArith_mul_solve _ _ _ _ _ ha hb hc hs.1 hs.2 hz] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i x1 hput
          have hsc := Mem.sameCounts_put hput
          have := finish_counts (hsc.countsLe hle) h
          rw [hsc.2] at this
          exact this
    · rw [runArith_mul _ _ _ _ _ ha hb hc fun hw ↦ by
        by_contra hne; exact hs ⟨hw, hne⟩] at h
      exact finish_counts hle h
  · rw [runArith_xor _ _ _ _ _ ha hb hc] at h
    exact finish_counts hle h

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
