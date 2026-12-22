module

public import ProverAsm.Model.Execute.Model

/-!
# The model's `Set` step

`runOp`'s `Op::Set { o, k }` (`ProverAsm.Model.Execute.Model`) in the order the handler takes its
checks: the cell `a = fp + o` against `MAX_CELLS` (`cellAt_of_lt`, `cellAt_of_ge`), the store's
conflict (`store_conflict`) or write (`store_ok`), then the spread of a linked cell and the bump
(`runOp_set`, `runOp_set_oom`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute

@[expose] public section

variable {T : Type}

/-- **The cell in range**: `a = b + o` below `MAX_CELLS`. -/
theorem cellAt_of_lt {b o : Nat} (h : b + o < maxCells) : cellAt b o = .ok (b + o) := by
  unfold cellAt runAt
  split
  · rfl
  · omega

/-- **The cell out of range**: `ExecError::new(OutOfMemory)`. -/
theorem cellAt_of_ge {b o : Nat} (h : maxCells ≤ b + o) : cellAt b o = .error .outOfMemory := by
  unfold cellAt runAt
  split
  · omega
  · rfl

/-- **A conflict**: the covered cell written with another word. -/
theorem store_conflict (x : Mem T) (a : Nat) (k : E)
    (h : ((x.ensure a).cells a).state = .written ∧ ((x.ensure a).cells a).word ≠ k) :
    x.store a k = .error (.conflict a ((x.ensure a).word a) k) := by
  simp only [Mem.store]
  split
  · rfl
  · contradiction

/-- **The store**: the covered cell written with `k`, whether it was linked. -/
theorem store_ok (x : Mem T) (a : Nat) (k : E)
    (h : ¬ (((x.ensure a).cells a).state = .written ∧ ((x.ensure a).cells a).word ≠ k)) :
    x.store a k = .ok (((x.ensure a).cells a).state == .linked,
      (x.ensure a).setCell a { (x.ensure a).cells a with word := k, state := .written }) := by
  simp only [Mem.store]
  split
  · contradiction
  · rfl

/-- **`Set`'s step**, the cell in range: `put`, then `bump`, the pc one more. -/
theorem runOp_set [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o : Nat) (k : E) (h : r.fp + o < maxCells) :
    runOp plan ks x r (.set o k) =
      (x.put (r.fp + o) k).map fun x' ↦ ((x'.bump (r.fp + o)).2, { r with pc := r.pc + 1 }, ks) := by
  simp only [runOp, cellAt_of_lt h]
  unfold Mem.putCounted
  simp only [bind, Except.bind, pure, Except.pure]
  cases x.put (r.fp + o) k <;> rfl

/-- **`Set`'s step**, the cell out of range: `OutOfMemory`. -/
theorem runOp_set_oom [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o : Nat) (k : E) (h : maxCells ≤ r.fp + o) :
    runOp plan ks x r (.set o k) = .error .outOfMemory := by
  simp only [runOp, cellAt_of_ge h]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
