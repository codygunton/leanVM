module

public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Segments.SerialInv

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

/-! ## `used` only grows -/

theorem used_le_store {x x' : Mem T} {c : Nat} {v : E} {b : Bool} (h : x.store c v = .ok (b, x')) :
    x.used ≤ x'.used ∧ c < x'.used := by
  rw [store_eq] at h
  split at h
  · cases h
  · cases h
    simp only [Mem.used_setCell, Mem.used_ensure]
    omega

theorem used_le_spreadTo {v : E} : ∀ (ps : List Nat) {todo todo' : List Nat} {x x' : Mem T},
    Mem.spreadTo v ps (todo, x) = .ok (todo', x') → x.used ≤ x'.used
  | [], _, _, _, _, h => by cases h; exact le_refl _
  | p :: ps, todo, todo', x, x', h => by
    rw [Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b x1 hst
      exact (used_le_store hst).1.trans (used_le_spreadTo ps h)

theorem used_le_spreadLoop {v : E} : ∀ (n : Nat) {todo : List Nat} {x x' : Mem T},
    Mem.spreadLoop v n todo x = .ok x' → x.used ≤ x'.used
  | 0, _, _, _, h => by cases h; exact le_refl _
  | n + 1, todo, x, x', h => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Mem.spreadLoop_nil] at h; cases h; exact le_refl _
    · rw [Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i todo1 x1 hst
        exact (show x.used ≤ (x.setLinks q []).used from le_refl _).trans
          ((used_le_spreadTo _ hst).trans (used_le_spreadLoop n h))

/-- `Mem::spread` keeps a covered cell covered. -/
theorem used_le_spread {x x' : Mem T} {c : Nat} {v : E} (h : x.spread c v = .ok x') :
    x.used ≤ x'.used :=
  used_le_spreadLoop _ h

/-- **`put` by its store**: not linked, the store's `Mem`; linked, its `spread`. -/
theorem put_of_store {x x1 : Mem T} {c : Nat} {v : E} {b : Bool} (h : x.store c v = .ok (b, x1)) :
    x.put c v = if b then x1.spread c v else .ok x1 := by
  rw [put_eq, h]

/-- **`Set`'s step**, the cell in range: `put`, then `bump`, the pc one more. -/
theorem runOp_set [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o : Nat) (k : E) (h : r.fp + o < maxCells) :
    runOp plan ks x r (.set o k) =
      (x.put (r.fp + o) k).map fun x' ↦ ((x'.bump (r.fp + o)).2, { r with pc := r.pc + 1 }, ks) := by
  simp only [runOp, cellAt_of_lt h]
  unfold Mem.putCounted
  simp only [bind, Except.bind, pure, Except.pure]
  cases x.put (r.fp + o) k <;> rfl

/-- **`put` fails where its store does.** -/
theorem put_of_store_error {x : Mem T} {c : Nat} {v : E} {e : Fault} (h : x.store c v = .error e) :
    x.put c v = .error e := by
  rw [put_eq, h]

/-- **`Set`'s step fails** where its `put` does, the cell in range. -/
theorem runOp_set_error [GPowTable T] {plan : Plan} {ks : Array KeccakState} {x : Mem T} {r : Run}
    {o : Nat} {k : E} {e : Fault} (h : r.fp + o < maxCells) (hp : x.put (r.fp + o) k = .error e) :
    runOp plan ks x r (.set o k) = .error e := by
  rw [runOp_set plan ks x r o k h, hp]
  rfl

/-- **`Set`'s step succeeds** where its `put` does, the cell in range: the cell bumped. -/
theorem runOp_set_ok [GPowTable T] {plan : Plan} {ks : Array KeccakState} {x x' : Mem T}
    {r : Run} {o : Nat} {k : E} (h : r.fp + o < maxCells) (hp : x.put (r.fp + o) k = .ok x') :
    runOp plan ks x r (.set o k) = .ok ((x'.bump (r.fp + o)).2, { r with pc := r.pc + 1 }, ks) := by
  rw [runOp_set plan ks x r o k h, hp]
  rfl

/-- **`Set`'s step**, the cell out of range: `OutOfMemory`. -/
theorem runOp_set_oom [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o : Nat) (k : E) (h : maxCells ≤ r.fp + o) :
    runOp plan ks x r (.set o k) = .error .outOfMemory := by
  simp only [runOp, cellAt_of_ge h]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
