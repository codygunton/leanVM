module

public import ProverX64V3Clmul.Runtime.OnPath

/-!
# One given execution, and what stands at which place in it

`Trace t`: `t` is one modeled execution, a state for each number of steps. From each state that can step, the next is one of its next states; a state that can not step stays.

- `Eventually.along_trace`: from `t i` with `Eventually P`, there is a `j ≥ i` with `P (t j)`;
- **`Later t p G`**: a set of states that is made from the execution: each time `i ≥ p` at which the execution is in the state is followed by a time `k ≥ i` with `G k`. `G` speaks of places, so it can say that a call, its return and a stop stand in this order in
  this execution. As a set of states `Later` can be an end of every walk;
- **`later_of_eventually`**: `Later` after a run. A walk with `Later` as an end has to use a callee so: with what follows its return. "It returns, or it is at an end" loses the order, since another branch of the callee can come
  to a state that this execution met before the call.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

variable [Host]

/-- **One modeled execution.** -/
def Trace (t : Nat → MachineState) : Prop :=
  ∀ n, ((∃ Q, step1 Host.exe (t n) Q) ∧ StepTo Host.exe (t n) (t (n + 1))) ∨ ((¬ ∃ Q, step1 Host.exe (t n) Q) ∧ t (n + 1) = t n)

/-- **Each time from `p` on at which the execution is in `st` is followed by a time with `G`.** -/
def Later (t : Nat → MachineState) (p : Nat) (G : Nat → Prop) (st : MachineState) : Prop := ∀ i, p ≤ i → t i = st → ∃ k, i ≤ k ∧ G k

end

public section

variable [Host] {P : MachineState → Prop} {t : Nat → MachineState} {p i : Nat} {G : Nat → Prop} {s : MachineState}

/-- **An execution comes to what each run comes to.** -/
theorem _root_.NativeRustcX64.Eventually.along_trace (h : Eventually (step1 Host.exe) P s) (ht : Trace t) (hi : t i = s) : ∃ j, i ≤ j ∧ P (t j) := by
  induction h generalizing i with
  | done s h => exact ⟨i, Nat.le_refl _, hi ▸ h⟩
  | step s mid hs _ ih =>
    subst hi
    obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs⟩
    obtain ⟨j, h1, h2⟩ := ih _ (h mid hs) rfl
    exact ⟨j, Nat.le_of_succ_le h1, h2⟩

/-- `Later` after a run. -/
theorem later_of_eventually (ht : Trace t) (h : Eventually (step1 Host.exe) (Later t p G) s) : Later t p G s := fun i hp hi ↦ by
  obtain ⟨j, h1, h2⟩ := h.along_trace ht hi
  obtain ⟨k, h3, h4⟩ := h2 j (Nat.le_trans hp h1) rfl
  exact ⟨k, Nat.le_trans h1 h3, h4⟩

omit [Host] in
/-- **An execution from `t p` has a place with `G`.** -/
theorem Later.place (h : Later t p G (t p)) : ∃ k, p ≤ k ∧ G k := h p (Nat.le_refl _) rfl

end

end ProverX64V3Clmul.DispKit

#guard_axioms NativeRustcX64.Eventually.along_trace
#guard_axioms ProverX64V3Clmul.DispKit.later_of_eventually
