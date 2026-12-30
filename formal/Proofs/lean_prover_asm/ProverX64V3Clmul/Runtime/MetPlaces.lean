module

public import ProverX64V3Clmul.Runtime.MetAt
import ProverAsm.Heavy

/-!
# From the named states of an execution to their places (x86-64)

`Met t P n` gives `P` of a list of the states `t 0`, .., `t n`. **`Met.places`**: each list of states that this list has in its order stands at places of `t` in the same order, up to `n` (`Visits`). Two names that follow each other can have one place.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64
open scoped List

public section

/-- An earlier start. -/
theorem Visits.from_le {t : Nat → MachineState} {S : List MachineState} {i j k : Nat} (h : Visits t j S k) (hi : i ≤ j) : Visits t i S k := by
  cases S with
  | nil => exact Nat.le_trans hi h
  | cons q S => obtain ⟨d, h1, h2⟩ := h; exact ⟨d, Nat.le_trans hi h1, h2⟩

private theorem names_places {t : Nat → MachineState} {Z M : List MachineState} (h : Names Z M) :
    ∀ {i d : Nat} {S : List MachineState}, Z = (List.range' i (d + 1)).map t → S <+ M → Visits t i S (i + d) := by
  induction h with
  | nil => intro i d S e; simp [List.range'_succ] at e
  | @cons T M q h ih =>
    intro i d S e hS
    rw [List.range'_succ, List.map_cons] at e
    obtain ⟨rfl, eT⟩ := List.cons.inj e
    have rest : ∀ {S : List MachineState}, S <+ M → Visits t i S (i + d) := fun {S} hS ↦ by
      cases d with
      | zero =>
        obtain rfl : T = [] := by simpa using eT
        cases h
        obtain rfl := List.sublist_nil.1 hS
        exact Nat.le_refl i
      | succ d => rw [show i + (d + 1) = i + 1 + d by omega]; exact (ih eT hS).from_le (Nat.le_succ i)
    cases hS with
    | cons _ hS => exact rest hS
    | cons_cons _ hS => exact ⟨i, Nat.le_refl i, rfl, rest hS⟩
  | again _ ih =>
    intro i d S e hS
    cases hS with
    | cons _ hS => exact ih e hS
    | cons_cons _ hS =>
      have hq := e
      rw [List.range'_succ, List.map_cons] at hq
      exact ⟨i, Nat.le_refl i, (List.cons.inj hq).1.symm, ih e hS⟩

/-- **The states that `P` can name stand at places of `t` in their order.** -/
theorem Met.places [Host] {t : Nat → MachineState} {P : List MachineState → Prop} {n : Nat} (h : Met t P n) : ∃ L, P L ∧ ∀ S, S <+ L → Visits t 0 S n := by
  obtain ⟨-, L, h1, h2⟩ := h
  refine ⟨L, h2, fun S hS ↦ ?_⟩
  have h := names_places (i := 0) (d := n) h1 (by rw [List.range'_succ, List.map_cons]; rfl) hS
  rwa [Nat.zero_add] at h

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.Met.places
