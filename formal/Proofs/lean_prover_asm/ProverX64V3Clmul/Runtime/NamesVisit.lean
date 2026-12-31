module

public import ProverX64V3Clmul.Runtime.MetAt
import ProverAsm.Heavy

/-!
# States that are named in their order are visited in this order (x86-64)

**`Names.visits`**: a list `M` names the states of the execution `t` from its place `p` on; then `t` meets the states of each sublist of `M` in their order (`Visits`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64
open scoped List

public section

variable {t : Nat → MachineState} {p k : Nat}

private theorem states_cons (t : Nat → MachineState) (i d : Nat) : states t i (d + 1) = t (i + 1) :: states t (i + 1) d := by simp [states, List.range'_succ]

theorem Visits.weaken {S : List MachineState} (h : Visits t p S k) {p' : Nat} (hp : p' ≤ p) : Visits t p' S k := by
  cases S with
  | nil => exact Nat.le_trans hp h
  | cons q S => exact let ⟨j, h1, h2⟩ := h; ⟨j, Nat.le_trans hp h1, h2⟩

/-- **States that are named in their order are visited in this order.** -/
theorem Names.visits {M S : List MachineState} {d : Nat} (h : Names (t p :: states t p d) M) (hS : S <+ M) : Visits t p S (p + d) := by
  generalize e : t p :: states t p d = T at h
  induction h generalizing p d S with
  | nil => cases e
  | @cons T M q h ih =>
    obtain ⟨e1, e2⟩ := List.cons.inj e
    subst e1
    have rest : ∀ {S}, S <+ M → Visits t p S (p + d) := fun {S} hS ↦ by
      cases d with
      | zero =>
        obtain rfl : T = [] := e2.symm
        cases h
        obtain rfl := List.sublist_nil.1 hS
        exact Nat.le_refl p
      | succ d =>
        rw [states_cons] at e2
        exact (show p + 1 + d = p + (d + 1) by omega) ▸ (ih hS e2).weaken (Nat.le_succ p)
    rcases List.sublist_cons_iff.1 hS with h | ⟨S', rfl, h⟩
    · exact rest h
    · exact ⟨p, Nat.le_refl p, rfl, rest h⟩
  | @again T M q h ih =>
    rcases List.sublist_cons_iff.1 hS with h | ⟨S', rfl, h⟩
    · exact ih h e
    · exact ⟨p, Nat.le_refl p, (List.cons.inj e).1, ih h e⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.Names.visits
