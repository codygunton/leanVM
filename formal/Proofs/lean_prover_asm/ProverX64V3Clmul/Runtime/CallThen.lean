module

public import ProverX64V3Clmul.Runtime.Trace
import ProverAsm.Heavy

/-!
# A call in one given execution, that may never return

An `Eventually` contract says that a call returns. A call of the system can block, and then this is false. Here the contract is of one given execution `t`, and says what holds IF the call returns.

- `BackFrom c r`: `r` is a return of the call that was entered with `c`: at its return address, with RSP 8 above;
- **`CallThen t st P`**: each time `t` is at the call `st`, it comes later to a state with `P`, or no later place is a return of this call. With `P` for "returned, with the postcondition" it says nothing of whether the call returns;
- **`Eventually.callThen`**: an `Eventually` contract gives it, for every execution. `CallThen.returned`: with it the second case is excluded;
- **`call_later`**: a call with such a contract, in a walk with the ends `Later`: with what follows its return, and an end for a call that does not return.

**Not said**: that the FIRST return has the postcondition. An `Eventually` contract says it of some return. Nor why a call does not return.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

/-- **`r` is a return of the call entered with `c`.** -/
def BackFrom (c : MachineData) (r : MachineState) : Prop := r.pc = retOf c ∧ rspOf r.data = rspOf c + 8#64

/-- **At each place at which `t` is in `st`, a call: `t` comes to a later place with `P`, or no later place is a return of this call.** -/
def CallThen (t : Nat → MachineState) (st : MachineState) (P : MachineState → Prop) : Prop :=
  ∀ i, t i = st → (∃ j, i < j ∧ P (t j)) ∨ ∀ j, i < j → ¬ BackFrom st.data (t j)

end

public section

variable [Host] {t : Nat → MachineState} {p : Nat} {G : Nat → Prop} {st : MachineState} {P : MachineState → Prop}

/-- **A contract by which the call returns gives the one for a given execution.** -/
theorem _root_.NativeRustcX64.Eventually.callThen (h : Eventually (step1 Host.exe) P st) (ht : Trace t) (hb0 : (t 0).data.fsBase = Host.tp) (hP : ∀ r, P r → BackFrom st.data r) : CallThen t st P := fun i hi ↦ by
  obtain ⟨j, h1, h2⟩ := h.along_trace ht hb0 hi
  refine .inl ⟨j, Nat.lt_of_le_of_ne h1 fun h ↦ ?_, h2⟩
  have h3 := (hP _ h2).2
  rw [← h, hi] at h3
  bv_omega

/-- **A call that may block, in a walk of one given execution.** `hc`: what follows its return. `hb`: the end for a call with no return. -/
theorem call_later (ht : Trace t) (hb0 : (t 0).data.fsBase = Host.tp) (h : CallThen t st P) (hc : ∀ r, P r → Eventually (step1 Host.exe) (Later t p G) r) (hb : ∀ i, p ≤ i → t i = st → (∀ j, i < j → ¬ BackFrom st.data (t j)) → G i) : Later t p G st := fun i hp hi ↦
  (h i hi).elim (fun ⟨j, h1, h2⟩ ↦ let ⟨k, h3, h4⟩ := later_of_eventually ht hb0 (hc _ h2) j (Nat.le_trans hp (Nat.le_of_lt h1)) rfl; ⟨k, Nat.le_trans (Nat.le_of_lt h1) h3, h4⟩)
    fun h ↦ ⟨i, Nat.le_refl _, hb i hp hi h⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms NativeRustcX64.Eventually.callThen
#guard_axioms ProverX64V3Clmul.DispKit.call_later
