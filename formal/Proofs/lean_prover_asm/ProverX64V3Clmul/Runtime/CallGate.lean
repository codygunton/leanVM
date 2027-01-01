module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
import ProverAsm.Heavy

/-!
# A call that may fail, in a walk with any ends (x86-64)

`CallGate E l e C S` is what a walk with the ends `E` takes for a call of `l` that returns to `e`: the walk goes on after the call, or the call returned with `C` and the run is at a stop in `S`. The gate gives an end in `E` from the
call itself, with all that follows the call. So a failed call is not used as "it returns, or it is at an end".

- `gate_of_callback`: for any `E`, from what leads each stop in `S` to `E`, where a possible run to the stop made the call and it returned with `C`;
- **`gate_of_trace`**: for one given execution `t` and `E := Later t p G`. **`CallAt t p k l e C`**: at places `i < j < k` of `t`, from `p` on, are the call, its return with `C`, and the stop. The three places are of this execution. Another
  execution that comes to the same stop does not count, and neither does a call that `t` makes after the stop.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

variable [Host]

/-- **The gate of a call of `l` that returns to `e`**, which may fail with `C`, and then the run comes to a stop in `S`. -/
def CallGate (E : MachineState → Prop) (l : Label) (e : Int64) (C : MachineData → Prop) (S : MachineState → Prop) : Prop :=
  ∀ ⦃c : MachineState⦄ ⦃P : MachineState → Prop⦄, c.pc = Kraken.label! l → retOf c.data = e → Eventually (step1 Host.exe) P c →
    (∀ r, P r → Eventually (step1 Host.exe) E r ∨
      (r.pc = e ∧ rspOf r.data = rspOf c.data + 8#64 ∧ Eventually (step1 Host.exe) (fun st ↦ (C r.data ∧ S st) ∨ Eventually (step1 Host.exe) E st) r)) →
    Eventually (step1 Host.exe) E c

/-- **In the execution `t`, before the place `k`: a call of `l` that returns to `e`, at `i`, and its return with `C`, at `j`**, with `p ≤ i < j < k`. -/
def CallAt (t : Nat → MachineState) (p k : Nat) (l : Label) (e : Int64) (C : MachineData → Prop) : Prop :=
  ∃ i j, p ≤ i ∧ i < j ∧ j < k ∧ (t i).pc = Kraken.label! l ∧ retOf (t i).data = e ∧ (t j).pc = e ∧ rspOf (t j).data = rspOf (t i).data + 8#64 ∧ C (t j).data

end

public section

variable [Host] {E S : MachineState → Prop} {l : Label} {e : Int64} {C : MachineData → Prop} {t : Nat → MachineState} {p : Nat} {G : Nat → Prop}

theorem gate_of_callback (h : ∀ st, S st → ∀ c r, ¬ E c → c.pc = Kraken.label! l → retOf c.data = e → r.pc = e → rspOf r.data = rspOf c.data + 8#64 → C r.data → Runs Host.exe c r → Runs Host.exe r st →
    Eventually (step1 Host.exe) E st) : CallGate E l e C S := fun c P hc he hP hr ↦ by
  by_cases hE : E c
  · exact .done _ hE
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) hP).bind fun r ⟨h1, h2⟩ ↦ ?_
  rcases hr r h1 with h3 | ⟨h3, h4, h5⟩
  · exact h3
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h5).bind fun st ⟨h6, h7⟩ ↦ ?_
  exact h6.elim (fun h6 ↦ h st h6.2 c r hE hc he h3 h4 h6.1 h2 h7) id

/-- **The gate in one given execution**: `hS`: a stop is not at the call's return address. `hG`: a stop with the call and its return before it is a `G` place. -/
theorem gate_of_trace (ht : Trace t) (hb : (t 0).data.fsBase = Host.tp) (hS : ∀ st, S st → st.pc ≠ e) (hG : ∀ k, p ≤ k → S (t k) → CallAt t p k l e C → G k) : CallGate (Later t p G) l e C S := fun c P hc he hP hr ↦ by
  refine .done _ fun i hi hic ↦ ?_
  have more : ∀ {r : MachineState} {j : Nat}, i ≤ j → t j = r → Eventually (step1 Host.exe) (Later t p G) r → ∃ k, i ≤ k ∧ G k := fun hj hjr h ↦ by
    obtain ⟨k, h1, h2⟩ := later_of_eventually ht hb h _ (Nat.le_trans hi hj) hjr
    exact ⟨k, Nat.le_trans hj h1, h2⟩
  obtain ⟨j, hj, h1⟩ := hP.along_trace ht hb hic
  rcases hr _ h1 with h | ⟨h2, h3, h4⟩
  · exact more hj rfl h
  obtain ⟨k, hk, h5⟩ := h4.along_trace ht hb rfl
  rcases h5 with ⟨h5, h6⟩ | h
  swap
  · exact more (Nat.le_trans hj hk) rfl h
  have hij : i ≠ j := fun e ↦ by
    subst e
    rw [hic] at h3
    have := congrArg BitVec.toNat h3
    bv_omega
  have hjk : j ≠ k := fun e' ↦ hS _ h6 (e' ▸ h2)
  have hik : i ≤ k := Nat.le_trans hj hk
  exact ⟨k, hik, hG k (Nat.le_trans hi hik) h6 ⟨i, j, hi, Nat.lt_of_le_of_ne hj hij, Nat.lt_of_le_of_ne hk hjk, hic ▸ hc, hic ▸ he, h2, hic ▸ h3, h5⟩⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.gate_of_callback
#guard_axioms ProverX64V3Clmul.DispKit.gate_of_trace
