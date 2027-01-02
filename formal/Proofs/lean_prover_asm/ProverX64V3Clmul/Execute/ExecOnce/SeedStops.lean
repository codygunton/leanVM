module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# The stops of `execute_once` before the interpreter (x86-64)

`AllocAbort` is an allocation failure that ends the process: `handle_error` with RDI `0`, a capacity overflow, is none.

- `allocFailure_abort`: a state at the entry of an allocation failure that is no capacity overflow. `other_entry`: a stop entry with an address of its own is none.
- **`abort_stops`**: a walk for each stop set with the setups' stops, whose dispatches stop only at a failed allocation, ends at a failed allocation or at a stop inside a setup.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn setupStops_abort setupStops_tied eventually_tied)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **Which allocation failures are failed allocations**: all but a capacity overflow, `handle_error` with RDI `0`. The cause of the failure (`Host.refuses`) is not in the place alone. -/
theorem allocFailure_abort [Host] {st : MachineState} (h : AtAllocFailure st)
    (h0 : st.pc = Kraken.label! rawVecHandleErrorLabel → reg st.data .rdi ≠ 0) : AtAllocFailure st ∧ AbortStop st := by
  refine ⟨h, ?_⟩
  obtain ⟨l, hl, hpc⟩ := h
  simp only [ProverAsm.Statement.allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact .inl ⟨_, by simp [abortEntries], hpc⟩
  · exact .inl ⟨_, by simp [abortEntries], hpc⟩
  · exact .inl ⟨_, by simp [abortEntries], hpc⟩
  · exact .inr ⟨hpc, h0 hpc⟩

/-- **A stop at the entry `e` is no allocation failure**, where `e` is at none of the allocation failures' addresses: `process::abort` after a failed `pthread_create`, or a
panic's entry. -/
theorem other_entry [Kraken.Labels] {e : Label} (hne : ∀ l ∈ ProverAsm.Statement.allocFailureEntries, Kraken.label! e ≠ Kraken.label! l) {st : MachineState}
    (hpc : st.pc = Kraken.label! e) : ¬ AtAllocFailure st := fun ⟨l, hl, h⟩ ↦ hne l hl (hpc.symm.trans h)

/-- **The stops of a walk from `s0` whose dispatches stop only at a failed allocation**: a failed allocation, or a stop inside a setup. No capacity overflow of the walk's own
allocations is among them. `h`: the walk, for each stop set with these. -/
theorem abort_stops [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 : MachineState} {Q : MachineState → Prop}
    (h : ∀ Stp : MachineState → Prop, SetupStops Stp rt tb off → (∀ st, AllocAbort st → Stp st) → Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ Q st) s0) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∨ AllocAbort st ∨ SetupStopIn rt tb off s0 st) s0 :=
  have j := setupStops_abort (rt := rt) (tb := tb) (off := off) (s0 := s0) (G := fun st ↦ AllocAbort st ∨ SetupStopIn rt tb off s0 st) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
  eventually_tied ((h _ j j.alloc).mono fun _ h ↦ h.symm)

end

#guard_axioms other_entry
#guard_axioms allocFailure_abort
#guard_axioms abort_stops

end ProverX64V3Clmul.Execute.ExecOnce
