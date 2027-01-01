module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# The stops of `execute_once` before the interpreter (x86-64)

`AllocAbort` is an allocation failure that ends the process: `handle_error` with RDI `0`, a capacity overflow, is none.

- `allocFailure_abort`, **`coldStopIn_split`**: a stop of the pool's setup (`ColdStopIn`) is a failed allocation, a capacity overflow, or a stop of a setup at no allocation
  failure's entry. `other_entry`: a stop entry with an address of its own is none.
- **`seed_stops`**: a walk for each stop set with the setup's and the dispatches' stops ends, in the run from its first state, at one of these or at `resume_unwind`.
- **`abort_stops`**: the same where the dispatches stop only at a failed allocation: a failed allocation, or a stop inside a setup.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn ColdStopIn setupStops_abort setupStops_tied eventually_tied)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **Which allocation failures are failed allocations**: all but a capacity overflow, `handle_error` with RDI `0`. -/
theorem allocFailure_abort [Kraken.Labels] {st : MachineState} (h : AtAllocFailure st)
    (h0 : st.pc = Kraken.label! rawVecHandleErrorLabel → reg st.data .rdi ≠ 0) : AllocAbort st := by
  refine ⟨h, ?_⟩
  obtain ⟨l, hl, hpc⟩ := h
  simp only [ProverAsm.Statement.allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact .inl ⟨_, by simp [abortEntries], hpc⟩
  · exact .inl ⟨_, by simp [abortEntries], hpc⟩
  · exact .inl ⟨_, by simp [abortEntries], hpc⟩
  · exact .inr ⟨hpc, h0 hpc⟩

/-- **The stops of the pool's setup in a run from `s0`**: a failed allocation; a capacity overflow; or a stop inside a setup at no allocation failure's entry. -/
theorem coldStopIn_split [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 st : MachineState} (h : ColdStopIn rt tb off s0 st) :
    AllocAbort st ∨ (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 0) ∨ (SetupStopIn rt tb off s0 st ∧ ¬ AtAllocFailure st) := by
  by_cases ha : AtAllocFailure st
  · by_cases h0 : st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 0
    · exact .inr (.inl h0)
    · exact .inl (allocFailure_abort ha fun hpc hr ↦ h0 ⟨hpc, hr⟩)
  · exact .inr (.inr ⟨h.resolve_left fun h ↦ ha h.1, ha⟩)

/-- **A stop at the entry `e` is no allocation failure**, where `e` is at none of the allocation failures' addresses: `process::abort` after a failed `pthread_create`, or a
panic's entry. -/
theorem other_entry [Kraken.Labels] {e : Label} (hne : ∀ l ∈ ProverAsm.Statement.allocFailureEntries, Kraken.label! e ≠ Kraken.label! l) {st : MachineState}
    (hpc : st.pc = Kraken.label! e) : ¬ AtAllocFailure st := fun ⟨l, hl, h⟩ ↦ hne l hl (hpc.symm.trans h)

/-- **The stops of a walk from `s0` with the pool's setup and dispatches**: a failed allocation; `resume_unwind`; a capacity overflow; or a stop inside a setup at no
allocation failure's entry. `h`: the walk, for each stop set with those of the setups and of the dispatches. -/
theorem seed_stops [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 : MachineState} {Q : MachineState → Prop}
    (h : ∀ Stp : MachineState → Prop, SetupStops Stp rt tb off → (∀ st, JoinStop st → Stp st) → Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ Q st) s0) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∨ AllocAbort st ∨ st.pc = Kraken.label! resumeUnwindLabel ∨
      (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 0) ∨ (SetupStopIn rt tb off s0 st ∧ ¬ AtAllocFailure st)) s0 := by
  have cold (st : MachineState) (h : ColdStopIn rt tb off s0 st) : AllocAbort st ∨ st.pc = Kraken.label! resumeUnwindLabel ∨
      (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 0) ∨ (SetupStopIn rt tb off s0 st ∧ ¬ AtAllocFailure st) :=
    (coldStopIn_split h).imp_right .inr
  refine eventually_tied ((h _ (setupStops_tied cold) fun st hj ↦ ?_).mono fun _ h ↦ h.symm)
  exact (Classical.em (Runs Host.exe s0 st)).imp_left fun hr ↦ hj.elim (fun ha ↦ cold st (.inl ⟨ha, hr⟩)) fun hu ↦ .inr (.inl hu)

/-- **The stops of a walk from `s0` whose dispatches stop only at a failed allocation**: a failed allocation, or a stop inside a setup. No capacity overflow of the walk's own
allocations is among them. `h`: the walk, for each stop set with these. -/
theorem abort_stops [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 : MachineState} {Q : MachineState → Prop}
    (h : ∀ Stp : MachineState → Prop, SetupStops Stp rt tb off → (∀ st, AllocAbort st → Stp st) → Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ Q st) s0) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∨ AllocAbort st ∨ SetupStopIn rt tb off s0 st) s0 :=
  have j := setupStops_abort (rt := rt) (tb := tb) (off := off) (s0 := s0) (G := fun st ↦ AllocAbort st ∨ SetupStopIn rt tb off s0 st) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
  eventually_tied ((h _ j j.alloc).mono fun _ h ↦ h.symm)

end

#guard_axioms seed_stops
#guard_axioms other_entry
#guard_axioms coldStopIn_split
#guard_axioms allocFailure_abort
#guard_axioms abort_stops

end ProverX64V3Clmul.Execute.ExecOnce
