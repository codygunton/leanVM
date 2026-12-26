module

public import ProverAsm.Runtime.LibcWitness.Setup
public import ProverAsm.Runtime.LibcWitness.SetupJoint

/-!
# `POOL`'s setup returns with two threads

`setup_returns`: from the concrete entry `mJ true`, which meets the contract's precondition (`pool_pre`), the setup returns, with no stop,
in a state that meets its post for `T = 2`. After it `COUNTER` is `2`, the late worker's record is live and its words are fresh, and the
runtime owns none of the threads' memory.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.SetupRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open SetupJoint (σJ mJ word wordB pool_pre)

theorem counter_one : WordAt (mJ true).dmem (addrOf threadCounterLabel) 8 1 := by
  rw [host_counter]
  exact word true (A := 0x9200) (by decide +kernel)

/-- **`POOL`'s setup returns with two threads**, with no stop: from `mJ true`, which meets the contract's precondition, it reaches its return
address with the contract's post for `T = 2`. There `COUNTER` is `2`, and the runtime owns none of the threads' memory (`WorkerMem`). -/
theorem setup_returns : PoolInitPre (wrt 64) 64 (BitVec.ofNat 64 tlsBase) 0 σJ 2 (mJ true) ∧
    WordAt (mJ true).dmem (addrOf threadCounterLabel) 8 1 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf (mJ true) ∧ rspOf st.data = rspOf (mJ true) + 8#64 ∧
      WordAt st.data.dmem (addrOf threadCounterLabel) 8 2 ∧
      ∃ σ' p wp, PoolPost (wrt 64) 64 0 σJ 2 (mJ true) st.data σ' p wp ∧
        ∀ q, WorkerMem σ' wp 2 σ'.tls st.data.dmem q → ¬ σ'.own q) ⟨mJ true, Kraken.label! poolInitLabel⟩ := by
  obtain ⟨_, hp⟩ := host_libc
  refine ⟨pool_pre, counter_one, (pool2_returns hp pool_pre (wordB true (A := 0x8000) (by decide +kernel))
    (word true (A := 0x10000000) (v := 0x10000070) (by decide +kernel)) (by decide) (by decide)).mono
      fun st ⟨h1, h2, ⟨σ', p, wp, h3, h4⟩, h5⟩ => ⟨h1, h2, ?_, σ', p, wp, h3, h4⟩⟩
  have := h5 1 (by rw [← host_counter]; exact counter_one)
  rwa [host_counter]

/-- One step of a program that does not fail has a next state. -/
theorem step_state {e : Executable} {st : MachineState} {Q : MachineState → Prop} (h : step1 e st Q) : ∃ st', Q st' := by
  unfold step1 at h
  generalize Executable.step e st .done = E at h
  induction E with
  | done a => exact ⟨a, h⟩
  | @undefined α i ret ih => exact ih (i.from_hash 0) (h _)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- A run that must reach `Q` reaches a state of it. -/
theorem reached {e : Executable} {st : MachineState} {Q : MachineState → Prop} (h : Eventually (step1 e) Q st) : ∃ st', Q st' := by
  induction h with
  | done s hs => exact ⟨s, hs⟩
  | step s Q' hs _ ih =>
    obtain ⟨s', hs'⟩ := step_state hs
    exact ih s' hs'

/-- **The contract's post for two threads holds of a real end**: some memory `m'` that the setup leaves from `mJ true` meets it, with `COUNTER`
at `2`. -/
theorem setup_end : ∃ (m' : MachineData) (σ' : RtState) (p wp : BitVec 64), WordAt m'.dmem (addrOf threadCounterLabel) 8 2 ∧
    PoolPost (wrt 64) 64 0 σJ 2 (mJ true) m' σ' p wp ∧ ∀ q, WorkerMem σ' wp 2 σ'.tls m'.dmem q → ¬ σ'.own q := by
  obtain ⟨st, -, -, h1, σ', p, wp, h2, h3⟩ := reached setup_returns.2.2
  exact ⟨st.data, σ', p, wp, h1, h2, h3⟩

#guard_axioms setup_returns
#guard_axioms setup_end
#guard_axioms topologyInit_spec
#guard_axioms poolInit_spec

end ProverAsm.Runtime.LibcWitness.SetupRun

end
