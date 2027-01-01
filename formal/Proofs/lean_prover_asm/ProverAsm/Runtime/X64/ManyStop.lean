module

public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.Runtime.Pool
import ProverAsm.Heavy

/-!
# The stops of the evaluators for too many threads

`ManyStop T`: `mle_eval_par` and its callees stop if the process has `2 ^ 56` threads or more, as a size that they compute from the count does not fit. Each stop says its cause as a fact of its own state: `TOPOLOGY` holds the
count `T`, and `T` is too large for the size. So no stop with few threads is one of them (`ManyStop.not_few`), whatever overflowed there.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A stop for `T` threads, where `T` is too large**, in the state `st`:

- `capacity`: at `raw_vec::handle_error` with `0` in RDI, which is a capacity overflow: `128` bytes for each thread are `2 ^ 63` bytes or more;
- `division`: at the panic for a division by zero: `32 * T` is `0` modulo `2 ^ 64`. -/
inductive ManyStop [Kraken.Labels] (T : Nat) (st : MachineState) : Prop
  | capacity (at_ : st.pc = Kraken.label! rawVecHandleErrorLabel) (overflow : reg st.data .rdi = 0) (count : TopologyAt T st.data.dmem) (many : 2 ^ 63 ≤ 128 * T)
  | division (at_ : st.pc = Kraken.label! "_RNvNtNtCskADBYZwJmSU_4core9panicking11panic_const23panic_const_div_by_zero") (count : TopologyAt T st.data.dmem) (wraps : 32 * T % 2 ^ 64 = 0)

end

public section

variable [Kraken.Labels] {T : Nat} {st : MachineState}

/-- **The state holds the count.** -/
theorem ManyStop.count (h : ManyStop T st) : TopologyAt T st.data.dmem := by cases h <;> assumption

/-- **With few threads there is no such stop.** -/
theorem ManyStop.not_few (h : ManyStop T st) : ¬ FewThreads T := fun hf ↦ by
  unfold FewThreads at hf
  cases h with
  | capacity _ _ _ many => omega
  | division _ count wraps =>
    obtain ⟨_, _, -, -, -, -, h1⟩ := count
    omega

theorem ManyStop.atStop (h : ManyStop T st) : AtStop st := by
  cases h with
  | capacity at_ => exact ⟨_, by simp [rawVecHandleErrorLabel, stopEntries], at_⟩
  | division at_ => exact ⟨_, by simp [stopEntries], at_⟩

/-- A set that has each stop entry where the threads are not few has these stops. -/
theorem ManyStop.any {P : MachineState → Prop} (h : ¬ FewThreads T → ∀ st, AtStop st → P st) : ∀ st, ManyStop T st → P st := fun st hs ↦ h hs.not_few st hs.atStop

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.ManyStop.not_few
