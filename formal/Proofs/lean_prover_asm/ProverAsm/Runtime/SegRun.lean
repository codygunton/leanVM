module

public import Bridge.ProverAsm.Statement.Runtime.Pool
import ProverAsm.Heavy

/-!
# A segment that does not use the runtime's memory, as a segment of the pool's machine

A segment of the pool's machine has instructions and calls of `memcpy`, `memmove`, `memset` and `bcmp` (`RunStepIn`).
`step0In` also has a call of `calloc`, and `SegStepIn` one of `Once::call`. Each of these two calls starts from a state
of the runtime that satisfies `Runtime.pre`. So a run at a runtime where `pre` is false has none of them, and it is a
run of the machine (`step0In_run`, `segStepIn_run`). A call of a memory function does not read `pre`, only the budget.

Thus a theorem that is proved for each `pre` gives the machine's form, with no premise on the code. No fact on the
address of `calloc` is necessary.

`runStepIn_seg` is the other direction: a step of the machine is a step under `SegStepIn`, at each `pre`. So a theorem
for each step relation that has the machine's steps has both forms.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Kraken.Labels] {exe : Executable} {rt : Runtime} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop}
  {st : MachineState} {P : MachineState → Prop}

/-- A call of a memory function reads only the budget of the runtime. -/
theorem memCallIn_pre (h : MemCallIn { rt with pre := pr } Rd Wr st P) : MemCallIn rt Rd Wr st P := h

/-- **A step of a claim's code with no call of `calloc` is a step of the machine.** -/
theorem step0In_run (h : step0In exe { rt with pre := fun _ ↦ False } Rd Wr st P) : RunStepIn exe rt Rd Wr st P := by
  rcases h with h | h | ⟨_, _, ⟨_, hσ⟩, _⟩
  · exact .inl h
  · exact .inr (memCallIn_pre h)
  · exact (show False from hσ).elim

/-- **A step of a segment with no call that uses the runtime's memory is a step of the machine.** -/
theorem segStepIn_run (h : SegStepIn exe { rt with pre := fun _ ↦ False } Rd Wr st P) :
    RunStepIn exe rt Rd Wr st P := by
  rcases h with h | ⟨_, _, _, _, _, _, _, ⟨hσ, _⟩, _⟩
  · exact step0In_run h
  · exact (show False from hσ).elim

/-- A step of the machine is a step of a segment, at each `pre`. -/
theorem runStepIn_seg (h : RunStepIn exe rt Rd Wr st P) : SegStepIn exe { rt with pre := pr } Rd Wr st P := by
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))

end

#guard_axioms step0In_run
#guard_axioms segStepIn_run
#guard_axioms runStepIn_seg

end ProverAsm.Runtime
