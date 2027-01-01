module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Runtime.TraceExists
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
import ProverAsm.Heavy

/-!
# The run relations follow Kraken's own step

`step1` in our namespaces claims nothing of a state with another FS base than the thread's (`step1At`). A definition that ASSUMES a step would be empty for such
a state. So `StepTo`, `Runs`, `Trail`, `Steps`, `Trace` and `Reaches` are on `_root_.step1`, by name, and here each of them has a next state wherever
Kraken can step, **with no premise on the base**. If one of them is put on the guarded step, its lemma here fails.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-- **Where a step is possible, it leads somewhere**, for every host and every base. -/
theorem exists_stepTo {exe : Executable} {a : MachineState} (h : ∃ Q, _root_.step1 exe a Q) : ∃ b, StepTo exe a b := by
  obtain ⟨Q, hQ⟩ := h
  have key : ∀ E : Effects, E.All Q → ∃ b, ∀ P : MachineState → Prop, E.All P → P b := fun E h ↦ by
    induction E with
    | done b => exact ⟨b, fun _ h ↦ h⟩
    | undefined _ ih => exact (ih (Kraken.NondetSupportingType.from_hash 0) (h _)).imp fun _ hb P hP ↦ hb P (hP _)
    | require_read_access _ _ ih => exact ih () h
    | require_write_access _ _ ih => exact ih () h
    | require_exec_access _ _ ih => exact ih () h
    | _ => exact h.elim
  exact key _ hQ

variable [Host] {a : MachineState}

theorem exists_runs (h : ∃ Q, _root_.step1 Host.exe a Q) : ∃ b, StepTo Host.exe a b ∧ Runs Host.exe a b :=
  (exists_stepTo h).imp fun _ hb ↦ ⟨hb, .step id h hb (.refl _)⟩

theorem exists_trail (h : ∃ Q, _root_.step1 Host.exe a Q) : ∃ b, Trail a [b] b := (exists_stepTo h).imp fun _ hb ↦ ⟨⟨h, hb⟩, rfl⟩

theorem exists_steps (h : ∃ Q, _root_.step1 Host.exe a Q) : ∃ b, StepTo Host.exe a b ∧ Steps a [b] b := (exists_stepTo h).imp fun _ hb ↦ ⟨hb, .inr ⟨h, hb⟩, rfl⟩

theorem exists_reaches (h : ∃ Q, _root_.step1 Host.exe a Q) : ∃ b, StepTo Host.exe a b ∧ Reaches a b :=
  (exists_stepTo h).imp fun _ hb ↦ ⟨hb, .step h hb (.refl _)⟩

/-- A named step of a trace is one that Kraken can do. -/
theorem Trail.can {q st : MachineState} {l : List MachineState} (h : Trail a (q :: l) st) : ∃ Q, _root_.step1 Host.exe a Q := h.1.1

end

#guard_axioms exists_stepTo
#guard_axioms exists_runs
#guard_axioms exists_trail
#guard_axioms exists_steps
#guard_axioms exists_reaches

end ProverX64V3Clmul.DispKit
