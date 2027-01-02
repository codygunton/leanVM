module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Runtime.TraceBack
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
import ProverAsm.Heavy

/-!
# The run relations follow Kraken's own step

`step1` in our namespaces claims nothing of a state with another FS base than the thread's. A definition that ASSUMES a step would be empty for such
a state. So `StepTo`, `Runs`, `Trail`, `Steps`, `Trace` and `Reaches` are on `Host.step`, which has no guard, and here each of them has a next state wherever
the host can step, **with no premise on the base**. If one of them is put on the guarded step, its lemma here fails. `hlv`: each call of the library has an answer.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host] (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t)
include hlv

/-- **Where a step is possible, it leads somewhere**, for every host and every base. -/
theorem exists_stepTo {exe : Executable} {a : MachineState} (h : ∃ Q, Host.stepOn exe a Q) : ∃ b, StepTo exe a b := by
  obtain ⟨Q, hQ⟩ := h
  have key : ∀ E : Effects, E.All Q → ∃ b, ∀ P : MachineState → Prop, E.All P → P b := fun E h ↦ by
    induction E with
    | done b => exact ⟨b, fun _ h ↦ h⟩
    | undefined _ ih => exact (ih (Kraken.NondetSupportingType.from_hash 0) (h _)).imp fun _ hb P hP ↦ hb P (hP _)
    | require_read_access _ _ ih => exact ih () h
    | require_write_access _ _ ih => exact ih () h
    | require_exec_access _ _ ih => exact ih () h
    | _ => exact h.elim
  rcases hQ with ⟨hl, _⟩ | ⟨hl, hQ⟩
  · exact (hlv a hl).imp fun b hb P hP ↦ (hP.resolve_right fun h ↦ h.1 hl).2 b hb
  · exact (key _ hQ).imp fun _ hb P hP ↦ hb P (hP.resolve_left fun h ↦ hl h.1).2

variable {a : MachineState}

theorem exists_runs (h : ∃ Q, Host.step a Q) : ∃ b, StepTo Host.exe a b ∧ Runs Host.exe a b :=
  (exists_stepTo hlv h).imp fun _ hb ↦ ⟨hb, .step id h hb (.refl _)⟩

theorem exists_trail (h : ∃ Q, Host.step a Q) : ∃ b, Trail a [b] b := (exists_stepTo hlv h).imp fun _ hb ↦ ⟨⟨h, hb⟩, rfl⟩

theorem exists_steps (h : ∃ Q, Host.step a Q) : ∃ b, StepTo Host.exe a b ∧ Steps a [b] b := (exists_stepTo hlv h).imp fun _ hb ↦ ⟨hb, .inr ⟨h, hb⟩, rfl⟩

theorem exists_reaches (h : ∃ Q, Host.step a Q) : ∃ b, StepTo Host.exe a b ∧ Reaches a b :=
  (exists_stepTo hlv h).imp fun _ hb ↦ ⟨hb, .step h hb (.refl _)⟩

omit hlv in
/-- A named step of a trace is one that Kraken can do. -/
theorem Trail.can {q st : MachineState} {l : List MachineState} (h : Trail a (q :: l) st) : ∃ Q, Host.step a Q := h.1.1

end

#guard_axioms exists_stepTo
#guard_axioms exists_runs
#guard_axioms exists_trail
#guard_axioms exists_steps
#guard_axioms exists_reaches

end ProverX64V3Clmul.DispKit
