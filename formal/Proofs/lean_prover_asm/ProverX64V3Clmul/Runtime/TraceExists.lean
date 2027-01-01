module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
import ProverX64V3Clmul.Runtime.SetupStopDef
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# Each state has an execution

**`exists_trace`**: for each host and each state there is an execution (`Trace`) from it. So a premise `Trace t` with a first state excludes nothing. It does not say that the execution is unique, nor that it returns.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- The effects of a step have a result. -/
private theorem all_false {e : Effects} (h : e.All fun _ ↦ False) : False := by
  induction e with
  | undefined _ ih => exact ih (Kraken.NondetSupportingType.from_hash 0) (h _)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h

/-- **There is an execution from each state.** -/
theorem exists_trace [Host] (s : MachineState) : ∃ t, Trace t ∧ t 0 = s := by
  have next : ∀ a : MachineState, ∃ b, ((∃ Q, step1 Host.exe a Q) ∧ StepTo Host.exe a b) ∨ ((¬ ∃ Q, step1 Host.exe a Q) ∧ b = a) := fun a ↦ by
    by_cases h : ∃ Q, step1 Host.exe a Q
    · obtain ⟨Q, hQ⟩ := id h
      exact Classical.byContradiction fun hn ↦ all_false (all_mono (fun b hb ↦ hn ⟨b, .inl ⟨h, hb.2⟩⟩) (all_meet hQ))
    · exact ⟨a, .inr ⟨h, rfl⟩⟩
  choose f hf using next
  exact ⟨fun n ↦ Nat.rec s (fun _ ↦ f) n, fun n ↦ hf _, rfl⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.exists_trace
