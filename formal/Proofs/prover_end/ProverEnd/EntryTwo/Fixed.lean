import ProverEnd.CompletenessTarget
import ProverAsm.Witness.SmallInput
import ProverAsm.Heavy

/-!
# C11.09 · A run whose bytes the row speaks of

`FixedBytesAtCoreReturn` speaks of values alone: of an input, its program and the run that `execute_with` returns. **`fixed_premises`**: its premises hold together for an input whose run has one step, at a rate that is taken, with a reference witness. The chunk sizes and the counts of threads and lanes are free there; here they are 1, 2 and 1. No memory of the machine and no thread is in the text.
-/

namespace Deployment.C11.Target

open LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement ProverAsm.Model ProverAsm.Model.End ProverAsm.Contract.Prove
open ProverX64V3Clmul.Shim (StartProgram)
open ProverAsm.Witness.SmallInput

/-- **The premises of `FixedBytesAtCoreReturn` hold together**, on a run with a step, that of `sInput`. -/
theorem fixed_premises : ∃ (v : Free) (x : Input) (program : Shim.Program) (run : RunOut) (t : Execution x.prog) (W : LeanVM.Prover.Witness), ValidInput x ∧ StartProgram x program ∧
    (∃ m y es, SerialRun x program m y es ∧ run = haltRun program y es) ∧ v.threads = 2 ∧ x.RateOk ∧ x.execution = .ok t ∧ t.stepCount = 1 ∧ witness? x.prog x.input t = some W := by
  have made : StartProgram sInput sProgram := (ProverX64V3Clmul.Shim.startProgram_iff valid_small).2 ⟨spelled_small, program_small⟩
  obtain ⟨m, y, es, hser, -⟩ := ProverX64V3Clmul.Execute.ExecOnce.serialRun_of_execute valid_small made execution_small
  obtain ⟨W, hW⟩ := witness_small
  exact ⟨⟨1, Nat.one_pos, 2, 1, fun _ ↦ 1, default, default, default, 0⟩, sInput, sProgram, _, sRun, W, valid_small, made, ⟨m, y, es, hser, rfl⟩, rfl, rate_small, execution_small, rfl, hW⟩

end Deployment.C11.Target

#guard_axioms Deployment.C11.Target.fixed_premises
