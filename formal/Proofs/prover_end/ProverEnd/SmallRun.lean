import ProverEnd.ExecutedModelTarget
import ProverEnd.ReplayParts
import ProverAsm.Witness.SmallInput
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Opening
import LeanVM.Prover.ExecuteSound
import ProverAsm.Heavy

/-!
# The premises of C11.08 and C11.10 hold together on a run that has a step

The input is `sInput` (`ProverAsm/Witness/SmallInput.lean`): a program of two `XOR`, of which the run executes one. All premises here are on values: no machine, no memory of it, no address. The number of threads is a value too where a text has one
(`vTwo`): it is two.

- `halts_small`: `Halts`, the premise of `ExecutedModelIsProver` (C11.10) and of the text on the run's facts. `executed_small`: an executed choice, for `ExecutedModelCompleteness`, with an adversary of cost 0.
- `segment_small`: the premises of the text on the run in segments: callees that return what the serial walk returns. The text that the callees are the models (C11.10) has no premise: the values `vTwo` and the run of this theorem are values for it.
- `stackLog_small`: the premises of the text that the prover's `mu` is the logarithm of the stack's size (C7.01:stackLog).
- `opening_small`: `OpeningValues`, with the valid input and its rate, the premises of `OpeningAccepted` (C11.08) and of `RunIsProof`.
-/

namespace Deployment.C11.Target

open LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Protocol
open ProverAsm.Model ProverAsm.Model.ExecOrch ProverAsm.Contract.Prove
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce (serialExec)
open ProverAsm.Witness.SmallInput

/-- What the model leaves open, with two threads. -/
def vTwo : Free := ⟨1, by decide, 2, 8, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 0⟩

theorem started_small : ProverX64V3Clmul.Shim.StartProgram sInput sProgram := (ProverX64V3Clmul.Shim.startProgram_iff valid_small).2 ⟨spelled_small, program_small⟩

/-- **A run with a step that halts with a witness.** -/
theorem halts_small : ∃ m y es W, Halts sInput sProgram m y es sRun W ∧ sRun.stepCount = 1 := by
  obtain ⟨m, y, es, hser, -⟩ := ProverX64V3Clmul.Execute.ExecOnce.serialRun_of_execute valid_small started_small execution_small
  obtain ⟨W, hW⟩ := witness_small
  exact ⟨m, y, es, W, ⟨valid_small, started_small, hser, execution_small, hW, rate_small⟩, rfl⟩

/-- **The premises of `ExecutedModelCompleteness`**: the model with two threads, a way to pick the runs, and an adversary of cost 0 that chooses the executed run. -/
theorem executed_small : ∃ (v : Free) (_ : ∀ c, Executed c → ExecutedRun c) (c : CompletenessChoice) (adversary : CompletenessAdversary),
    v.threads = 2 ∧ Executed c ∧ c.execution.stepCount = 1 ∧ adversary = pure c ∧ adversary.QueryCostAtMost Rpm.permutationCallCost 0 := by
  obtain ⟨m, y, es, W, h, -⟩ := halts_small
  exact ⟨vTwo, fun _ h ↦ h.some, ⟨sInput.prog, sInput.input, sRun, sInput.rho⟩, pure _, rfl, ⟨⟨sInput.adv, sProgram, m, y, es, W, h⟩⟩, rfl, rfl, trivial⟩

/-- **The premises on the run in segments**: callees whose `execute_with` returns the serial walk's execution and its lanes, for two threads. -/
theorem segment_small : ∃ (C : Orch.Callees T) (v : Free) (run : RunOut), v.threads = 2 ∧ C = v.callees run ∧ ProverAsm.Statement.ValidInput sInput ∧ ProverX64V3Clmul.Shim.StartProgram sInput sProgram ∧
    ∃ m y es, SerialRun sInput sProgram m y es ∧ run = haltRun sProgram y es ∧
      C.executeWith sProgram sProgram.decoded.witness (sInput.input.word0, sInput.input.word1) = (.ok (serialExec sProgram y es), ⟨y.2.2.toList⟩) := by
  obtain ⟨m, y, es, W, h, -⟩ := halts_small
  exact ⟨vTwo.callees (haltRun sProgram y es), vTwo, _, rfl, rfl, h.valid, h.started, m, y, es, h.serial, rfl, rfl⟩

/-- **The premises of the text on the stack's size** (C7.01:stackLog) **hold together** on this run, with two threads: the input and `start`'s program, the serial walk and the execution, and the rate that the last clause asks. -/
theorem stackLog_small : ∃ (v : Free) (m : ProverAsm.Model.Execute.Mem GPow) (y : ProverAsm.Model.Execute.WalkState GPow) (es : List ProverAsm.Model.Trace.Emit), v.threads = 2 ∧ ProverAsm.Statement.ValidInput sInput ∧
    ProverX64V3Clmul.Shim.StartProgram sInput sProgram ∧ SerialRun sInput sProgram m y es ∧ sInput.execution = .ok sRun ∧ 1 ≤ sInput.rho ∧ sInput.rho ≤ 4 ∧ sRun.stepCount = 1 := by
  obtain ⟨m, y, es, W, h, hs⟩ := halts_small
  exact ⟨vTwo, m, y, es, rfl, h.valid, h.started, h.serial, execution_small, rate_small.1, rate_small.2, hs⟩

open ProverX64V3Clmul.Shim.ProveJoin in
/-- **The premises of `OpeningAccepted` and of `RunIsProof` hold together** on this run. -/
theorem opening_small : ∃ v e o op sp bytes a, ProverAsm.Statement.ValidInput sInput ∧ sInput.RateOk ∧ witness? sInput.prog sInput.input sRun = some v.W ∧ sRun.stepCount = 1 ∧ Rows.OpeningValues sInput v e o op sp bytes a := by
  obtain ⟨W, hW⟩ := witness_small
  obtain ⟨v, e, o, op, sp, bytes, a, rfl, h⟩ := Examples.openingValues_exist execution_small hW
  exact ⟨v, e, o, op, sp, bytes, a, valid_small, rate_small, hW, rfl, h⟩

#guard_axioms halts_small
#guard_axioms executed_small
#guard_axioms segment_small
#guard_axioms stackLog_small
#guard_axioms opening_small

end Deployment.C11.Target
