module

public import ProverAsm.Contract.Prove.SegSerial
public import ProverAsm.Model.Orch.Model
import ProverAsm.Heavy

/-!
# A run with an unwritten read gives no proof

- **`run_reads`**: a run of `execute_once`, with segments or without them, on any number of threads, has an unwritten read exactly where the serial walk has one;
- **`refused_of_reads`**: `prove_execution` refuses such a run.

`run_reads` is what `leanvm_prover_prove` needs, whose status leaves out the list (`shim/src/lib.rs:663`); `run_same` also gives the list itself, which `leanvm_prover_execute` returns.
-/

namespace ProverAsm.Contract.Prove

open LeanVM.Parameters
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (RunSteps)
open ProverAsm.Model.Trace (Emit)

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y y' : WalkState GPow} {es es' : List Emit}

/-- **A run on this input has an unwritten read exactly where the serial walk has one**, with segments or without them, on each number of threads. -/
theorem run_reads (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es)
    {threads : Nat} {segments : Bool} (h' : RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es') :
    y'.1.unwrittenReads = #[] ↔ y.1.unwrittenReads = #[] := by
  rw [(run_same hv hsp h h').1.reads]

/-- **`prove_execution` refuses a run with an unwritten read**: no proof. -/
theorem refused_of_reads {T : ProverAsm.Model.Orch.Types} (C : ProverAsm.Model.Orch.Callees T) (p : T.Program) {e : ProverAsm.Model.Orch.Execution T} (ks : ProverAsm.Model.Orch.Blocks)
    (input : E × E) (ρ : Nat) (h : e.unconstrainedReads ≠ []) :
    ProverAsm.Model.Orch.proveExecution C p e ks input ρ = .error (.unconstrainedReads e.unconstrainedReads) := by
  unfold ProverAsm.Model.Orch.proveExecution
  rw [ite_eq_left (by simpa using h)]

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.run_reads
#guard_axioms ProverAsm.Contract.Prove.refused_of_reads
