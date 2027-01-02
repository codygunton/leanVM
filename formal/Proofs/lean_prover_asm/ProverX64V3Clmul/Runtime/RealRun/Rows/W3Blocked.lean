module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit

/-!
# C7.01:stackLog, a statement of the model alone

`StackSizeAgrees` (`C11.beyond.lean`) imports `ProverEnd.Complete` (package `prover_end`): `run.py draft` compiles it once that package's modules are
built in the checkout. Its premises are of the input and the model's serial run, so no run decides them; its keys are the draft's.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

/-- **C7.01:stackLog** (`StackSizeAgrees`, in the draft `C11.beyond.lean`): a statement of the model alone. -/
def w3C701StackLog : Row := Row.gid {
  id := "C7.01:stackLog"
  thm := "ProverFv.Drafts.C11Beyond.StackSizeAgrees"
  draft := true
  work := ["C7.01"]
  stops := []
  premises := [
    model "ValidInput.lt" "a statement on the model: x.prog.logSize < 30, of the input",
    model "ValidInput.forall" "a statement on the model: each instruction of x.prog decodes",
    model "ValidInput.forall#2" "a statement on the model: the hints' places in the program, each hint shaped",
    model "ValidInput.Nodup" "a statement on the model: the hints' places distinct",
    model "ValidInput.Nodup#2" "a statement on the model: the streams' places distinct",
    model "StartProgram" "a statement on the model: the shim's program of the input",
    model "SerialRun.frame" "a statement on the model: the plan's main frame below maxCells",
    model "SerialRun.start" "a statement on the model: startMem of the plan and the input is m",
    model "SerialRun.walk" "a statement on the model: the serial walk from m ends in y",
    model "SerialRun.rows" "a statement on the model: the walk's rows are es",
    model "execution" "a statement on the model: x.execution = .ok t, the execution of Exec.execute",
    model "c3:le" "a statement on the model: 1 ≤ x.rho, of the input",
    model "c3:le#2" "a statement on the model: x.rho ≤ 4, of the input"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
