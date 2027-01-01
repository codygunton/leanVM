module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit

/-!
# Rows whose statements cannot be compiled here (C7.01:stackLog)

`run.py premises` needs the compiled statement. These statements are drafts, outside the repository. They do not compile on this tree, so their rows have no keys: the premise names are the texts'
hypotheses, `run.py complete` refuses them ("no source declares it" or "its module is not compiled"), and they have not passed.

- C7.01:stackLog (`StackSizeAgrees`, `C11.beyond.lean`): it imports `ProverEnd.Complete` (package `prover_end`), not built with this package.

Each row has the stops of its text, its `placedAt` premises, `needs <check>` for each state premise and `contract` for each relation of states. They are in the list of rows so
that the missing ones show; the group above is what a later change (a merge of the branch, a build of the module) can key.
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
    model "ValidInput x" "a statement on the model: an input of the end theorem",
    model "StartProgram x program" "a statement on the model: the shim's program of the input",
    model "SerialRun x program m y es" "a statement on the model: the serial walk's end",
    model "x.execution = .ok t" "a statement on the model: the execution of Exec.execute",
    model "Free v (the callees of the model's run)" "a statement on the model: chosen"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
