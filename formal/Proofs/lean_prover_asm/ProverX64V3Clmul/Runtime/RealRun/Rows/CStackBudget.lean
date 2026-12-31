module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# C12.05: `claimedStackBudgetAt` on a record

The statement has no machine state: its premises are a contract (`ProveLibrary`'s `RuntimeContracts` and `DfKept`), and numeric bounds among the ghosts `rt.budget`, `S`, `Sw`, `So`
and the thread's stack numbers (`nominal`, `guard`, `tls`, `desc`, `align`, `tramp`) that the theorem quantifies; a record holds none of them (the runtime's budget and the stack
sizes are the model's, not a process's). `c ∈ dispatchedClaims` is a membership of a listed job, a ghost `c`. So the row has no stop (`nothing to run`), and every key says why.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

@[expose] public section

def budgetGhost (key : String) : Premise :=
  .notChecked key "a bound on ghosts that the theorem quantifies (the runtime's budget, the model's stacks): a record has no value for them"

/-- **C12.05, `claimedStackBudgetAt`.** -/
def rowC1205Budget : Row where
  id := "C12.05:claimedStackBudgetAt"
  thm := "Deployment.C12.Target.claimedStackBudgetAt"
  work := ["C12.05"]
  stops := []
  premises := [
    .notChecked "ProveLibrary.contracts" "a contract over all states",
    .notChecked "ProveLibrary.df" "a contract over all states",
    budgetGhost "ProveLibrary.build", budgetGhost "ProveLibrary.layout", budgetGhost "ProveLibrary.once", budgetGhost "ProveLibrary.worker",
    budgetGhost "le",
    .notChecked "c3:mem" "a statement on the model: the claim `c` is a ghost of the theorem, quantified over the listed jobs"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
