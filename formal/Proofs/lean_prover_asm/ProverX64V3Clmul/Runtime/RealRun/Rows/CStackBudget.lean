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

def budgetGhost (key vars : String) : Premise :=
  .notChecked key s!"free: {vars}: ghosts that the theorem quantifies (the runtime's budget, the model's stacks); a record has no value for them"

/-- **C12.05, `claimedStackBudgetAt`.** -/
def rowC1205Budget : Row where
  id := "C12.05:claimedStackBudgetAt"
  thm := "Deployment.C12.Target.claimedStackBudgetAt"
  work := ["C12.05"]
  stops := []
  premises := [
    budgetGhost "ProveLibrary.contracts.Contracts.RuntimeFits" "rt",
    budgetGhost "ProveLibrary.contracts.Contracts.eq_cell" "cell, tb",
    .notChecked "ProveLibrary.contracts.Contracts.MemcpySpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.MemmoveSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.MemsetSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.BcmpSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.MallocSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.CallocSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.ReallocSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.PosixMemalignSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.FreeSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.FutexWakeSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.TlsGetAddrSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.PltJmp" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.Log10Spec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.CxaThreadAtexitSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.TopologyInitSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.PoolInitSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.DrainSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.Contracts.OnceCallSpec" "a contract over all states",
    .notChecked "ProveLibrary.contracts.forall" "a contract over all states",
    .notChecked "ProveLibrary.contracts.forall#2" "a contract over all states",
    .notChecked "ProveLibrary.df" "a contract over all states",
    budgetGhost "ProveLibrary.build" "rt, S", budgetGhost "ProveLibrary.layout" "rt, S", budgetGhost "ProveLibrary.once" "So, S", budgetGhost "ProveLibrary.worker" "rt, Sw",
    budgetGhost "le" "Sw, tramp, guard, tls, desc, align, nominal",
    .notChecked "c3:mem" "free: c, a claim name that the theorem quantifies over the listed jobs"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
