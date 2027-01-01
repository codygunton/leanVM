module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# C12.05: `claimedStackBudgetAt` on a record

The statement has no machine state: its premises are a contract (`ProveLibraryDf`'s `RuntimeContracts` and `LibDf`), and numeric bounds among the ghosts `rt.budget`, `S`, `Sw`, `So`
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
    budgetGhost "ProveLibraryDf.contracts.Contracts.RuntimeFits" "rt",
    budgetGhost "ProveLibraryDf.contracts.Contracts.eq_cell" "cell, tb",
    .notChecked "ProveLibraryDf.contracts.Contracts.MemcpySpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.MemmoveSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.MemsetSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.BcmpSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.MallocSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.CallocSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.ReallocSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.PosixMemalignSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.FreeSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.FutexWakeSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.TlsGetAddrSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.PltJmp" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.Log10Spec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.CxaThreadAtexitSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.TopologyInitSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.PoolInitSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.DrainSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.Contracts.OnceCallSpec" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.forall" "a contract over all states",
    .notChecked "ProveLibraryDf.contracts.forall#2" "a contract over all states",
    .notChecked "ProveLibraryDf.df" "a contract over all states",
    budgetGhost "ProveLibraryDf.build" "rt, S", budgetGhost "ProveLibraryDf.layout" "rt, S", budgetGhost "ProveLibraryDf.once" "So, S", budgetGhost "ProveLibraryDf.worker" "rt, Sw",
    budgetGhost "le" "Sw, tramp, guard, tls, desc, align, nominal",
    .notChecked "c3:mem" "free: c, a claim name that the theorem quantifies over the listed jobs"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
