module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit

/-!
# C5.01: the build's return and the drop, `prove_execution` 2656 to 3267

`ProverFV.Draft.C5.PreCommitPacket`. One stop: directive 2656 of `prove_execution`, the first arrival (the state `m` of `At2656`, after `layout::build`). The variables are those of `C5.04`:
`S = 40000`; `σ`, `T`, `pool`, `wp`, `cell`, `sc` are of `Pool.lean`; `msg` is read off the frame (`Commit.lean`); `rt` is free; `Sd`, `Sr`, `Sw` are stacks of the model, chosen by the row.
The claim (`Eventually … CommitPre … OodEntry …` at 3267) is the conclusion.

What is checked: the placements, `msg ≠ 0`, `CommitSizes`. **No check is written** for `At2656.commit` (`CommitPre` at `startLoc`: its live registers and slots are those of 2656, not of 3267),
`At2656.start`, `trace`, `regions`, `lend`, `late`, `GPowTablesAt`, `TablesApart`, `LayoutAt`; the last premise (`Still …`) is over all states.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC5_01 : Row :=
  let a := proveAt 2656
  { id := "C5.01", thm := "ProverFV.Draft.C5.PreCommitPacket", work := ["C5.01"], stops := [a]
    premises := List.flatten [
      [placedAt "Placed" a.id ProverX64V3Clmul.Prove.CpuProveExecution.code],
      [codePlaced],
      [.notChecked "RuntimeContracts.Contracts.RuntimeFits" "free: rt and its budget, a model choice"],
      [atStop a.id "RuntimeContracts.Contracts.eq_cell" (fun _ ↦ true) (fun _ ↦ "") "cell := sc.tbs 0 + dtpoff(WORKER_ID): Stop.workerIdCell, by construction"],
      [.notChecked "RuntimeContracts.Contracts.MemcpySpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.MemmoveSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.MemsetSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.BcmpSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.MallocSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.CallocSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.ReallocSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.PosixMemalignSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.FreeSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.FutexWakeSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.TlsGetAddrSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.PltJmp" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.Log10Spec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.CxaThreadAtexitSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.TopologyInitSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.PoolInitSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.DrainSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.Contracts.OnceCallSpec" "a contract over all states"],
      [.notChecked "RuntimeContracts.forall" "a contract over all states"],
      [.notChecked "RuntimeContracts.forall#2" "a contract over all states"],
      [.notChecked "DropTraceSpecNoStop" "a contract over all states"],
      [.notChecked "le" "free: Sd, a stack of the model, chosen by the row"],
      [atStop a.id "le#2" (fun _ ↦ decide (ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ oodStack)) (fun _ ↦ "") "S = 40000"],
      [.notChecked "le#3" "free: Sr, a stack of the model, chosen by the row"],
      [atStop a.id "At2656.msgNe" (fun s ↦ decide ((commitMsg s).1 ≠ 0#64)) frameText, allOf "At2656.sizes" (commitSizesPremises a.id)] ++ ["At2656.commit","At2656.start","At2656.trace","At2656.regions","At2656.lend","At2656.late"].map fun k ↦ Premise.notChecked k "check not written",
      [.notChecked "GPowTablesAt.forall" "check not written", .notChecked "GPowTablesAt.GPowTablesMem" "check not written"],
      [.notChecked "TablesApart.array" "check not written", .notChecked "TablesApart.line" "check not written", .notChecked "TablesApart.freed" "check not written", .notChecked "TablesApart.stack" "check not written"],
      [.notChecked "LayoutAt.LBlocksVecAt" "check not written", .notChecked "LayoutAt.LBlocksVecAt#2" "check not written", .notChecked "LayoutAt.LBlocksVecAt#3" "check not written", .notChecked "LayoutAt.exists" "check not written", .notChecked "LayoutAt.UsizeAt" "check not written", .notChecked "LayoutAt.UsizeAt#2" "check not written", .notChecked "LayoutAt.Words6At" "check not written", .notChecked "LayoutAt.Words6At#2" "check not written"],
      [.notChecked "forall" "a statement over all states (every runtime state and memory that agrees with the start outside what the drop may change)"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
