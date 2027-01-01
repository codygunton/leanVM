module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.StartState

/-!
# C5.01: the build's return and the drop, `prove_execution` 2656 to 3267

`Deployment.C5.Target.PreCommitPacket`. One stop: directive 2656 of `prove_execution`, the first arrival (the state `m` of `At2656`, after `layout::build`). The variables are those of `C5.04`:
`S = 40000`; `σ`, `T`, `pool`, `wp`, `cell`, `sc` are of `Pool.lean`; `msg` is read off the frame (`Commit.lean`); `rt` is free; `Sd`, `Sr`, `Sw` are stacks of the model, chosen by the row.
The claim (`Eventually … CommitPre … OodEntry …` at 3267) is the conclusion.

`StartState.lean` reads the state: `bs` is the trace's blocks, `p`, `len`, `w` words of the frame. The last premise (`Still …`) is over all later states: what gives it is checked, the place of the layout's blocks.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC5_01 : Row :=
  let a := proveAt 2656
  { id := "C5.01", thm := "Deployment.C5.Target.PreCommitPacket", work := ["C5.01"], stops := [a]
    premises := List.flatten [
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" a.id ProverX64V3Clmul.Prove.CpuProveExecution.code],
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
      [atStop a.id "At2656.msgNe" (fun s ↦ decide ((commitMsg s).1 ≠ 0#64)) frameText, allOf "At2656.sizes" (commitSizesPremises a.id)],
      Start.at2656Premises a.id,
      [.notChecked "+ At2656.commit: rt.Inv" "free: rt.Inv, a free predicate (the RtPre inside At2656.commit)"],
      Start.tablesPlace a.id,
      Start.layoutKeys a.id ["LBlocksVecAt", "LBlocksVecAt#2", "LBlocksVecAt#3", "exists", "UsizeAt", "UsizeAt#2", "Words6At", "Words6At#2"],
      [Start.layoutStill a.id] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
