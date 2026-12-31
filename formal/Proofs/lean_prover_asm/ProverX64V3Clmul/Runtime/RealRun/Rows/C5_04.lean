module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit

/-!
# C5.04: `commit_keeping`'s real sink, from its start to `transform`'s call

`ProverFV.Draft.C5.RealSinkEntry`. One stop: directive 3267 of `prove_execution` (the first arrival, `commit_keeping`'s start; the state `m`). The variables are those of `C1.07` and `C5.06`:
`S = 40000`, `S0 = 2048`; `σ`, `T`, `pool`, `wp`, `cell`, `sc` are of `Pool.lean`; `msg` is read off the frame (`Commit.lean`); `rt` is free; `Sn`, `Sd`, `Sr`, `Ss`, `Sw` are stacks of the model, chosen by the row.
The claim (`Eventually … TransformCall …`) is the conclusion.

**`CommitPre.Regions` fails on every linked program** (the linker gives equal tables one address): `+ CommitPre.Regions, the tables may share bytes` is the corrected clause.
`KeepTls.it` and `KeepTls.indexByte` (`StartByte`) and `ImageSource` (`ImageAt`, `ImageKept`) have no check written yet.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC5_04 : Row :=
  let a := proveAt 3267
  { id := "C5.04", thm := "ProverFV.Draft.C5.RealSinkEntry", work := ["C5.04"], stops := [a]
    premises := List.flatten [
      [placedAt "Placed" a.id ProverX64V3Clmul.Prove.CpuProveExecution.code],
      [codePlaced],
      commitPrePremises "CommitPre." a.id oodStack ++ [commitRegionsRo a.id],
      keepTlsPremises a.id,
      [.notChecked "ImageSource.link" "check not written: ImageAt (the tables' bytes, the link, the apart tables)", .notChecked "ImageSource.run" "check not written: ImageKept (RunOff of the tables and slots)"],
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
      [atStop a.id "le" (fun _ ↦ decide (2048 + 8 ≤ oodStack)) (fun _ ↦ "") "S0 = 2048, S = 40000"],
      [.notChecked "le#2" "free: Ss, a stack of the model, chosen at least absorbStack S0"],
      [.notChecked "le#3" "free: Sn, a stack of the model, chosen"],
      [.notChecked "forall" "a contract over all states"],
      [.notChecked "le#4" "free: Sd, a stack of the model, chosen"],
      [.notChecked "forall#2" "a contract over all states"],
      [.notChecked "le#5" "free: Sr, a stack of the model, chosen"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
