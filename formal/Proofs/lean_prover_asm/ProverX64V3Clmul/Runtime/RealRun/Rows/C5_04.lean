module

public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit

/-!
# C5.04: `commit_keeping`'s real sink, from its start to `transform`'s call

`Deployment.C5.Target.RealSinkEntry`. One stop: directive 3267 of `prove_execution` (the first arrival, `commit_keeping`'s start; the state `m`). The variables are those of `C1.07` and `C5.06`:
`S = 40000`, `S0 = 2048`; `σ`, `T`, `pool`, `wp`, `cell`, `sc` are of `Pool.lean`; `msg` is read off the frame (`Commit.lean`); `rt` is free; `Sr`, `Ss`, `Sw` are stacks of the model, chosen by the row.
The claim (`Eventually … TransformCall …`) is the conclusion.

`KeepTls.it` and `KeepTls.indexByte` (`StartByte`) and `ImageSource` (`ImageAt`, `ImageKept`) have no check written yet.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `RuntimeContracts` at the stop `e`: contracts over all states, and the one equation that a stop shows. -/
def runtimePremises (e : String) : List Premise :=
  List.flatten [
  [.notChecked "RuntimeContracts.Contracts.RuntimeFits" "free: rt and its budget, a model choice"],
  [atStop e "RuntimeContracts.Contracts.eq_cell" (fun _ ↦ true) (fun _ ↦ "") "cell := sc.tbs 0 + dtpoff(WORKER_ID): Stop.workerIdCell, by construction"],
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
  [.notChecked "RuntimeContracts.forall#2" "a contract over all states"] ]

/-- The facts at `commit_keeping`'s start that `RealSinkEntry` and `KeepWindowsAndFinish` share, at the stop `e`: `CommitPre`, `KeepTls`, `ImageSource`, `CommitSizes`. -/
def commitStartPremises (e : String) : List Premise :=
  commitPrePremises "CommitPre." e oodStack ++ keepTlsPremises e ++
    [.notChecked "ImageSource.link" "check not written: ImageAt (the tables' bytes, the link, the apart tables)",
      .notChecked "ImageSource.run" "check not written: ImageKept (RunOff of the tables and slots)"] ++ commitSizesPremises e

/-- The rate, the word at 136(%rsp), is at most 4. -/
def rateLe (name e : String) : Premise := atStop e name (fun s ↦ decide (s.frameWord 136 ≤ 4)) fun s ↦ s!"{s.frameWord 136}"

def rowC5_04 : Row :=
  let a := proveAt 3267
  { id := "C5.04", thm := "Deployment.C5.Target.RealSinkEntry", work := ["C5.04"], stops := [a]
    premises := List.flatten [
      [placedAt "Placed" a.id ProverX64V3Clmul.Prove.CpuProveExecution.code, codePlaced, placedAt "Placed#2" a.id ProverX64V3Clmul.Commit.MerkleBuilderNew.code,
        placedAt "Placed#3" a.id ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code],
      commitStartPremises a.id, [rateLe "le" a.id], runtimePremises a.id,
      [atStop a.id "le#2" (fun _ ↦ decide (ProverAsm.Commit.X64.Keep.commitStack 2048 ≤ oodStack)) (fun _ ↦ "") "S0 = 2048, S = 40000",
        .notChecked "le#3" "free: Ss, a stack of the model, chosen at least absorbStack S0",
        .notChecked "le#4" "free: Sr, a stack of the model, chosen",
        .notChecked "Reaches" "free: `entry` is any state that the run comes from; the state of the stop itself meets it"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
