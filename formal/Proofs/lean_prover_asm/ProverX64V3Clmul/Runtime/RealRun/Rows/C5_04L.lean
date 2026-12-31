module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit

/-!
# C5.04, per window: from the loop head `cL` to `transform`'s call

`ProverFV.Draft.C5.RealSinkEntryAtLoop`. `m` is the state at `commit_keeping`'s start (directive 3267 of `prove_execution`, the first arrival): the premises on it are those of `C5.04`. The loop's state (`At2 k m 8 … cL …`, `KeepCtx`, `PinStart`,
the builder's ghosts `pin`, `cx`, `g`) is a predicate on ghost sets and the model's runtime states: no check is written, so these premises are `not checked`.

**`CommitPre.Regions` fails on every linked program** (the linker gives equal tables one address); `+ CommitPre.Regions, the tables may share bytes` is the corrected clause.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC5_04L : Row :=
  let a := proveAt 3267
  { id := "C5.04L", thm := "ProverFV.Draft.C5.RealSinkEntryAtLoop", work := ["C5.04"], stops := [a]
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
      [atStop a.id "le" (fun _ ↦ decide (8 ≤ oodStack)) (fun _ ↦ "") "S = 40000"],
      [.notChecked "le#2" "free: Sr, a stack of the model, chosen"],
      [.notChecked "le#3" "free: Ss, a stack of the model, chosen at least absorbStack S0"],
      commitPrePremises "CommitPre." a.id oodStack ++ [commitRegionsRo a.id],
      keepTlsPremises a.id,
      [.notChecked "ImageSource.link" "check not written: ImageAt (the tables' bytes, the link, the apart tables)", .notChecked "ImageSource.run" "check not written: ImageKept (RunOff of the tables and slots)"],
      [.notChecked "KeepCtx.hh" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hb" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hc" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hl" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hπ" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hword" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hlh" "a predicate on the builder's ghost context cx: no check written", .notChecked "KeepCtx.hrows" "a predicate on the builder's ghost context cx: no check written"],
      [.notChecked "exists" "PinStart over the model's runtime state and the builder's pins: ghosts that no run fixes"],
      [.notChecked "At2.pc" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.fixed" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.wf" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.m" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.kept" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.frame" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.outer" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.born" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written", .notChecked "At2.p" "the cut at the loop head over the ghosts g, pin, cx and the model's runtime states: no check written"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
