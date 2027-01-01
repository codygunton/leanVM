module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_04

/-!
# C5.05: the windows of `commit_keeping` and its finish

`Deployment.C5.Target.KeepWindowsAndFinish`. One stop: directive 3267 of `prove_execution`, the state `m`, with the variables of `C5.04`: `S = 40000`, `S0 = 2048`.
The cuts after it (each call of `transform`, 3673) are the conclusion. This row does not look at them.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC5_05 : Row :=
  let a := proveAt 3267
  { id := "C5.05", thm := "Deployment.C5.Target.KeepWindowsAndFinish", work := ["C5.05"], stops := [a]
    premises := List.flatten [
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" a.id ProverX64V3Clmul.Prove.CpuProveExecution.code, codePlaced, ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#2" a.id ProverX64V3Clmul.Commit.MerkleBuilderNew.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#3" a.id ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code, ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#4" a.id ProverX64V3Clmul.Commit.MerkleBuilderFinish.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#5" a.id ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code, ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#6" a.id ProverX64V3Clmul.Commit.MerkleProgressClosure02.code],
      runtimePremises a.id,
      [.notChecked "budget" "free: rt and its budget, a model choice", .notChecked "BcmpSpecDf" "a contract over all states",
        .notChecked "le" "free: Sw, a stack of the model, chosen at least jobStack S0",
        atStop a.id "le#2" (fun _ ↦ decide (ProverAsm.Commit.X64.Keep.commitStack 2048 ≤ oodStack)) (fun _ ↦ "") "S0 = 2048, S = 40000"],
      commitStartPremises a.id,
      [rateLe "le#3" a.id, .notChecked "Reaches" "free: `entry` is any state that the run comes from; the state of the stop itself meets it"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
