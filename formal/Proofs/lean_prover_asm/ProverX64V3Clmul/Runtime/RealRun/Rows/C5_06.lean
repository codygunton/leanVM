module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit

/-!
# C5.06: from `commit_keeping`'s return to `sample_vec`'s call and `mle_eval_par`'s entry

`Deployment.C5.Target.PostRootToMle`, the same two states as `C1.07:entry` (`Rows/C1_07.lean` says how its variables are read): `m0` at `commit_keeping`'s
start (directive 3267 of `prove_execution`), `m1` at its end (3673). The premises on the two are those of C1.07, so are the chosen stacks: `Sx = 2048`, `Sr = 4096`, `S = 40000`.

- `k`, `km : ℕ`: where `prove_execution` and `mle_eval_par` are placed on the record's host (`placeOf`)
- `rt : Runtime`: free; `Sx`, `Sr`, `S`: the model's stacks, chosen as C1.07 does
- `σ`, `T`, `pool`, `wp`, `cell`, `sc`: of `Pool.lean`; `msg`, `sponge`, `proof`, `pv`, `p`: read off the frame (`Commit.lean`)
- `m0`, `m1`: the states at 3267 and 3673

`CommitEnd` is `commit_keeping`'s claim and a premise here: `EndState.lean` compares the two states.
The claim (`Eventually … AtOodHeld … MleEvalParPre`) is the conclusion.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC5_06 : Row :=
  let a := proveAt 3267; let b := proveAt 3673 (some a.id)
  { id := "C5.06", thm := "Deployment.C5.Target.PostRootToMle", work := ["C5.06"], stops := [a, b]
    premises :=
      [ ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" b.id ProverX64V3Clmul.Prove.CpuProveExecution.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#2" b.id ProverX64V3Clmul.Field.MultilinearMleEvalPar.code,
        .notChecked "AddRootSpecH" "a contract over all states",
        atStop b.id "le" (fun _ ↦ decide (ProverAsm.Statement.TranscriptTier.addRootStack 2048 + 8 ≤ oodStack)) (fun _ ↦ "") "Sx = 2048, S = 40000",
        .notChecked "CallSpec" "a contract over all states",
        atStop b.id "le#2" (fun _ ↦ decide (4096 + 8 ≤ oodStack)) (fun _ ↦ "") "Sr = 4096, S = 40000" ] ++
      commitSizesPremises a.id ++ commitEndStates a.id b.id }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
