import ProverEnd.Values.EndTarget
import ProverEnd.EndPremises
import ProverX64V3Clmul.Shim.ProveJoin.Closed
import ProverAsm.Heavy

/-!
# The end statement of `leanvm_prover_prove` from the rows and the ends alone (x86-64)

**`proveCorrect_of_rows`**: `ProveCorrect` from the open pieces that speak of the machine. The three facts that the join in `lean_prover_asm` takes of the specification have their proofs here: the verifier accepts the opening (C11.08, `openingAccepted`), the stages are the specification's prover (C11.10, `runIsProof`),
and the replay of an execution (`replay_of_execute`).
-/

namespace ProverEnd

open ProverAsm.Contract.Bus.Rows ProverAsm.Statement.Closed
open ProverX64V3Clmul.Shim.ProveJoin ProverX64V3Clmul.Shim.ProveJoin.Rows
open NativeRustcX64

/-- **`ProveCorrect` from its open pieces**, each a premise on the machine's run: `h3` a stretch of `cpu::prove`; `c1` to `c10` the open rows of C8, C9 and C10 and the stretches between them (there is no `c3`: `busToTables` proves it); `h4` to `h8` the ends; `h9` what the process keeps at the return. -/
theorem proveCorrect_of_rows
    (c1 : ∀ [Host], BusCallInputs) (c2 : ∀ [Host], ∀ rt S0 Sw tb cell off, BytecodeShareReturn rt S0 Sw tb cell off) (c4 : ∀ [Host], ∀ rt S0 Sw tb cell off, TableReturn rt S0 Sw tb cell off)
    (c5 : ∀ [Host], TablesToRebuild) (c6 : ∀ [Host], RebuildToReduction) (c7 : ∀ [Host], ∀ rt S0 Sw tb cell off, KeccakReturn rt S0 Sw tb cell off) (c8 : ∀ [Host], ReductionToOpening)
    (c9 : ∀ [Host], ∀ rt S0 Sw tb cell off, PcsReturn rt S0 Sw tb cell off) (c10 : ∀ [Host], OpeningToReturn)
    (h3 : FromExecutionReturn) (h4 : CauseOfRefusal) (h5 : CauseOfStatus4) (h6 : SetupStopNamed) (h7 : SetupStopInExecution) (h8 : RandomStopNamed) (h9 : ReturnGrows) : ProveCorrect :=
  proveCorrect_of_pieces c1 c2 c4 c5 c6 c7 c8 c9 c10 Deployment.C11.Target.openingAccepted Deployment.C11.Target.runIsProof h3 h4 h5 h6 h7 h8 h9 replay_of_execute

end ProverEnd

#guard_axioms ProverEnd.proveCorrect_of_rows
