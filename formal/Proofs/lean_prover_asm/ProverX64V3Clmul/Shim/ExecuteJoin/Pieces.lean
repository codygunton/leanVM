import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn
import ProverX64V3Clmul.Shim.ExecuteJoin.FromExecuteWith
import ProverX64V3Clmul.Shim.ExecuteJoin.StartedRefused

/-!
# The end statement of `leanvm_prover_execute`, from the pieces that are open (x86-64)

**`executeCorrect_of_pieces`**: `ExecuteCorrect` holds if the premises hold on each host. Each premise is a piece of `Texts.lean` that has no proof yet. There is no other premise, so a proof of a piece removes one.

Proved: `entry_to_start`, `started_refused`, `to_execute_with`, `from_execute_with`.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open ProverAsm.Statement.Closed (ExecuteCorrect executeCorrect_of)

/-- **The end statement, from the open pieces.** -/
theorem executeCorrect_of_pieces (startEnds : ∀ [Host], StartEndsFrom) (startedOk : ∀ [Host], StartedOk) (executeWith : ∀ [Host], ExecuteWithOn) (success : ∀ [Host], SuccessReturns) (fault : ∀ [Host], FaultReturns)
    (again : ∀ [Host], AgainOn) : ExecuteCorrect :=
  executeCorrect_of (first_return (entry_return entry_to_start startEnds startedOk started_refused to_execute_with executeWith from_execute_with success fault again))

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeCorrect_of_pieces
