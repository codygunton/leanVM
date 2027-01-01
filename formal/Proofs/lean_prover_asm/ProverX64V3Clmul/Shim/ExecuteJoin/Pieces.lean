import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverX64V3Clmul.Shim.ExecuteJoin.ExecuteCause
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.FaultEnd
import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Success
import ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn
import ProverX64V3Clmul.Shim.ExecuteJoin.FromExecuteWith
import ProverX64V3Clmul.Shim.ExecuteJoin.StartedOk
import ProverX64V3Clmul.Shim.ExecuteJoin.StartEnds

/-!
# The end statement of `leanvm_prover_execute`, from the pieces that are open (x86-64)

**`executeCorrect_of_pieces`**: `ExecuteCorrect` holds if the premises hold on each host. Each premise is a piece of `Texts.lean` that has no proof yet, or what is left of one: `CauseOfStart` of `StartEndsFrom`, `CauseOfExecute` and `SetupStopHere` of `ExecuteWithOn`. There is no other premise, so a proof of a piece removes one.

Proved: `entry_to_start`, `started_ok`, `started_refused`, `to_execute_with`, `from_execute_with`, `success_returns`, `fault_returns`, `first_return`.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open ProverAsm.Statement.Closed (ExecuteCorrect executeCorrect_of)

/-- **The end statement, from the open pieces.** The premises:
- `cause`: if `start` fails for want of memory, a request for memory in `start` got none.
- `causeExecute`: if an allocation fails after the call of `execute_with`, a request for memory got none, or the execution stands inside the drain.
- `setup`: a stop of a setup of the worker pool after that call is an end of the end statement, which names the setup that the execution is in.
- `again`: if each answer to std's request for random bytes makes it ask again, then `start` still comes to an end, or the execution asks the same again for ever. -/
theorem executeCorrect_of_pieces (cause : ∀ [Host], CauseOfStart) (causeExecute : ∀ [Host], CauseOfExecute) (setup : ∀ [Host], SetupStopHere) (again : ∀ [Host], AgainOn) : ExecuteCorrect :=
  executeCorrect_of (first_return (entry_return entry_to_start (startEnds_of_cause cause) started_ok started_refused to_execute_with (executeWithOn_of_causes causeExecute setup) from_execute_with ExecuteExit.success_returns ExecuteExit.fault_returns again))

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeCorrect_of_pieces
