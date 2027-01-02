import ProverEnd.BusRoots
import ProverAsm.Bus.X64.Balance.Join
import ProverAsm.Heavy

/-!
# C8.02: the draws and the leaves of the bus

`Deployment.C8.Target.C802` is the row's text, `ProverAsm.Contract.Bus.Rows.LeavesAtProductsCall`, for each library and its stacks. **`c802`** proves it: the run of `leaf::prove_balance` from its entry to its call of `prove_products_with`
is `leaves_at_products_call` of `lean_prover_asm`, and that the push and the pull tree have one root, which that theorem takes as a premise, is `honestRoots`.

`ProverAsm.Witness.BusTwo.bus_rows_two` is a state with a ready pool of two threads at which all premises of the row hold together.
-/

namespace Deployment.C8.Target

open NativeRustcX64 ProverAsm.Runtime

/-- **C8.02, the draws and the leaves**: for each library, each run of `leaf::prove_balance` from its entry comes to the call of `gkr::prove_products_with` (3466), with the specification's state after the seventeen draws and the three trees of the
specification's leaves at these draws; or an allocation of the function, of one that it calls, or of a job that builds leaves was refused. Scope: up to that call and no further; the callee is C8.05's. -/
def C802 : Prop :=
  ∀ [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat), ProverAsm.Contract.Bus.Rows.LeavesAtProductsCall rt S0 Sw tb cell offS

/-- **The leaves at the call of `prove_products_with`**, in the row's target. -/
theorem c802 : Deployment.C8.Target.C802 :=
  fun _ _ _ _ _ _ ↦ ProverAsm.Bus.X64.Balance.CutState.leaves_at_products_call ProverEnd.honestRoots

#guard_axioms C802
#guard_axioms c802

end Deployment.C8.Target
