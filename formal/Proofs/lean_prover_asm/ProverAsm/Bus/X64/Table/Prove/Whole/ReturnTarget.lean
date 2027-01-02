import ProverAsm.Bus.X64.Table.Prove.Whole.Messages
import ProverAsm.Heavy

/-!
# C8.10's target against `table_return`

`Deployment.C8.Target.C810` is the contract `TableReturn` for every runtime and stack budget of the bus. `ProverAsm.Bus.X64.Table.Prove.table_return` and `messages_all` prove it (`c810`). The text was not fixed in advance.
-/

namespace Deployment.C8.Target
open NativeRustcX64 ProverAsm.Runtime

/-- C8.10: the return of `table_sumcheck::prove`, from its entry in the placed code: the run comes to the return with the claims of the original columns at the challenges, the specification's transcript, and the blocks that the caller gets. The one other end is a refused allocation. The text was not fixed in advance: it is the contract that the callers use. -/
def C810 [Host] : Prop :=
  ∀ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat), ProverAsm.Contract.Bus.Rows.TableReturn rt S0 Sw tb cell offS

/-- **The return of `table_sumcheck::prove`**, in the row's target. -/
theorem c810 [Host] : Deployment.C8.Target.C810 := fun _ _ _ _ _ _ ↦ ProverAsm.Bus.X64.Table.Prove.table_return ProverAsm.Bus.X64.Table.Prove.messages_all

#guard_axioms C810
#guard_axioms c810

end Deployment.C8.Target
