import ProverAsm.Bus.X64.Table.Prove.Whole.Messages
import ProverAsm.Heavy

/-!
# C8.09's target against `table_rounds`

`Deployment.C8.Target.C809` is the contract `TableRoundLoop` for every runtime and stack budget of the bus. `ProverAsm.Bus.X64.Table.Prove.table_rounds` and `messages_all` prove it (`c809`). The text was not fixed in advance.
-/

namespace Deployment.C8.Target
open NativeRustcX64 ProverAsm.Runtime

/-- C8.09: the rounds of `table_sumcheck::prove`, from its entry in the placed code: for each `r` below the number of rounds, the run comes to the head of the loop with `r` rounds done, and then to the claims' phase: the transcript, the challenges and the weights are the specification's. The one other end is a refused allocation. The text was not fixed in advance: it is the contract that the callers use. -/
def C809 [Host] : Prop :=
  ∀ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat), ProverAsm.Contract.Bus.Rows.TableRoundLoop rt S0 Sw tb cell offS

/-- **The rounds of `table_sumcheck::prove`**, in the row's target. -/
theorem c809 [Host] : Deployment.C8.Target.C809 := fun _ _ _ _ _ _ ↦ ProverAsm.Bus.X64.Table.Prove.table_rounds ProverAsm.Bus.X64.Table.Prove.messages_all

#guard_axioms C809
#guard_axioms c809

end Deployment.C8.Target
