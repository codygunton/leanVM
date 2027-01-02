import ProverAsm.Bus.X64.LeaveGroups.Spec
import ProverAsm.Heavy

/-!
# C8.04: the contract of `QuaternaryLayerState::leave_groups`

`LeaveGroupsBody` is the contract that `prove_balance`'s join uses (`Round/FromCall.lean`, `Round/Leave.lean`): the ingested `leave_groups`, placed on the host, meets `LeaveGroupsSpec`, given `malloc`'s, `memset`'s and
`free`'s contracts. `leave_groups_spec` proves it.
-/

namespace Deployment.C8.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees

/-- C8.04, `QuaternaryLayerState::leave_groups`: with `Sr` bytes of stack for `malloc`, `memset` and `free`, and `Sr + 256` for `leave_groups`, a call returns with the model's `leaveGroups` layer (`values`
rewritten in a fresh block of `64 * groups.size` scalars; `groups` and `spare` empty, their pointers dangling at `64`, capacity `0`; the three old blocks freed, every other live block kept), or
stops at a refused allocation of the rows (`AllocStop`). The same layer and buffers are left when there are no groups. No check of the Rust fails. This is the contract that `prove_balance`'s join calls
(`LeaveGroupsSpec`, used in `Round/Leave.lean`). -/
def LeaveGroupsBody [Host] : Prop :=
  ∀ (k : Nat) (rt : Runtime) (S Sr : Nat),
    Placed ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code k → MallocSpec rt Sr → MemsetSpec rt Sr → FreeSpec rt Sr →
      Sr + 256 ≤ S → LeaveGroupsSpec rt S

theorem LeaveGroupsBody_holds [Host] : LeaveGroupsBody := fun _ _ _ _ hp hmal hset hfree hSr =>
  ProverAsm.Bus.X64.LeaveGroups.leave_groups_spec hp hmal hset hfree hSr

#guard_axioms LeaveGroupsBody_holds

end Deployment.C8.Target
