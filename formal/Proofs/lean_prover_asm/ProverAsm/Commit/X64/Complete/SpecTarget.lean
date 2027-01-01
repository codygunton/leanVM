import ProverAsm.Commit.X64.Complete.Spec
import ProverAsm.Heavy

/-!
# C5.03 (complete)'s target against `complete_runs`

`Deployment.C5.Target.C503Complete` is the statement of `ProverAsm.Commit.X64.Complete.complete_runs`, under its file's
opens, so that theorem proves it (`c503_complete`). No text was fixed in advance for this row.
-/

namespace Deployment.C5.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak

/-- C5.03 (complete) — `MerkleBuilder::complete`. The text was not fixed in advance: it repeats the landed statement.
Scope: "Merkle completion with a supplied HashManySpec and a valid stack."
Covered: the statement is `complete`'s contract at the batch width `4`, from `hash_many_from_state_uninit`'s contract
and a stack bound.

1 January 2027: `complete` has no stop (`CompleteRuns`). Before, the text was `CompleteSpec`, which allows any stop; it
follows (`CompleteRuns.spec`). -/
def C503Complete [Host] : Prop :=
  ∀ {rt : Runtime} {k : Nat}, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k → ∀ {S0 S : Nat}, HashManySpec rt S0 →
    ProverAsm.Commit.X64.Complete.fsz + hashManyStack S0 ≤ S → ProverAsm.Commit.X64.Complete.CompleteRuns rt S 4

/-- **`complete`'s contract**, in the row's target. -/
theorem c503_complete [Host] : Deployment.C5.Target.C503Complete := ProverAsm.Commit.X64.Complete.complete_runs

#guard_axioms C503Complete
#guard_axioms c503_complete

end Deployment.C5.Target
