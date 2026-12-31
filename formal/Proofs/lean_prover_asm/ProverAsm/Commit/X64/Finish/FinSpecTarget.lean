import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Heavy

/-!
# C5.05 (finish)'s target against `finish_spec`

`Deployment.C5.Target.C505Finish` is the statement of `ProverAsm.Commit.X64.Finish.finish_spec`, under its file's opens,
so that theorem proves it (`c505_finish`). No text was fixed in advance for this row.
-/

namespace Deployment.C5.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room

/-- C5.05 (finish) — `MerkleBuilder::finish`. The text was not fixed in advance: it repeats the landed statement.
Scope: "Merkle finish under the resize and entry conditions, not a proof of the actual window handoff."
Covered: the statement is `finish`'s contract for a batch width from `1` to `512`, from `realloc`'s and
`drop_in_place::<Progress>`'s contracts and a stack bound. -/
def C505Finish [Host] : Prop :=
  ∀ {k : Nat} {rt : Runtime} {S Sr : Nat}, Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k →
    ReallocSpec rt Sr → Sr + 64 ≤ S → ProverAsm.Commit.X64.Finish.DropSpec rt S → ∀ {lanes : Nat}, 0 < lanes →
    lanes ≤ 512 → FinishSpec rt S lanes

/-- **`finish`'s contract**, in the row's target. -/
theorem c505_finish [Host] : Deployment.C5.Target.C505Finish := ProverAsm.Commit.X64.Finish.finish_spec

#guard_axioms C505Finish
#guard_axioms c505_finish

end Deployment.C5.Target
