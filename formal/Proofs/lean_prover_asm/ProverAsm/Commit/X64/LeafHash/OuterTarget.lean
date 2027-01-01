import ProverAsm.Commit.X64.LeafHash.Outer
import ProverAsm.Heavy

/-!
# C2.04:normal: the landed statement as the target

No text was fixed in advance for C2.04:normal. `Deployment.C2.Target.<name>` repeats the statement of the landed theorem
of the same name (`leaf_hash_correct`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64 ProverAsm.Statement.Keccak

/-- C2.04:normal. The text was not fixed in advance: it repeats the landed statement.

Normal-return leaf hashing with an explicit LeafHashCallees premise. The confined result is a separate theorem.

The statement covers it: placed, and given `LeafHashCallees`, `LeafHashSpec`. -/
def leaf_hash_correct [Host] : Prop :=
  ∀ k rt S, Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k → LeafHashCallees rt S → LeafHashSpec rt S

/-- C2.04:normal, by the landed `leaf_hash_correct`. -/
theorem leaf_hash_correct_holds [Host] : Deployment.C2.Target.leaf_hash_correct :=
  fun _ _ _ hp hc => ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hp hc

#guard_axioms leaf_hash_correct_holds

end Deployment.C2.Target
