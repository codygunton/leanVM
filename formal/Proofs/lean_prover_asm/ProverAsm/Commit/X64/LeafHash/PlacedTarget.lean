import ProverAsm.Commit.X64.LeafHash.Placed
import ProverAsm.Heavy

/-!
# C2.04: the landed statement as the target

No text was fixed in advance for C2.04. `Deployment.C2.Target.<name>` repeats the statement of the landed theorem of the
same name (`leaf_hash_specIn_placed`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64

/-- C2.04. The text was not fixed in advance: it repeats the landed statement.

Confined leaf hashing under placement and the stated library and input conditions.

The statement covers it: from the three placements, the confined contract `LeafHashSpecIn`, whose precondition carries
the library and input conditions. -/
def leaf_hash_specIn_placed [Host] : Prop :=
  ∀ k S km kf, Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k →
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code km →
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf → ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn S

/-- C2.04, by the landed `leaf_hash_specIn_placed`. -/
theorem leaf_hash_specIn_placed_holds [Host] : Deployment.C2.Target.leaf_hash_specIn_placed :=
  fun _ _ _ _ hp hpm hpf => ProverAsm.Commit.X64.LeafHash.leaf_hash_specIn_placed hp hpm hpf

#guard_axioms leaf_hash_specIn_placed_holds

end Deployment.C2.Target
