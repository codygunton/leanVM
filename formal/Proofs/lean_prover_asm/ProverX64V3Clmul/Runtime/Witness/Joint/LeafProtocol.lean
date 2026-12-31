import ProverX64V3Clmul.Runtime.Witness.Joint.JointC2
import ProverAsm.Commit.X64.LeafHash.Protocol

/-!
# C2.04's two paths on the joint host

`LeafHash.leaf_hash_protocol` asks `LeafHashSpec S`. On `hostS` it holds (`leafHashSpec_joint`, as in `JointC2.lean`): so on
this host `LeafHasher::hash` on the hasher that `new` makes writes the protocol's digests. The example takes the shape of the
`Staged` hasher of `leafDigests_same`'s example: rows of 8 bytes in leaves of 16.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.Keccak

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **`LeafHasher::hash` meets its contract on the joint host**, at every stack `S`. -/
theorem leafHashSpec_joint {rt : Runtime} (S : Nat) : LeafHashSpec rt S := by
  obtain ⟨k, hk⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨km, hm⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl S) 0
  exact ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hk ⟨ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hm hf hmc, hms, hmc⟩

/-- **C2.04 (two paths) on the joint host**: the premises of `leaf_hash_protocol` hold together for rows of 8 bytes in leaves
of 16, a `Staged` hasher. -/
example (S : Nat) :=
  ProverAsm.Commit.X64.LeafHash.leaf_hash_protocol (rowBytes := 8) (dataBytes := 8) (leafBytes := 16) (leafHashSpec_joint S)
    (Nat.le_refl 8) (by decide)

end ProverX64V3Clmul.Runtime.Witness.Joint
