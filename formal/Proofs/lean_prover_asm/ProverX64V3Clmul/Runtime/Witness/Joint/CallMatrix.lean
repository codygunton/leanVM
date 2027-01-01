import ProverX64V3Clmul.Runtime.Witness.Joint.JointC2
import ProverAsm.Commit.X64.CallMatrixTarget

/-!
# C2.08 on the joint host

On `hostS` (`Joint/Host.lean`), with the runtime `wrt 64`, the code is placed and the library's contracts hold that the parts of `C208CallMatrix` take.

**No pre-state is shown**: no theorem here says that a state meets `NewPre`, `LeafHashPre`, `PreC` or the cuts of `drain` and `complete`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand ProverAsm.Witness.PlaceCells

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C2.08 on the joint host**: the callees of `C208ConfinedFrames` are placed on this host together, so their confined contracts hold; the two callers are placed, and the allocator, `memset` and
`memcpy` meet their contracts at 64 bytes. -/
example : (∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k) ∧ (∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k) ∧
    MallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧ MemsetSpec (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧
    ProverAsm.Statement.Keccak.KeccakFSpec ∧ ProverAsm.Keccak.X64.HashManySpecIn 64 ∧ ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn 64 ∧
    ProverAsm.Witness.X64.Linear.LinearSpecIn := by
  obtain ⟨ks, h1⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨kh, h2⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kl, h3⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨kp, h4⟩ := placed_witnessXor
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨placedS_Commit_MerkleBuilderNew, placedS_Commit_MerkleBuilderComplete, hmal, hcal, hms, hmc,
    Deployment.C2.Target.C208ConfinedFrames_holds ks kh kl kp 64 h1 h2 h3 h4⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
