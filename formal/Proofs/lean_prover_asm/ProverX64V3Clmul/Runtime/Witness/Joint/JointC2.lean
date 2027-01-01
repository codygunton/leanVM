import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Keccak.X64.Scalar
import ProverAsm.Keccak.X64.FirstNonce
import ProverAsm.Witness.X64.Linear.Spec
import ProverAsm.Commit.X64.Absorb.Placed

/-!
# The credited rows of C2 on the joint host

Each row's credited theorem, its premises instantiated on `hostS` (`Joint/Host.lean`): the placements by
`Place.Stand`, the runtime's contracts by `stand_contracts` for the runtime `wrt 64`, the callees' contracts by their
own proofs. So each conclusion holds on this host.

- C2.01 `Scalar.keccakF_correct`: `KeccakFSpec`.
- C2.03 `HashMany.hash_many_spec_placed` and, confined, `HashMany.hash_many_specIn`: `HashManySpec S`, `HashManySpecIn S`.
- C2.04 `LeafHash.leaf_hash_specIn_placed` and, normal, `LeafHash.leaf_hash_correct`: `LeafHashSpecIn S`, `LeafHashSpec S`.
- C2.05 `FirstNonce.firstNonce_correct`: `FirstNonceSpec`.
- C2.06 `Linear.linear_spec`: `LinearSpec`.
- C2.07:absorb `Absorb.absorb_spec_stack`: `AbsorbSpecTo (wrt 64) (absorbStack 64) 4`, its stop the null `calloc` of the
  flags' closure.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.Keccak

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- `positions::linear::<[u64; 8], witness::xor>` is placed on the host. -/
theorem placed_witnessXor : ∃ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k :=
  placedS (f := Place.Keccak1.fWitnessXor) (Place.Lists.in_Keccak1 (List.mem_of_getElem?
    (show Place.Keccak1.fns[3]? = some Place.Keccak1.fWitnessXor from rfl))) (by decide +kernel)

/-- **C2.01 on the joint host**: `keccak_f` is placed and meets its contract. -/
example : ∃ k, Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k ∧ KeccakFSpec := by
  obtain ⟨k, hk⟩ := placedS_Keccak_Keccak256KeccakF
  exact ⟨k, hk, ProverAsm.Keccak.X64.Scalar.keccakF_correct hk⟩

/-- **C2.03 and C2.03 (confined) on the joint host**: `hash_many_from_state_uninit` and `keccak_f` are placed, `memcpy`
meets its contract at every stack `S`, so `hash_many_from_state_uninit` meets its contract and its confined one. -/
example (S : Nat) : ∃ k kf, Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ MemcpySpec (wrt S) S ∧ HashManySpec (wrt S) S ∧
    ProverAsm.Keccak.X64.HashManySpecIn S := by
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -⟩, -⟩ := stand_contracts (Nat.le_refl S) 0
  exact ⟨k, kf, hk, hf, hmc, ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hk hf hmc,
    ProverAsm.Keccak.X64.HashMany.hash_many_specIn hk hf⟩

/-- **C2.04 and C2.04 (normal) on the joint host**: `LeafHasher::hash`, `hash_many_from_state_uninit` and `keccak_f`
are placed and `memset`, `memcpy` meet their contracts at `S`, so `LeafHasher::hash` meets its confined contract and its
contract. -/
example (S : Nat) : ∃ k km kf, Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k ∧
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code km ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ LeafHashCallees (wrt S) S ∧
    ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn S ∧ LeafHashSpec (wrt S) S := by
  obtain ⟨k, hk⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨km, hm⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl S) 0
  have hc : LeafHashCallees (wrt S) S := ⟨ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hm hf hmc, hms, hmc⟩
  exact ⟨k, km, kf, hk, hm, hf, hc, ProverAsm.Commit.X64.LeafHash.leaf_hash_specIn_placed hk hm hf,
    ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hk hc⟩

/-- **C2.05 on the joint host**: `first_nonce` is placed and meets its contract. -/
example : ∃ k, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k ∧ FirstNonceSpec := by
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesFirstNonce
  exact ⟨k, hk, ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hk⟩

/-- **C2.06 on the joint host**: `positions::linear` is placed and meets its contract. -/
example : ∃ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k ∧ LinearSpec := by
  obtain ⟨k, hk⟩ := placed_witnessXor
  exact ⟨k, hk, ProverAsm.Witness.X64.Linear.linear_spec hk⟩

/-- **C2.07 (absorb) on the joint host**: the seven functions are placed and the runtime's `Once::call`, `calloc`,
`memset` and `memcpy` meet their contracts for the runtime `wrt 64` at 64 bytes, so `absorb` meets its contract at the
batch width `4` on `absorbStack 64` bytes. -/
example : ∃ k ki kc kl kh kf km, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k ∧
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki ∧
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc ∧
    Placed ProverX64V3Clmul.Commit.LeafHasherHash.code kl ∧
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧
    Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code km ∧
    OnceCallSpec (wrt 64) (64 + ProverAsm.Commit.X64.Once.closureFrame) ∧ CallocSpec (wrt 64) 64 ∧
    MemsetSpec (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧
    ProverAsm.Commit.X64.Absorb.AbsorbSpecTo (wrt 64) (ProverAsm.Commit.X64.Absorb.absorbStack 64) 4
      (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc)) := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderAbsorb
  obtain ⟨ki, hi⟩ := placedS_Commit_MerkleProgressClosure0
  obtain ⟨kc, hc⟩ := placedS_Commit_MerkleProgressClosure02
  obtain ⟨kl, hl⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨kh, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨km, hm⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -, hon⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨k, ki, kc, kl, kh, kf, km, hk, hi, hc, hl, hh, hf, hm, hon _, hcal, hms, hmc,
    ProverAsm.Commit.X64.Absorb.absorb_spec_stack hk hi hc hl hh hf hm (hon _) hcal hms hmc⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
