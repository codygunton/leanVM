import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Commit.X64.Absorb.Placed
import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Commit.X64.Finish.DropSpec

/-!
# The credited rows of C5 on the joint host

Each row's credited theorem, its premises instantiated on `hostS` (`Joint/Host.lean`), for the runtime `wrt 64`: the
runtime's contracts at 64 bytes by `stand_contracts`, the Merkle callees' contracts by their own proofs.

- C5.02 `Merkle.new_spec`: `NewSpec (wrt 64) (608 + Sc 64) lanes`, `new`'s label its placed code's.
- C5.03 `Absorb.absorb_spec`: `AbsorbSpec (wrt 64) (absorbStack 64) 4`, from `LeafHasher::hash`'s,
  `hash_many_from_state_uninit`'s and `complete`'s proofs.
- C5.03 (complete) `Complete.complete_spec`: `CompleteSpec (fsz + hashManyStack 64) 4`.
- C5.05 (finish) `Finish.finish_spec`: `FinishSpec (wrt 64) 128 lanes`, `drop_in_place::<Progress>`'s contract from its
  placed code (`Finish.drop_spec`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand
open ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (HashManySpec hashManyStack leafHashStack)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C5.02 on the joint host**: `MerkleBuilder::new` and `keccak_f` are placed, `new`'s label is its code's, and
`malloc`, `calloc` meet their contracts at 64 bytes, so `new` meets its contract on `608 + Sc 64` bytes. -/
example (lanes : Nat) : ∃ k kf, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ Kraken.label! newLabel = Host.addrOf k ∧
    MallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧
    NewSpec (wrt 64) (608 + ProverAsm.Commit.X64.Merkle.Sc 64) lanes := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderNew
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, -, -, -, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hent : Kraken.label! newLabel = Host.addrOf k := hk.label (j := 0) rfl
  exact ⟨k, kf, hk, hf, hent, hmal, hcal, ProverAsm.Commit.X64.Merkle.new_spec hk hent (Nat.le_refl _) hmal hcal
    (ProverAsm.Keccak.X64.Scalar.keccakF_correct hf)⟩

/-- **C5.03 (complete) on the joint host**: `complete`, `hash_many_from_state_uninit` and `keccak_f` are placed and
`memcpy` meets its contract at 64 bytes, so `complete` meets its contract at the batch width `4`. -/
example : ∃ k kh kf, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k ∧
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ HashManySpec 64 ∧
    CompleteSpec (ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64) 4 := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨kh, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hh hf hmc
  exact ⟨k, kh, kf, hk, hh, hf, hhm, ProverAsm.Commit.X64.Complete.complete_spec hk hhm (Nat.le_refl _)⟩

section
open ProverAsm.Commit.X64.Absorb

/-- **C5.03 on the joint host**: `absorb`, its two closures, `LeafHasher::hash`, `hash_many_from_state_uninit`,
`keccak_f` and `complete` are placed and the runtime's `Once::call`, `calloc`, `memset` and `memcpy` meet their contracts
at 64 bytes. So the callees' contracts that `absorb_spec` takes hold, from their proofs, and `absorb` meets its contract
at the batch width `4` on `absorbStack 64` bytes. -/
example : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k ∧
    ProverAsm.Statement.Keccak.LeafHashSpec 64 ∧ HashManySpec 64 ∧
    CompleteSpec (ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64) 4 ∧ AbsorbSpec (wrt 64) (absorbStack 64) 4 := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderAbsorb
  obtain ⟨_, hi⟩ := placedS_Commit_MerkleProgressClosure0
  obtain ⟨_, hc⟩ := placedS_Commit_MerkleProgressClosure02
  obtain ⟨_, hl⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨_, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨_, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨_, hm⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -, hon⟩ := stand_contracts (Nat.le_refl 64) 0
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hh hf hmc
  have hleaf := ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hl ⟨hhm, hms, hmc⟩
  have hcomp := ProverAsm.Commit.X64.Complete.complete_spec hm hhm (Nat.le_refl _)
  have hb : ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64 ≤ leafHashStack 64 ∧ 64 ≤ leafHashStack 64 := by
    simp only [ProverAsm.Commit.X64.Complete.fsz, leafHashStack]
    omega
  have hSo : ProverAsm.Commit.X64.OnceInit.initStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ absorbStack 64 := by
    simp only [absorbStack, ProverAsm.Commit.X64.OnceInit.initStack, ProverAsm.Commit.X64.Once.closureFrame,
      onceFrame, leafHashStack]
    omega
  -- `absorb_spec` at a stack `S` above `LeafHasher::hash`'s frame, then at `absorbStack 64`.
  have hS : ∀ S, leafHashStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ S →
      ProverAsm.Commit.X64.OnceInit.initStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ S → AbsorbSpec (wrt 64) S 4 :=
    fun S hS0 hSo => absorb_spec hk (by decide) (by decide) hi hc (hon _) hcal hSo hleaf hS0 hhm
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hb.1) _) hS0) hmc
      (Nat.le_trans (Nat.add_le_add_right hb.2 _) hS0) hcomp (Nat.le_trans (Nat.add_le_add_right hb.1 _) hS0)
  exact ⟨k, hk, hleaf, hhm, hcomp, hS _ (Nat.le_refl _) hSo⟩

end

/-- **C5.05 (finish) on the joint host**: `finish` and `drop_in_place::<Progress>` are placed, `realloc` and `free` meet
their contracts at 64 bytes, so `drop_in_place::<Progress>` meets its contract on 128 bytes, and `finish` meets its
contract on 128 bytes at every batch width from 1 to 512. -/
example (lanes : Nat) (hl0 : 0 < lanes) (hl : lanes ≤ 512) : ∃ k kd,
    Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k ∧
    Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd ∧ ReallocSpec (wrt 64) 64 ∧
    ProverAsm.Commit.X64.Finish.DropSpec (wrt 64) 128 ∧ FinishSpec (wrt 64) 128 lanes := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderFinish
  obtain ⟨kd, hd⟩ := placedS_Commit_MerkleProgressProgress
  obtain ⟨⟨-, -, -, -, -, -, -, -, hreal, -, hfree, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hdrop := ProverAsm.Commit.X64.Finish.drop_spec hd hfree (S := 128) (by decide)
  exact ⟨k, kd, hk, hd, hreal, hdrop,
    ProverAsm.Commit.X64.Finish.finish_spec hk hreal (S := 128) (by decide) hdrop hl0 hl⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
