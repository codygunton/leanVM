module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.Complete.Spec
public import ProverAsm.Commit.X64.Finish.DropSpec
public import ProverAsm.Commit.X64.Finish.FinSpec
public import ProverAsm.Commit.X64.LeafHash.Placed
public import ProverAsm.Commit.X64.Merkle.Spec
public import ProverAsm.Heavy

/-!
# The Merkle builder's contracts, from its placements

`MerklePlaced`: the program places the pinned code of `MerkleBuilder::{new, absorb, complete, finish}` and of what
they call but the runtime: `LeafHasher::hash`, `hash_many_from_state_uninit`, `keccak_f`, the drop of `Progress`,
`OnceLock::initialize` and the closure it hands to `Once::call`. From it, and the contracts of the C library, the
allocator and `Once::call` with `S0` bytes of stack:

- one theorem per contract (`hashMany_placed`, `leafHash_placed`, `new_placed`, `complete_placed`,
  `finish_placed`, `onceInit_placed`, `absorb_placed`), each at the stack its frame and its callees' take, and the
  confined contracts, which take no contract of the runtime (`hashManyIn_placed`, `leafHashIn_placed`,
  `onceInitIn_placed`);
- `merkleSpecs_placed`: all of them (`MerkleSpecs`) from `RuntimeContracts`, at the tier's batch width `4`
  (x86v3's `Lane::WIDTH`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (HashManySpec LeafHashSpec hashManyStack leafHashStack)
open ProverAsm.Keccak.X64 (HashManySpecIn)

@[expose] public section

/-- **The Merkle builder's code is in the program**: each function's pinned code at some directive. -/
structure MerklePlaced [Host] : Prop where
  keccakF : ∃ k, Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k
  hashMany : ∃ k, Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k
  leafHash : ∃ k, Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k
  new : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k
  absorb : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k
  complete : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k
  finish : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k
  progressDrop : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code k
  onceInit : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code k
  onceClosure : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code k

/-- `new`'s stack, with `S0` bytes for the allocator: its frame and the larger of `S0` and `keccak_f`'s. -/
abbrev newStack (S0 : Nat) : Nat := 608 + Merkle.Sc S0

/-- `complete`'s stack, with `S0` bytes for `memcpy`. -/
abbrev completeStack (S0 : Nat) : Nat := Complete.fsz + hashManyStack S0

/-- `finish`'s stack, with `S0` bytes for the allocator. -/
abbrev finishStack (S0 : Nat) : Nat := S0 + 64

/-- `absorb`'s stack, with `S0` bytes for the runtime: its frame and `LeafHasher::hash`'s, the deepest of its
callees'. -/
abbrev absorbStack (S0 : Nat) : Nat := leafHashStack S0 + Absorb.fsz

/-- **Every callee of `absorb` fits below its frame** in `absorbStack S0`: `OnceLock::initialize`,
`hash_many_from_state_uninit`, the runtime and `complete`. -/
theorem absorb_fits (S0 : Nat) :
    OnceInit.initStack S0 + Absorb.fsz ≤ absorbStack S0 ∧ hashManyStack S0 + Absorb.fsz ≤ absorbStack S0 ∧
      S0 + Absorb.fsz ≤ absorbStack S0 ∧ completeStack S0 + Absorb.fsz ≤ absorbStack S0 := by
  simp only [absorbStack, completeStack, leafHashStack, hashManyStack, OnceInit.initStack, Once.closureFrame,
    onceFrame, Complete.fsz]
  omega

section
variable [Host] {rt : Runtime} {S0 : Nat}

/-- **`hash_many_from_state_uninit`'s contract.** -/
theorem hashMany_placed (h : MerklePlaced) (hmc : MemcpySpec S0) : HashManySpec S0 := by
  obtain ⟨_, hp⟩ := h.hashMany
  obtain ⟨_, hpf⟩ := h.keccakF
  exact ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hp hpf hmc

/-- **`hash_many_from_state_uninit`'s confined contract.** -/
theorem hashManyIn_placed (h : MerklePlaced) : HashManySpecIn S0 := by
  obtain ⟨_, hp⟩ := h.hashMany
  obtain ⟨_, hpf⟩ := h.keccakF
  exact ProverAsm.Keccak.X64.HashMany.hash_many_specIn hp hpf

/-- **`LeafHasher::hash`'s contract.** -/
theorem leafHash_placed (h : MerklePlaced) (hms : MemsetSpec S0) (hmc : MemcpySpec S0) : LeafHashSpec S0 := by
  obtain ⟨_, hp⟩ := h.leafHash
  exact LeafHash.leaf_hash_correct hp ⟨hashMany_placed h hmc, hms, hmc⟩

/-- **`LeafHasher::hash`'s confined contract.** -/
theorem leafHashIn_placed (h : MerklePlaced) : LeafHash.LeafHashSpecIn S0 := by
  obtain ⟨_, hp⟩ := h.leafHash
  exact LeafHash.leaf_hash_specIn hp (hashManyIn_placed h)

/-- **`MerkleBuilder::new`'s contract**, at every batch width. -/
theorem new_placed (h : MerklePlaced) {lanes : Nat} (hmal : MallocSpec rt S0) (hcal : CallocSpec rt S0) :
    NewSpec rt (newStack S0) lanes := by
  obtain ⟨_, hp⟩ := h.new
  obtain ⟨_, hpf⟩ := h.keccakF
  exact Merkle.new_spec hp (hp.label (j := 0) rfl) le_rfl hmal hcal (ProverAsm.Keccak.X64.Scalar.keccakF_correct hpf)

/-- **`MerkleBuilder::complete`'s contract.** -/
theorem complete_placed (h : MerklePlaced) (hmc : MemcpySpec S0) : CompleteSpec (completeStack S0) 4 := by
  obtain ⟨_, hp⟩ := h.complete
  exact Complete.complete_spec hp (hashMany_placed h hmc) le_rfl

/-- **`MerkleBuilder::finish`'s contract.** -/
theorem finish_placed (h : MerklePlaced) {lanes : Nat} (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hreal : ReallocSpec rt S0) (hfree : FreeSpec rt S0) : FinishSpec rt (finishStack S0) lanes := by
  obtain ⟨_, hp⟩ := h.finish
  obtain ⟨_, hpd⟩ := h.progressDrop
  exact Finish.finish_spec hp hreal le_rfl (Finish.drop_spec hpd hfree (Nat.add_le_add_left (by decide) S0)) hl0 hl

/-- **`OnceLock::initialize`'s contract.** -/
theorem onceInit_placed (h : MerklePlaced) (hcall : OnceCallSpec rt (S0 + Once.closureFrame))
    (hcal : CallocSpec rt S0) : OnceInitSpec rt (OnceInit.initStack S0) := by
  obtain ⟨_, hp⟩ := h.onceInit
  obtain ⟨_, hpc⟩ := h.onceClosure
  exact OnceInit.once_init_spec hp hcall (Once.closure_spec hpc hcal)

/-- **`OnceLock::initialize`'s confined contract.** -/
theorem onceInitIn_placed (h : MerklePlaced) : OnceInit.OnceInitSpecIn rt S0 := by
  obtain ⟨_, hp⟩ := h.onceInit
  obtain ⟨_, hpc⟩ := h.onceClosure
  exact OnceInit.once_init_specIn hp (Once.closure_specIn hpc)

/-- **`MerkleBuilder::absorb`'s contract.** -/
theorem absorb_placed (h : MerklePlaced) (hms : MemsetSpec S0) (hmc : MemcpySpec S0)
    (hcall : OnceCallSpec rt (S0 + Once.closureFrame)) (hcal : CallocSpec rt S0) :
    AbsorbSpec rt (absorbStack S0) 4 := by
  obtain ⟨_, hp⟩ := h.absorb
  obtain ⟨_, hpi⟩ := h.onceInit
  obtain ⟨_, hpc⟩ := h.onceClosure
  obtain ⟨hSo, hSh, hSm, hSc⟩ := absorb_fits S0
  exact Absorb.absorb_spec hp (by decide) (by decide) hpi hpc hcall hcal hSo (leafHash_placed h hms hmc) le_rfl
    (hashMany_placed h hmc) hSh hmc hSm (complete_placed h hmc) hSc

/-- **The Merkle builder's contracts** at the batch width `4`, each callee of the runtime with `S0` bytes of
stack: what `commit_keeping`'s proof takes of them, and `LeafHasher::hash`'s, `hash_many_from_state_uninit`'s and
`OnceLock::initialize`'s confined contracts, which the claims' steps take. -/
structure MerkleSpecs (rt : Runtime) (S0 : Nat) : Prop where
  hashMany : HashManySpec S0
  leafHash : LeafHashSpec S0
  new : NewSpec rt (newStack S0) 4
  complete : CompleteSpec (completeStack S0) 4
  finish : FinishSpec rt (finishStack S0) 4
  onceInit : OnceInitSpec rt (OnceInit.initStack S0)
  absorb : AbsorbSpec rt (absorbStack S0) 4
  hashManyIn : HashManySpecIn S0
  leafHashIn : LeafHash.LeafHashSpecIn S0
  onceInitIn : OnceInit.OnceInitSpecIn rt S0

/-- **The Merkle builder meets its contracts**, given its code placed and the runtime's contracts. -/
theorem merkleSpecs_placed (h : MerklePlaced) {Sw : Nat} {tb cell : BitVec 64} {off : Nat}
    (hC : RuntimeContracts rt S0 Sw tb cell off) : MerkleSpecs rt S0 := by
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, hcal, hreal, -, hfree, -⟩, -, honce⟩ := hC
  exact ⟨hashMany_placed h hmc, leafHash_placed h hms hmc, new_placed h hmal hcal, complete_placed h hmc,
    finish_placed h (by decide) (by decide) hreal hfree, onceInit_placed h (honce _) hcal,
    absorb_placed h hms hmc (honce _) hcal, hashManyIn_placed h, leafHashIn_placed h, onceInitIn_placed h⟩

end

end

#guard_axioms merkleSpecs_placed

end ProverAsm.Commit.X64
