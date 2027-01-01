module

public import ProverAsm.Commit.X64.Absorb.Placed
public import ProverAsm.Runtime.X64.OnceCall
public import ProverAsm.Keccak.X64.FirstNonce
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0

/-!
# `MerkleBuilder::absorb` and the Keccak functions, placed by the caller's host

The premise is a fact on the caller's host: each function of a list of pinned codes is in its program (`CodePlaced`).
A host that has more functions gives it for fewer (`CodePlaced.mono`).

- `absorbCode`: the codes of `absorb`, its two closures, `LeafHasher::hash`, `hash_many_from_state_uninit`, `keccak_f`,
  `complete`, `first_nonce`, the commitment's sink, which is the code that calls `absorb`, and std's `Once::call`.
  `AbsorbCode` is the same fact with one name for each function.
- `AbsorbCode.onceCall_spec`: `Once::call`'s contract, for the run of one thread. A thread that finds another thread in
  the initializer has no part in it.
- `AbsorbCode.absorb_spec`: `absorb`'s contract. The contracts of `calloc`, `memset` and `memcpy` stay premises: their
  code is the C library's.
- `AbsorbCode.hashManyIn`, `AbsorbCode.leafHashIn`: the confined contracts, which the sink's step proof uses. They need
  no other premise.

No host is chosen here. `Witness/AbsorbCode.lean` has one, only to show that the premise can hold. It is not a claim on
a linked file.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (KeccakFSpec HashManySpec LeafHashSpec FirstNonceSpec hashManyStack)

@[expose] public section

/-- **Each code of the list is in the host's program.** -/
def CodePlaced [Host] (codes : List (List Directive)) : Prop :=
  ∀ F ∈ codes, ∃ k, NativeRustcX64.Placed F k

theorem CodePlaced.mono [Host] {F G : List (List Directive)} (h : CodePlaced G) (hs : F ⊆ G) :
    CodePlaced F := fun _ hF => h _ (hs hF)

/-- The pinned codes of `absorb`, of its callees in the prover's assembly, of `first_nonce`, of the commitment's sink
(`commit_keeping`'s closure), and of std's `Once::call`. -/
def absorbCode : List (List Directive) :=
  [ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code,
    ProverX64V3Clmul.Commit.MerkleProgressClosure0.code,
    ProverX64V3Clmul.Commit.MerkleProgressClosure02.code,
    ProverX64V3Clmul.Commit.LeafHasherHash.code,
    ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
    ProverX64V3Clmul.Keccak.Keccak256KeccakF.code,
    ProverX64V3Clmul.Commit.MerkleBuilderComplete.code,
    ProverX64V3Clmul.Keccak.LanesFirstNonce.code,
    ProverX64V3Clmul.Whir.Closure0Closure0.code,
    ProverX64V3Clmul.Isa.OnceCall.code]

/-- **The functions of `absorbCode` are placed**, one field for each. -/
structure AbsorbCode [Host] : Prop where
  absorb : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k
  onceInit : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code k
  onceClosure : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code k
  leafHash : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k
  hashMany : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k
  keccakF : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k
  complete : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k
  firstNonce : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k
  sink : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code k
  onceCall : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k

/-- **The caller's host gives them.** -/
theorem AbsorbCode.of_placed [Host] (h : CodePlaced absorbCode) : AbsorbCode where
  absorb := h _ (List.mem_of_getElem? (i := 0) rfl)
  onceInit := h _ (List.mem_of_getElem? (i := 1) rfl)
  onceClosure := h _ (List.mem_of_getElem? (i := 2) rfl)
  leafHash := h _ (List.mem_of_getElem? (i := 3) rfl)
  hashMany := h _ (List.mem_of_getElem? (i := 4) rfl)
  keccakF := h _ (List.mem_of_getElem? (i := 5) rfl)
  complete := h _ (List.mem_of_getElem? (i := 6) rfl)
  firstNonce := h _ (List.mem_of_getElem? (i := 7) rfl)
  sink := h _ (List.mem_of_getElem? (i := 8) rfl)
  onceCall := h _ (List.mem_of_getElem? (i := 9) rfl)

section
variable [Host] {rt : Runtime} (h : AbsorbCode)
include h

/-- `Once::call`'s contract at each stack, in the run of one thread. -/
theorem AbsorbCode.onceCall_spec (S : Nat) : OnceCallSpec rt S :=
  h.onceCall.elim fun _ hp => OnceWalk.onceCall_spec hp

/-- `keccak_f`'s contract. -/
theorem AbsorbCode.keccakF_spec : KeccakFSpec :=
  h.keccakF.elim fun _ hp => ProverAsm.Keccak.X64.Scalar.keccakF_correct hp

/-- `first_nonce`'s contract. -/
theorem AbsorbCode.firstNonce_spec : FirstNonceSpec :=
  h.firstNonce.elim fun _ hp => ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hp

/-- `hash_many_from_state_uninit`'s contract, from `memcpy`'s. -/
theorem AbsorbCode.hashMany_spec {S0 : Nat} (hmc : MemcpySpec rt S0) : HashManySpec rt S0 := by
  obtain ⟨_, hp⟩ := h.hashMany
  obtain ⟨_, hf⟩ := h.keccakF
  exact ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hp hf hmc

/-- `LeafHasher::hash`'s contract, from `memset`'s and `memcpy`'s. -/
theorem AbsorbCode.leafHash_spec {S0 : Nat} (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) : LeafHashSpec rt S0 := by
  obtain ⟨_, hp⟩ := h.leafHash
  exact LeafHash.leaf_hash_correct hp ⟨h.hashMany_spec hmc, hms, hmc⟩

/-- `complete`'s contract at the batch width `4`, from `memcpy`'s. -/
theorem AbsorbCode.complete_runs {S0 S : Nat} (hmc : MemcpySpec rt S0) (hS : Complete.fsz + hashManyStack S0 ≤ S) :
    Complete.CompleteRuns rt S 4 := by
  obtain ⟨_, hp⟩ := h.complete
  exact Complete.complete_runs hp (h.hashMany_spec hmc) hS

/-- `hash_many_from_state_uninit`'s confined contract. -/
theorem AbsorbCode.hashManyIn (S0 : Nat) : ProverAsm.Keccak.X64.HashManySpecIn S0 := by
  obtain ⟨_, hp⟩ := h.hashMany
  obtain ⟨_, hf⟩ := h.keccakF
  exact ProverAsm.Keccak.X64.HashMany.hash_many_specIn hp hf

/-- `LeafHasher::hash`'s confined contract. -/
theorem AbsorbCode.leafHashIn (S0 : Nat) : LeafHash.LeafHashSpecIn S0 := by
  obtain ⟨_, hp⟩ := h.leafHash
  exact LeafHash.leaf_hash_specIn hp (h.hashManyIn S0)

/-- **`absorb`'s contract at the batch width `4` for `absorbStack S0` bytes**, from the caller's host and the contracts
of `calloc`, `memset` and `memcpy`. -/
theorem AbsorbCode.absorb_spec {S0 : Nat} (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) :
    AbsorbSpec rt (absorbStack S0) 4 := by
  obtain ⟨_, hp⟩ := h.absorb
  obtain ⟨_, hpi⟩ := h.onceInit
  obtain ⟨_, hpc⟩ := h.onceClosure
  obtain ⟨_, hpl⟩ := h.leafHash
  obtain ⟨_, hph⟩ := h.hashMany
  obtain ⟨_, hpf⟩ := h.keccakF
  obtain ⟨_, hpm⟩ := h.complete
  exact (absorb_spec_stack hp hpi hpc hpl hph hpf hpm (h.onceCall_spec _) hcal hms hmc).spec

end

end

#guard_axioms AbsorbCode.of_placed
#guard_axioms AbsorbCode.onceCall_spec
#guard_axioms AbsorbCode.firstNonce_spec
#guard_axioms AbsorbCode.leafHashIn
#guard_axioms AbsorbCode.absorb_spec

end ProverAsm.Commit.X64.Absorb
