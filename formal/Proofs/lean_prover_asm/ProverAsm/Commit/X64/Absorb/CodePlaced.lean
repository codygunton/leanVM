module

public import ProverAsm.Commit.X64.Absorb.Placed
public import ProverAsm.Keccak.X64.FirstNonce
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0

/-!
# `MerkleBuilder::absorb` and the Keccak functions, placed by the caller's host

The premise is a fact on the caller's host: each function of a list of pinned codes is in its program (`CodePlaced`).
A host that has more functions gives it for fewer (`CodePlaced.mono`).

- `absorbCode`: the codes of `absorb`, its two closures, `LeafHasher::hash`, `hash_many_from_state_uninit`, `keccak_f`,
  `complete`, `first_nonce`, and the commitment's sink, which is the code that calls `absorb`. `AbsorbCode` is the same
  fact with one name for each function.
- `AbsorbCode.absorb_spec`: `absorb`'s contract. The contracts of `Once::call`, `calloc`, `memset` and `memcpy` stay
  premises.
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

/-- The pinned codes of `absorb`, of its callees in the prover's assembly, of `first_nonce`, and of the commitment's
sink (`commit_keeping`'s closure). -/
def absorbCode : List (List Directive) :=
  [ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code,
    ProverX64V3Clmul.Commit.MerkleProgressClosure0.code,
    ProverX64V3Clmul.Commit.MerkleProgressClosure02.code,
    ProverX64V3Clmul.Commit.LeafHasherHash.code,
    ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code,
    ProverX64V3Clmul.Keccak.Keccak256KeccakF.code,
    ProverX64V3Clmul.Commit.MerkleBuilderComplete.code,
    ProverX64V3Clmul.Keccak.LanesFirstNonce.code,
    ProverX64V3Clmul.Whir.Closure0Closure0.code]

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

/-- **The caller's host gives them.** -/
theorem AbsorbCode.of_placed [Host] (h : CodePlaced absorbCode) : AbsorbCode where
  absorb := h _ List.mem_cons_self
  onceInit := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  onceClosure := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  leafHash := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  hashMany := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  keccakF := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))))
  complete := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  firstNonce := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  sink := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))))))

section
variable [Host] {rt : Runtime} (h : AbsorbCode)
include h

/-- `keccak_f`'s contract. -/
theorem AbsorbCode.keccakF_spec : KeccakFSpec :=
  h.keccakF.elim fun _ hp => ProverAsm.Keccak.X64.Scalar.keccakF_correct hp

/-- `first_nonce`'s contract. -/
theorem AbsorbCode.firstNonce_spec : FirstNonceSpec :=
  h.firstNonce.elim fun _ hp => ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hp

/-- `hash_many_from_state_uninit`'s contract, from `memcpy`'s. -/
theorem AbsorbCode.hashMany_spec {S0 : Nat} (hmc : MemcpySpec S0) : HashManySpec S0 := by
  obtain ⟨_, hp⟩ := h.hashMany
  obtain ⟨_, hf⟩ := h.keccakF
  exact ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hp hf hmc

/-- `LeafHasher::hash`'s contract, from `memset`'s and `memcpy`'s. -/
theorem AbsorbCode.leafHash_spec {S0 : Nat} (hms : MemsetSpec S0) (hmc : MemcpySpec S0) : LeafHashSpec S0 := by
  obtain ⟨_, hp⟩ := h.leafHash
  exact LeafHash.leaf_hash_correct hp ⟨h.hashMany_spec hmc, hms, hmc⟩

/-- `complete`'s contract at the batch width `4`, from `memcpy`'s. -/
theorem AbsorbCode.complete_spec {S0 S : Nat} (hmc : MemcpySpec S0) (hS : Complete.fsz + hashManyStack S0 ≤ S) :
    CompleteSpec S 4 := by
  obtain ⟨_, hp⟩ := h.complete
  exact Complete.complete_spec hp (h.hashMany_spec hmc) hS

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
of the four runtime functions. -/
theorem AbsorbCode.absorb_spec {S0 : Nat} (hcall : OnceCallSpec rt (S0 + Once.closureFrame)) (hcal : CallocSpec rt S0)
    (hms : MemsetSpec S0) (hmc : MemcpySpec S0) : AbsorbSpec rt (absorbStack S0) 4 := by
  obtain ⟨_, hp⟩ := h.absorb
  obtain ⟨_, hpi⟩ := h.onceInit
  obtain ⟨_, hpc⟩ := h.onceClosure
  obtain ⟨_, hpl⟩ := h.leafHash
  obtain ⟨_, hph⟩ := h.hashMany
  obtain ⟨_, hpf⟩ := h.keccakF
  obtain ⟨_, hpm⟩ := h.complete
  exact absorb_spec_stack hp hpi hpc hpl hph hpf hpm hcall hcal hms hmc

end

end

#guard_axioms AbsorbCode.of_placed
#guard_axioms AbsorbCode.firstNonce_spec
#guard_axioms AbsorbCode.leafHashIn
#guard_axioms AbsorbCode.absorb_spec

end ProverAsm.Commit.X64.Absorb
