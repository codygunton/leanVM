module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.Complete.Spec
public import ProverAsm.Commit.X64.LeafHash.Placed

/-!
# `MerkleBuilder::absorb`'s contract at the batch width `4`, its Merkle callees from their placements

`absorb_spec` takes the contracts of `LeafHasher::hash`, `hash_many_from_state_uninit` and `MerkleBuilder::complete`
as premises. Here all three are proved from their pinned code and `keccak_f`'s, placed in the program:

- `absorb_spec_four`: the contract for `S` bytes of stack, from two bounds;
- `absorb_spec_stack`: the same for `absorbStack S0` bytes, where every callee of the runtime has `S0` bytes.

The contracts of `memset`, `memcpy`, `calloc` and `Once::call` stay premises, and so do the placements.
-/

namespace ProverAsm.Commit.X64.Absorb

open ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (hashManyStack leafHashStack)

@[expose] public section

/-- `absorb`'s stack, with `S0` bytes for each callee of the runtime: its frame and `LeafHasher::hash`'s, the deepest
of its callees'. -/
abbrev absorbStack (S0 : Nat) : Nat := leafHashStack S0 + fsz

section
variable [Host] {rt : Runtime} {k ki kc kl kh kf km : Nat}

/-- **`MerkleBuilder::absorb` meets its contract at the batch width `4`** (x86v3's `Lane::WIDTH`), with
`LeafHasher::hash` (placed at `kl`), `hash_many_from_state_uninit` (`kh`), `keccak_f` (`kf`) and
`MerkleBuilder::complete` (`km`) by their proofs. The bound `hS0` is the call of `LeafHasher::hash`, with `S0` bytes for
`memset` and `memcpy`. It covers the calls of `complete`, `hash_many_from_state_uninit` and `memcpy`, which need less;
`hSo` is the call of `OnceLock::initialize`. -/
theorem absorb_spec_four (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Commit.LeafHasherHash.code kl)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf)
    (hpm : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code km) {S S0 So : Nat}
    (hcall : OnceCallSpec rt (So + Once.closureFrame)) (hcal : CallocSpec rt So)
    (hSo : OnceInit.initStack So + fsz ≤ S) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0)
    (hS0 : leafHashStack S0 + fsz ≤ S) : AbsorbSpecTo rt S 4 (ClaimNull (Once.boxCalls kc)) := by
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hph hpf hmc
  have hb : Complete.fsz + hashManyStack S0 ≤ leafHashStack S0 ∧ S0 ≤ leafHashStack S0 := by
    simp only [Complete.fsz, leafHashStack]
    omega
  exact absorb_spec hp (by decide) (by decide) hpi hpc hcall hcal hSo
    (LeafHash.leaf_hash_correct hpl ⟨hhm, hms, hmc⟩) hS0 hhm (by omega) hmc (by omega)
    (Complete.complete_runs hpm hhm le_rfl) (by omega)

/-- **`absorb_spec_four` for `absorbStack S0` bytes**: every callee fits below `absorb`'s frame. -/
theorem absorb_spec_stack (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Commit.LeafHasherHash.code kl)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf)
    (hpm : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code km) {S0 : Nat}
    (hcall : OnceCallSpec rt (S0 + Once.closureFrame)) (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0)
    (hmc : MemcpySpec rt S0) : AbsorbSpecTo rt (absorbStack S0) 4 (ClaimNull (Once.boxCalls kc)) :=
  absorb_spec_four hp hpi hpc hpl hph hpf hpm hcall hcal
    (by
      simp only [absorbStack, OnceInit.initStack, Once.closureFrame, onceFrame, leafHashStack]
      omega) hms hmc le_rfl

end

end

#guard_axioms absorb_spec_four
#guard_axioms absorb_spec_stack

end ProverAsm.Commit.X64.Absorb
