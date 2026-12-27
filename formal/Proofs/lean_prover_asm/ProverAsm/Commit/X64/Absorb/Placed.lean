module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.Complete.Spec
public import ProverAsm.Keccak.X64.HashMany.Spec

/-!
# `MerkleBuilder::absorb`'s contract at the batch width `4`, its Merkle callees from their placements

`absorb_spec` takes the contracts of `MerkleBuilder::complete` and `hash_many_from_state_uninit` as premises. Here
both are proved from their pinned code and `keccak_f`'s, placed in the program:

- `absorb_spec_four`: the contract for `S` bytes of stack, a bound per callee;
- `absorb_spec_stack`: the same for `absorbStack S0` bytes, where every callee of the runtime has `S0` bytes.

The contracts of `memcpy`, `calloc`, `Once::call` and `LeafHasher::hash` stay premises, and so do the placements.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (hashManyStack LeafHashSpec leafHashStack)

@[expose] public section

/-- `absorb`'s stack, with `S0` bytes for each callee of the runtime: its frame and `LeafHasher::hash`'s, the deepest
of its callees'. -/
abbrev absorbStack (S0 : Nat) : Nat := leafHashStack S0 + fsz

section
variable [Host] {rt : Runtime} {k ki kc kh kf km : Nat}

/-- **`MerkleBuilder::absorb` meets its contract at the batch width `4`** (x86v3's `Lane::WIDTH`), with
`hash_many_from_state_uninit` (placed at `kh`), `keccak_f` (`kf`) and `MerkleBuilder::complete` (`km`) by their
proofs. The bound `hS0` is `complete`'s call: `absorb`'s frame, `complete`'s, and
`hash_many_from_state_uninit`'s stack below it with `S0` bytes for `memcpy`. It covers `absorb`'s own calls of
`hash_many_from_state_uninit` and `memcpy`. -/
theorem absorb_spec_four (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (hpi : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hph : Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh)
    (hpf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf)
    (hpm : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code km) {S S0 So Sl : Nat}
    (hcall : OnceCallSpec rt (So + Once.closureFrame)) (hcal : CallocSpec rt So)
    (hSo : OnceInit.initStack So + fsz ≤ S) (hleaf : LeafHashSpec Sl) (hSl : leafHashStack Sl + fsz ≤ S)
    (hmc : MemcpySpec S0) (hS0 : Complete.fsz + hashManyStack S0 + fsz ≤ S) : AbsorbSpec rt S 4 := by
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hph hpf hmc
  exact absorb_spec hp (by decide) (by decide) hpi hpc hcall hcal hSo hleaf hSl hhm (by omega) hmc
    (by simp only [hashManyStack] at hS0; omega) (Complete.complete_spec hpm hhm le_rfl) hS0

/-- **`absorb_spec_four` for `absorbStack S0` bytes**: every callee fits below `absorb`'s frame. -/
theorem absorb_spec_stack (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (hpi : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc)
    (hph : Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh)
    (hpf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf)
    (hpm : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code km) {S0 : Nat}
    (hcall : OnceCallSpec rt (S0 + Once.closureFrame)) (hcal : CallocSpec rt S0) (hleaf : LeafHashSpec S0)
    (hmc : MemcpySpec S0) : AbsorbSpec rt (absorbStack S0) 4 :=
  absorb_spec_four hp hpi hpc hph hpf hpm hcall hcal
    (by simp only [absorbStack, OnceInit.initStack, Once.closureFrame, onceFrame, leafHashStack]; omega) hleaf le_rfl hmc
    (by simp only [absorbStack, Complete.fsz, leafHashStack]; omega)

end

end

#guard_axioms absorb_spec_four
#guard_axioms absorb_spec_stack

end ProverAsm.Commit.X64.Absorb
