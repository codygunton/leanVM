import ProverAsm.Commit.X64.Absorb.Placed
import ProverAsm.Heavy

/-!
# C2.07:absorb: the landed statement as the target

No text was fixed in advance for C2.07:absorb. `Deployment.C2.Target.<name>` repeats the statement of the landed theorem
of the same name (`absorb_spec_stack`), which proves it (`<name>_holds`).
-/

namespace Deployment.C2.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle

/-- C2.07:absorb. The text was not fixed in advance: it repeats the landed statement.

Width-4 absorb composed with its placed callees. The branch's strict check does not establish the Keep caller or its
runtime.

The statement covers it: with its callees placed and the runtime's `Once`, `calloc`, `memset` and `memcpy` contracts,
`AbsorbSpecTo` for four lanes; it says nothing of the Keep caller.

The contract names its stops. A run stops at the null answer of the `calloc` of the flags' closure
(`ClaimNull (boxCalls kc)`), or on a block that `absorb` does not take: one that is not `Whole`, or one that was absorbed
before (`Claimed`), both by the state at the call. `AbsorbSpec`, which allows any stop, follows (`AbsorbSpecTo.spec`). -/
def absorb_spec_stack [Host] : Prop :=
  ∀ (rt : Runtime) k ki kc kl kh kf km S0,
    Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k →
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki →
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc →
    Placed ProverX64V3Clmul.Commit.LeafHasherHash.code kl →
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh →
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf →
    Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code km →
    OnceCallSpec rt (S0 + ProverAsm.Commit.X64.Once.closureFrame) → CallocSpec rt S0 → MemsetSpec rt S0 →
    MemcpySpec rt S0 → ProverAsm.Commit.X64.Absorb.AbsorbSpecTo rt (ProverAsm.Commit.X64.Absorb.absorbStack S0) 4
      (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc))

/-- C2.07:absorb, by the landed `absorb_spec_stack`. -/
theorem absorb_spec_stack_holds [Host] : Deployment.C2.Target.absorb_spec_stack :=
  fun _ _ _ _ _ _ _ _ _ hp hpi hpc hpl hph hpf hpm hcall hcal hms hmc =>
    ProverAsm.Commit.X64.Absorb.absorb_spec_stack hp hpi hpc hpl hph hpf hpm hcall hcal hms hmc

#guard_axioms absorb_spec_stack_holds

end Deployment.C2.Target
