module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.LibcWitness.AnyHost
public import ProverAsm.Runtime.LibcWitness.Together
import ProverAsm.Heavy

/-!
# The witness's `bcmp` meets the contract with the direction flag

The witness library's `bcmp` (`Code.lean`) is a byte loop without `cld` or `std`, so it keeps the flag.

- `bcmpDf_spec`: it meets `BcmpSpecDf` on a host where every step keeps the flag.
- `bcmpDf_anyHost`: on each host that places the library, whatever else the host has.
- `contracts_bcmpDf`: on the witness host, with all of `Contracts`. So the two are consistent.

**This `bcmp` is the model's.** It is not the `bcmp` of the C library that a consumer links. For that function the
contract is trusted, as before: the System V ABI asks for the flag clear at the entry and at the return.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime

attribute [local instance] ProverAsm.Runtime.LibcWitness.host

public section

/-- **`bcmp` meets the contract with the flag**, on a host where every step keeps the flag. -/
theorem bcmpDf_spec [Host] {k S : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) :
    BcmpSpecDf S :=
  spec_df' hdf (fun _ h ↦ h.2.df) fun m hm ↦ bcmp_spec hp m hm.1

/-- **On each host that places the library.** -/
theorem bcmpDf_anyHost [h : Host] {k S : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) : BcmpSpecDf S := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have b : @BcmpSpecDf (stripZmmsDfHost h) S :=
    @bcmpDf_spec (stripZmmsDfHost h) _ _ _ (hp.toStripZmmsDf hno) (dfKept_stripZmmsDf h)
  unfold BcmpSpecDf at b
  rw [hL] at b
  exact spec_of_strip b

/-- **On the witness host, with the runtime's contracts.** -/
theorem contracts_bcmpDf {B S : Nat} (hB : B ≤ S) :
    Contracts (wrt B) S (BitVec.ofNat 64 tlsBase) widCell 0 ∧ BcmpSpecDf S := by
  obtain ⟨_, hp⟩ := host_libc
  exact ⟨contracts_hold hB, bcmpDf_spec hp host_dfKept⟩

end

#guard_axioms bcmpDf_spec
#guard_axioms bcmpDf_anyHost
#guard_axioms contracts_bcmpDf

end ProverAsm.Runtime.LibcWitness
