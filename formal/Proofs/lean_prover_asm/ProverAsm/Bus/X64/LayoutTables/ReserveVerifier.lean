module

public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import ProverAsm.Runtime.X64.ReserveVerifier
import ProverAsm.Heavy

/-!
# The verifier's `do_reserve_and_handle` meets `VerifierReserveSpec`

`verifierReserveSpec` proves `VerifierReserveSpec` from the allocator's contracts
(`Runtime/X64/ReserveVerifier.lean`), for elements of at least `2` bytes.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.RawVec

public section

/-- **The verifier's `do_reserve_and_handle` meets `VerifierReserveSpec`** for elements of at least
`2` bytes, from the allocator's contracts: the verifier's `finish_grow` takes 80 bytes of stack and
the allocator `Sr`, `do_reserve_and_handle` 48 more. -/
theorem verifierReserveSpec [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S)
    (hsize : 2 ≤ size) : VerifierReserveSpec rt S size := by
  intro σ h m ⟨hpre, hrcx⟩
  refine (ProverAsm.Runtime.X64.ReserveVerifier.reserve_verifier_he hp hpf hmal hre hS hsize σ h m
    hpre hrcx).mono fun st hst => ?_
  rcases hst with ⟨h1, h2, σ', h', hrt, hraw, hcap, hrest⟩ | hstop
  · exact .inl ⟨h1, h2, σ', h', hrt, hraw, hcap.1, hrest⟩
  · exact .inr hstop.1.atStop

#guard_axioms verifierReserveSpec

end

end ProverAsm.Bus.X64.LayoutTables
