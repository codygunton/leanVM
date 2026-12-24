module

public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import ProverAsm.Runtime.X64.RawVecAlloc

/-!
# The verifier's `do_reserve_and_handle` meets `VerifierReserveSpec`

`verifierReserveSpec` proves `VerifierReserveSpec` from the allocator's contracts
(`Runtime/X64/ReserveVerifier.lean`), and `verifierReserveSpecAlloc` its form when only an
allocation failure may stop the run (`SpecOrAlloc`, `ReservePreForAlloc`, `ReservePostForAlloc`), for
elements of `2` to `1024` bytes.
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
    (hsize : 2 ≤ size) : VerifierReserveSpec rt S size := fun σ h =>
  ((ProverAsm.Runtime.X64.ReserveVerifier.reserve_verifier_spec_he hp hpf hmal hre hS hsize σ h).post_mono
    fun _ _ => ProverAsm.Runtime.X64.Reserve.ReservePostR.toFor).toStop

/-- **`VerifierReserveSpec` when only an allocation failure may stop the run**, for elements of `2`
to `1024` bytes, from the allocator's contracts (`RawVecAlloc.reserve_verifier_spec_alloc`). -/
theorem verifierReserveSpecAlloc [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S)
    (hsize : 2 ≤ size) (hsz : size ≤ 1024) :
    ∀ σ h, SpecOrAlloc (Kraken.label! verifierReserveLabel)
      (fun m ↦ ReservePreForAlloc size 8 false rt S σ h m ∧ (reg m .rcx).toNat = size)
      (ReservePostForAlloc size 8 rt S σ h) := fun σ h =>
  ProverAsm.Runtime.X64.RawVecAlloc.reserve_verifier_spec_alloc hp hpf hmal hre hS hsize hsz σ h

end

end ProverAsm.Bus.X64.LayoutTables
