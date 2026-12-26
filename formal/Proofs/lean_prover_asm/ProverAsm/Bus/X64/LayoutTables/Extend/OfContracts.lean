module

public import ProverAsm.Bus.X64.LayoutTables.Extend.OfAlloc
import ProverAsm.Heavy

/-!
# The verifier's `do_reserve_and_handle` and `spec_extend` from the runtime's contracts

`verifierReserve_of_contracts` and `spec_extend_of_contracts`: `verifierReserveSpec` and
`spec_extend_of_alloc` with the allocator and `memcpy` from `Contracts rt S0 tb cell off`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {k kr kf : Nat} {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **The verifier's `do_reserve_and_handle`** from the runtime's contracts, for elements of at
least two bytes. -/
theorem verifierReserve_of_contracts {size : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) (hsize : 2 ≤ size) :
    VerifierReserveSpec rt S size := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact verifierReserveSpec hp hpf hmal hre hS hsize

/-- **`spec_extend`** from the runtime's contracts and the placed code. -/
theorem spec_extend_of_contracts {kc : Nat}
    (hp : Placed ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code k)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code kr)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldEGlobal.code kc)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) : SpecExtendSpec rt S := by
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, hre, -⟩ := hc
  exact spec_extend_of_alloc hp hpr hpf hpc hmal hre hcpy hS

end

#guard_axioms verifierReserve_of_contracts
#guard_axioms spec_extend_of_contracts

end ProverAsm.Bus.X64.LayoutTables.Extend
