module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Spec
public import ProverAsm.Bus.X64.LayoutTables.Extend.Exit
public import ProverAsm.Bus.X64.LayoutTables.ReserveVerifier
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `spec_extend` from the allocator's contracts

`spec_extend_spec` (`Exit.lean`) takes the contracts of `do_reserve_and_handle` and `clone_subtree`.
`spec_extend_of_alloc` proves both: the first by `verifierReserveSpec`, whose frames and
`finish_grow`'s take 128 bytes above the allocator's `Sa`, the second by `Clone.clone_subtree_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`spec_extend` meets its contract**, from the contracts of `malloc`, `realloc` and `memcpy` at
`Sa` bytes of stack, with `Sr ≥ Sa + 128` bytes for its callees. -/
theorem spec_extend_of_alloc [Host] {k kr kf kc : Nat}
    (hp : Placed ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code k)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code kr)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldEGlobal.code kc) {rt : Runtime} {Sa Sr : Nat}
    (hmal : MallocSpec rt Sa) (hre : ReallocSpec rt Sa) (hcpy : MemcpySpec Sa)
    (hS : Sa + 128 ≤ Sr) : SpecExtendSpec rt Sr :=
  spec_extend_spec hp (verifierReserveSpec hpr hpf hmal hre hS (by decide))
    (Clone.clone_subtree_spec hpc (hmal.up (by omega)) (hcpy.up (by omega)))

#guard_axioms spec_extend_of_alloc

end

end ProverAsm.Bus.X64.LayoutTables.Extend
