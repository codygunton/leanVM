module

public import ProverAsm.Bus.X64.Sort.IpnUE.Spec
public import ProverAsm.Bus.X64.Sort.QsUE.Spec

/-!
# `ipnsort<(usize, F192)>`'s contract, its callees placed

`ipnsort_spec_placed`: `IpnUE.ipnsort_spec` with `QsUE.quicksort_spec` for limits up to `127`, given the placements of
the five functions of `transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key`, with `1664 + 96 · 128`
bytes of stack. The sort calls nothing else. `Witness/SortPcs` has a state in its precondition
(`ipnsortUsizeE_pre`).
-/

namespace ProverAsm.Bus.X64.Sort.IpnUE

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-- **`ipnsort<(usize, F192)>` meets its contract**, its callees placed. -/
theorem ipnsort_spec_placed [Host] {rt : Runtime} {S k kQ kS kH kM : Nat}
    (hp : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure0.code k)
    (hpQ : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05.code kQ)
    (hpS : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03.code kS)
    (hpH : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure04.code kH)
    (hpM : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure02.code kM)
    (hS : 13952 ≤ S) : IpnsortUsizeESpec rt S :=
  ipnsort_spec hp (QsUE.quicksort_spec hpQ hpS hpH hpM 127 S (by omega))

#guard_axioms ipnsort_spec_placed

end

end ProverAsm.Bus.X64.Sort.IpnUE
