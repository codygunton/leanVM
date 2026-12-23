module

public import ProverAsm.Bus.X64.Sort.IpnU.Spec
public import ProverAsm.Bus.X64.Sort.QsU.Spec

/-!
# `ipnsort<usize>`'s contract, its callees placed

`ipnsort_spec_placed`: `IpnU.ipnsort_spec` with `QsU.quicksort_spec` for limits up to `127`, given the placements of
`ipnsort<usize>`, `quicksort<usize>`, `heapsort<usize>` and `median3_rec<usize>`, and `memcpy`'s contract with `Sc`
bytes, `Sc + 1408 + 384 · 128` bytes of stack.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-- **`ipnsort<usize>` meets its contract**, its callees placed, given `memcpy`'s. -/
theorem ipnsort_spec_placed [Host] {rt : Runtime} {S Sc k kQ kH kM : Nat}
    (hp : Placed ProverX64V3Clmul.Std.UsizeLt.code k) (hpQ : Placed ProverX64V3Clmul.Std.UsizeLt4.code kQ)
    (hpH : Placed ProverX64V3Clmul.Std.UsizeLt3.code kH) (hpM : Placed ProverX64V3Clmul.Std.UsizeLt2.code kM)
    (hcpy : MemcpySpec Sc) (hS : Sc + 1408 + 384 * 128 ≤ S) : IpnsortUsizeSpec rt S :=
  ipnsort_spec hp (QsU.quicksort_spec hpQ hpH hpM hcpy 127 S hS)

#guard_axioms ipnsort_spec_placed

end

end ProverAsm.Bus.X64.Sort.IpnU
