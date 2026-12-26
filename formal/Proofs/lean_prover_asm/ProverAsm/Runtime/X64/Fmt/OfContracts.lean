module

public import ProverAsm.Runtime.X64.Fmt.Spec
import ProverAsm.Heavy

/-!
# `format_inner`'s contract from the runtime's contracts

`formatInner_of_contracts`: `formatInner_spec` with `malloc`, `realloc` and `memcpy` from `Contracts rt S0 tb cell off`.
`format_inner` and its callees use 400 bytes above `S0`, and never less than 416.
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`format_inner`** from the runtime's contracts and the placed code. -/
theorem formatInner_of_contracts [Host] {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}
    (hp : FmtPlaced) (hc : Contracts rt S0 tb cell off) (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) :
    FormatInnerSpec rt S := by
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, hre, -⟩ := hc
  exact formatInner_spec hp hmal hre hcpy hS hS'

end

#guard_axioms formatInner_of_contracts

end ProverAsm.Runtime.X64.Fmt
