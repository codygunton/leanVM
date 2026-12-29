module

public import ProverAsm.Runtime.Mono

/-!
# A runtime with another budget

Declaration of `ProverAsm.Runtime.X64.Budget`: `Runtime.withBudget`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The runtime `rt` whose calls in a claim have `b` bytes of stack. -/
def Runtime.withBudget (rt : Runtime) (b : Nat) : Runtime := { rt with budget := b }

end

end ProverAsm.Runtime
