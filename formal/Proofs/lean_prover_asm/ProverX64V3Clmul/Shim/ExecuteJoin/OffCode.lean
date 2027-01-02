module

public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore

/-!
# An address outside the prover's code (x86-64)
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64

@[expose] public section

/-- **The address `a` is not in the prover's own code.** -/
def OffCode [Host] (a : Int64) : Prop := ∀ f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, a ≠ Host.addrOf (k + i)

end

end ProverX64V3Clmul.Shim.ExecuteJoin
