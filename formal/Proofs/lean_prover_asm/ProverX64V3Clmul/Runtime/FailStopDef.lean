module

public import Elf.X64.Sym.Walk
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# Part of `FailStop` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.FailStop`:
`FailStop`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **A failed allocation ends the process, or, where `F` holds, an allocation failure's entry.** -/
def FailStop [Kraken.Labels] (F : Prop) (st : MachineState) : Prop := AllocAbort st ∨ F ∧ AtAllocFailure st

end

end ProverX64V3Clmul.Runtime
