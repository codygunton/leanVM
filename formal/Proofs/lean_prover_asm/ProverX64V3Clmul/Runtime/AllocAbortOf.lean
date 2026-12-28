module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# The stop of a failed allocation ends the process (x86-64)

`AllocAbort.of_stop`: `AllocStop`, the stop of the shared proofs in `ProverAsm/Runtime/X64`, is `AllocAbort`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **A failed allocation's stop ends the process.** -/
theorem AllocAbort.of_stop [Kraken.Labels] {st : MachineState} (h : AllocStop st) : AllocAbort st :=
  h.elim .of_alloc fun h ↦ .of_raw h.1 h.2

end

end ProverX64V3Clmul.Runtime
