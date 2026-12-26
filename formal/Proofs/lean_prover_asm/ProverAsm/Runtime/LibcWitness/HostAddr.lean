module

public import ProverAsm.Runtime.LibcWitness.Host
public meta import ProverAsm.Runtime.LibcWitness.Host

/-!
# The addresses of the witness host's code

A module of its own: the kernel looks at every directive.
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- No directive is at address `0`. -/
theorem host_addr_ne : ∀ k < Host.prog.length, Host.addrOf k ≠ 0 := by decide +kernel

end ProverAsm.Runtime.LibcWitness

end
