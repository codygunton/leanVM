module

public import Init.Data.UInt.Basic

/-!
# The FS base of the model's thread

`modelTp`: the thread pointer that the model hosts and their states name. It is not `0`, and it is not the base of a recorded run. So an example on these hosts shows that the premise `fsBase = Host.tp` can hold at a base that no proof has fixed.
-/

namespace ProverAsm.Runtime.LibcWitness

/-- The FS base: the end of the calling thread's block of thread-local storage (`tlsBase`, 160 bytes), as on x86-64. -/
@[expose] public def modelTp : UInt64 := 0x300000A0

end ProverAsm.Runtime.LibcWitness
