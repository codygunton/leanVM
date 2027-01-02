module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# A runtime under which the hole is unmapped

`HoleOff rt`: in each state of `rt` no byte of the hole is data memory. A function's proof has the runtime's invariant at every point, so with this one premise on the runtime
the hole's fact is there at every point too: no callee has to say that it leaves the hole alone.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- **The hole is unmapped in every state of the runtime.** -/
@[expose] public def HoleOff (rt : Runtime) : Prop := ∀ σ d, rt.Inv σ d → HoleUnmapped d

end ProverAsm.Runtime
