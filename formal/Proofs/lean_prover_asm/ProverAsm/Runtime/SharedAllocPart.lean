module

public import ProverAsm.Runtime.SharedRt
public import ProverAsm.Heavy

/-!
# Part of `SharedAlloc` (x86-64)

Declarations of `ProverAsm.Runtime.SharedAlloc`:
`plainView`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

section
variable [Kraken.Labels] {rt : Runtime} {S n : Nat} {r r' : RtState} {H : BitVec 64 → Prop} {m m' : MachineData}
  {p : BitVec 64} {Sh : Shared}

/-- The state `r` there. -/
noncomputable abbrev plainView (r : RtState) (H : BitVec 64 → Prop) : RtState := view r H fun _ ↦ False

end

end

end ProverAsm.Runtime
