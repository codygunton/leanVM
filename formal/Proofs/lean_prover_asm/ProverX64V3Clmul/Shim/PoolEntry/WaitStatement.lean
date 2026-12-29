module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverX64V3Clmul.Runtime.HoleRt

/-!
# The wait of a dispatch, the statement

`P05Wait` is `drain`'s contract at each budget from `S` to `Sw`. `P05HoleWait` is the same for the runtime that owns the
hole.
-/

namespace Wave0.Runtime

open ProverAsm.Runtime

@[expose] public section

/-- The wait of a dispatch on the pool: the contract of the machine for `drain`, at each budget of the workers. It
ends at the wait's cut in the caller, not at `drain`'s return. -/
def P05Wait [Host] (rt : Runtime) (S Sw : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ Sj, S ≤ Sj → Sj ≤ Sw → DrainSpecMachine rt Sj cell off

/-- The same wait for the runtime that owns the hole. It is no further assumption on the pinned `drain`:
`P05Wait` gives it. -/
def P05HoleWait [Host] (rt : Runtime) (Sr Sw : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (d₀ : DataMem) Sd, Sr ≤ Sd → Sd ≤ Sw →
    DrainSpecMachine (ProverX64V3Clmul.Runtime.holeRt rt d₀) Sd cell off

end

end Wave0.Runtime
