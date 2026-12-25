module

public import Bridge.ProverAsm.Statement.Runtime

/-!
# What `hashmap_random_keys` writes, at an entry

The setups' image facts themselves are the statement's (`Statement/Runtime/Setup.lean`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The bytes `hrkWrites` names mapped, not wrapping, off the stack `S` and none of the runtime's memory. -/
def HrkStatics [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)

end

end ProverAsm.Runtime
