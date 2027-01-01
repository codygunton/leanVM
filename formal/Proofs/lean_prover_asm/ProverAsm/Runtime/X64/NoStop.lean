module

public import ProverAsm.Runtime.ClaimIn
import ProverAsm.Heavy

/-!
# A dispatch whose claims do not stop

`stopsOk_none`: the empty set of stops is one that a dispatch may have (`stopsOk_all`: and so is each stop entry). `BarFix.setStop`: what the
pool's bytes must be does not depend on the set of stops.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- **No stop** is a set of stops that a dispatch may have. -/
theorem stopsOk_none [Kraken.Labels] : StopsOk fun _ ↦ False := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩

/-- **Each stop entry** is a set of stops that a dispatch may have. -/
theorem stopsOk_all [Kraken.Labels] : StopsOk AtStop := ⟨fun _ h ↦ h, .inr fun _ h ↦ ⟨resumeUnwindLabel, by decide +kernel, h⟩⟩

/-- `BarFix` does not depend on the dispatch's stops. -/
theorem BarFix.setStop [Kraken.Labels] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {c : Nat} {m : MachineData} {slot priv : BitVec 64 → Prop} {stop stop' : MachineState → Prop} {stk : Nat → BitVec 64}
    {mem : DataMem} (h : BarFix (dispOf rt S T tbs off job cell σ lines c m slot priv stop stk mem)) :
    BarFix (dispOf rt S T tbs off job cell σ lines c m slot priv stop' stk mem) := ⟨h.bar, h.fix, h.got⟩

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.stopsOk_none
