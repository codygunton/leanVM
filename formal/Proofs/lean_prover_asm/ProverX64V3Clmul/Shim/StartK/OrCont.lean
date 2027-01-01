module

public import ProverX64V3Clmul.Shim.StartK.OrStop
import ProverAsm.Heavy

/-!
# `RandomState::new` with its continuation

`RandomStateFrom E` says of a call that it returns, or that it is at a stop in `E`. That loses the order of an execution: another branch of the call can come to a state that this execution met before the call. Here a call is used with what follows its return:

- `RandomStateCont Q`: from the call each run comes to `Q`, if it comes to `Q` from each return with the postcondition;
- `RandomStateFrom.cont`: the first form gives the second, for every `Q` that has the stops.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start

@[expose] public section

/-- **`RandomState::new` with its continuation**, for the calls from memory that agrees with `d0` on what `hashmap_random_keys` only reads. -/
def RandomStateCont [Host] (Q : MachineState → Prop) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (d0 : DataMem) : Prop :=
  ∀ σ m, KeysCallPre rt S SM tb σ m → AgreeOn d0 m.dmem hrkReads →
    (∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → KeysCallPost rt S SM tb σ m r.data → Eventually (step1 Host.exe) Q r) →
      Eventually (step1 Host.exe) Q ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩

end

public section

variable [Host] {E Q Q' : MachineState → Prop} {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {d0 : DataMem}

/-- **The contract gives the form with the continuation.** -/
theorem RandomStateFrom.cont (h : RandomStateFrom E rt S SM tb d0) (kE : ∀ s, E s → Q s) : RandomStateCont Q rt S SM tb d0 :=
  fun σ m h1 h2 k ↦ (h σ m ⟨h1, h2⟩).bind fun r h ↦ h.elim (fun h ↦ k r h.1 h.2.1 h.2.2) fun h ↦ .done _ (kE r h)

theorem RandomStateCont.congr (h : RandomStateCont Q rt S SM tb d0) (hQ : ∀ s, Q s ↔ Q' s) : RandomStateCont Q' rt S SM tb d0 :=
  fun σ m h1 h2 k ↦ (h σ m h1 h2 fun r a b c ↦ (k r a b c).mono fun _ ↦ (hQ _).mpr).mono fun _ ↦ (hQ _).mp

end

#guard_axioms RandomStateFrom.cont
#guard_axioms RandomStateCont.congr

end ProverX64V3Clmul.Shim.StartK
