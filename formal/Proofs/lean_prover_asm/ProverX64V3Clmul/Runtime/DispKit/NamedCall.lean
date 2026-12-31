module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
import ProverAsm.Heavy

/-!
# A run with one call of a callee named, or none: what is before and after the named call (x86-64)

`Eventually Q st` forgets which states a run passes. `NamedCall` keeps two of them: the callee's entry and its return.

- **`NamedCall Call Stp Back X st`**: each run from `st` comes to `X none` with no such call named (this does not say that the run had none), or to the callee's entry `s` (`Call`). From `s` it comes to a stop in `Stp`, or to the return `e` with `Back s e g`; and from `e` to `X (some (s, e, g))`. So `X` speaks of the named call, and the three states are in this
  order;
- `NamedCall.pre`, `NamedCall.bind`: steps before it and after it. After a named call the rest is a plain `Eventually`: the record does not name a second call, and does not exclude one;
- `NamedCall.map`: other facts of the call and of the end; **`NamedCall.eventually`**: the plain statement.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

/-- **From `st`, with at most one call named.** `Call`: the callee's entry. `Back s e g`: the return `e` of the call at `s`, with the data `g`. `Stp`: the stops inside the call. `X o`: the end; `o` is the named call; `none`: no call is named. -/
def NamedCall [Host] {γ : Type} (Call Stp : MachineState → Prop) (Back : MachineState → MachineState → γ → Prop) (X : Option (MachineState × MachineState × γ) → MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun s ↦ X none s ∨ Call s ∧ Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ ∃ g, Back s e g ∧ Eventually (step1 Host.exe) (X (some (s, e, g))) e) s) st

end

public section

variable [Host] {γ γ' : Type} {Call Call' Stp P Q : MachineState → Prop} {Back : MachineState → MachineState → γ → Prop} {Back' : MachineState → MachineState → γ' → Prop} {X Y : Option (MachineState × MachineState × γ) → MachineState → Prop}
  {X' : Option (MachineState × MachineState × γ') → MachineState → Prop} {st : MachineState}

/-- With no call named. -/
theorem NamedCall.none (h : Eventually (step1 Host.exe) (X Option.none) st) : NamedCall Call Stp Back X st := h.mono fun _ ↦ .inl

/-- Steps before it. -/
theorem NamedCall.pre (h : Eventually (step1 Host.exe) P st) (hP : ∀ s, P s → NamedCall Call Stp Back X s) : NamedCall Call Stp Back X st := h.bind hP

/-- **Steps after it.** -/
theorem NamedCall.bind (h : NamedCall Call Stp Back X st) (h0 : ∀ s, X Option.none s → NamedCall Call Stp Back Y s) (h1 : ∀ c s, X (some c) s → Eventually (step1 Host.exe) (Y (some c)) s) : NamedCall Call Stp Back Y st :=
  Eventually.bind h fun s hs ↦ hs.elim (h0 s) fun ⟨hc, h⟩ ↦ .done _ (.inr ⟨hc, h.mono fun _ he ↦ he.imp_right fun ⟨g, hb, hx⟩ ↦ ⟨g, hb, hx.bind (h1 _)⟩⟩)

/-- Other facts of the call and of the end. -/
theorem NamedCall.map (h : NamedCall Call Stp Back X st) (h0 : ∀ s, X Option.none s → X' Option.none s) (hC : ∀ s, Call s → Call' s)
    (hB : ∀ s e g, Back s e g → ∃ g', Back' s e g' ∧ ∀ q, X (some (s, e, g)) q → X' (some (s, e, g')) q) : NamedCall Call' Stp Back' X' st :=
  Eventually.mono h fun s hs ↦ hs.imp (h0 s) fun ⟨hc, h⟩ ↦ ⟨hC s hc, h.mono fun e he ↦ he.imp_right fun ⟨g, hb, hx⟩ ↦
    let ⟨g', hb', hx'⟩ := hB s e g hb; ⟨g', hb', hx.mono hx'⟩⟩

/-- Weaker ends. -/
theorem NamedCall.mono (h : NamedCall Call Stp Back X st) (hX : ∀ o s, X o s → Y o s) : NamedCall Call Stp Back Y st := h.map (hX _) (fun _ h ↦ h) fun _ _ g hb ↦ ⟨g, hb, hX _⟩

/-- **What each run comes to, with the call forgotten.** -/
theorem NamedCall.eventually (h : NamedCall Call Stp Back X st) (h0 : ∀ s, X Option.none s → Q s) (hS : ∀ s, Stp s → Q s) (hX : ∀ s e g q, Back s e g → X (some (s, e, g)) q → Q q) : Eventually (step1 Host.exe) Q st :=
  Eventually.bind h fun s hs ↦ hs.elim (fun h ↦ .done _ (h0 s h)) fun ⟨_, h⟩ ↦ h.bind fun e he ↦ he.elim (fun h ↦ .done _ (hS e h)) fun ⟨g, hb, hx⟩ ↦ hx.mono fun q ↦ hX s e g q hb

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.NamedCall.bind
#guard_axioms ProverX64V3Clmul.DispKit.NamedCall.eventually
#guard_axioms ProverX64V3Clmul.DispKit.NamedCall.none
#guard_axioms ProverX64V3Clmul.DispKit.NamedCall.pre
#guard_axioms ProverX64V3Clmul.DispKit.NamedCall.map
#guard_axioms ProverX64V3Clmul.DispKit.NamedCall.mono
