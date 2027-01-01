module

public import ProverAsm.Runtime.X64.StageStop
public import ProverX64V3Clmul.Runtime.SetupStopIn

/-!
# Possible runs, and a null answer as a fact of the state at the call's return

- `Runs.reaches`: a run of the proofs (`Runs`) is a possible run of the statement (`Reaches`).
- `eventually_reaches`: a run that surely ends in `Q` ends there at a state that it reaches.
- `NullFrom s0 l r`: at `r` the function `l` has just returned `0`, for a call that a possible run from `s0` makes. A proof carries it from
  the call's return to the stop, where it is the cause that `StageStop` asks for (`NullFrom.answered`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)

public section

variable [Host] {s0 a b c : MachineState}

/-- A run of the proofs is a possible run of the statement. -/
theorem Runs.reaches {x y : MachineState} (h : Runs Host.exe x y) : Reaches x y := by
  induction h with
  | refl a => exact .refl a
  | step _ h2 h3 _ ih => exact .step h2 h3 ih

theorem Reaches.trans (h : Reaches a b) (h' : Reaches b c) : Reaches a c := by
  induction h with
  | refl a => exact h'
  | step h1 h2 _ ih => exact .step h1 h2 (ih h')

/-- A run that surely ends in `Q` ends there at a state that it reaches. -/
theorem eventually_reaches {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q a) :
    Eventually (step1 Host.exe) (fun s ↦ Q s ∧ Reaches a s) a :=
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ h ↦ ⟨h.1, Runs.reaches h.2⟩

/-- **At `r` the function `l` has just returned `0`** in RAX, for a call that a possible run from `s0` makes and that returns to `r`'s
program counter. -/
@[expose] def NullFrom (s0 : MachineState) (l : Label) (r : MachineState) : Prop :=
  ∃ c, CallsAt s0 l r.pc c ∧ Reaches c r ∧ rspOf r.data = rspOf c.data + 8#64 ∧ reg r.data .rax = 0

/-- **A null answer is the cause of a stop that the run reaches from it.** -/
theorem NullFrom.answered {l : Label} {r st : MachineState} (h : NullFrom s0 l r) (hr : Reaches r st) :
    AnsweredVia s0 l r.pc (· = 0) (fun _ _ ↦ True) st := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  exact ⟨c, r, hc, h1, rfl, h2, h3, trivial, hr⟩

/-- **A named stop from a null answer**: the site is a call of the stage, and the run is at its exit. -/
theorem NullFrom.stop {l : Label} {r st : MachineState} {G : Stage} {exit : MachineState → Prop} (h : NullFrom s0 l r)
    (hs : LibSite.c l r.pc exit ∈ G.libs) (hr : Reaches r st) (he : exit st) : StageStop G s0 st :=
  .lib hs he (h.answered hr)

end

end ProverAsm.Runtime
