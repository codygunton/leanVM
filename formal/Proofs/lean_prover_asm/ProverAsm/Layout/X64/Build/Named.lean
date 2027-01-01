module

public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Runtime.X64.StageStop
public import ProverX64V3Clmul.Runtime.SetupStopIn

/-!
# The build's stops with their causes: the kit

The build's walks stop in a parameter `Stp`; `StopOk Stp a` says what it must hold: every failed allocation
(`FailStop`), which carries no cause. `StopOkC G Stp a` asks less of `Stp`: a failed allocation of one of the
stage `G`'s calls (`GaveVia`: the call at `c` that is no stop itself, its failing answer at its return `r`, the run
on from there), so `Stp` can name the call (`StageStop`). The walks give the call's state, as `POOL`'s setup does for
`PoolInitEnd` (`CallGave`):

- at the call, `c` is a stop of `Stp` (the run stops there) or it is not (`¬ Stp c`, kept for the cause);
- the callee's contract gives the run from `c` to its return (`Spec.runs`), the walk from there the run to the stop.

`named_stopOkC`: with `Stp` the named stops of `G` from `s0` or a state that no run from `s0` reaches, the arguments'
facts give `StopOkC`; `untie` takes the second kind away at the end, as `Cx.nest_untie` does.
`StopOkC.of_stopOk`: `StopOk` gives it, for a stage whose calls all end at `FailStop`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs RunsBy eventually_runsBy)

@[expose] public section

variable [Host]

/-- **The call at `c` of the stage's call `s` failed, and the run went on to `st`**: `c` is at `s.callee`'s entry with
the return address `s.ret`; a run comes to its return `r` with a failing answer for its reason (`s.why`), and a run
from there to `st`. -/
def GaveVia (s : LibSite) (c r st : MachineState) : Prop :=
  c.pc = Kraken.label! s.callee ∧ retOf c.data = s.ret ∧ Runs Host.exe c r ∧ r.pc = s.ret ∧
    rspOf r.data = rspOf c.data + 8#64 ∧ s.fails (reg r.data .rax) ∧ s.why c r ∧ Runs Host.exe r st

/-- **What the stops `Stp` of a run of the build hold, with the failed call named**: a failed call of the stage `G`
at a state that is no stop, and the panics as in `StopOk`. -/
class StopOkC (G : Stage) (Stp : MachineState → Prop) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop
    extends PanicOk Stp a where
  fail : ∀ s ∈ G.libs, ∀ c r st, ¬ Stp c → GaveVia s c r st → s.exit st → Stp st

end

public section

variable [Host] {G : Stage} {Stp : MachineState → Prop} {a : ProverAsm.Contract.Layout.BuildArgs}

/-- A run of the proofs is a possible run of the statement. -/
theorem Runs.reaches {x y : MachineState} (h : Runs Host.exe x y) : Reaches x y := by
  induction h with
  | refl a => exact .refl a
  | step _ h2 h3 _ ih => exact .step h2 h3 ih

/-- **`StopOk` gives `StopOkC`** for a stage whose calls all end at a failed allocation: it asks more of `Stp`. -/
theorem StopOkC.of_stopOk [h : StopOk Stp a] (hx : ∀ s ∈ G.libs, ∀ st, s.exit st → FailStop st) :
    StopOkC G Stp a :=
  { panic := h.panic, fail := fun s hs _ _ st _ _ he ↦ h.fail st (hx s hs st he) }

/-- **The named stops of `G` from `s0`, or a state that no run from `s0` reaches, meet `StopOkC`**, with the facts of
the arguments that refute the panics. -/
theorem named_stopOkC (s0 : MachineState) (hf : StopFacts a) :
    StopOkC G (fun st ↦ StageStop G s0 st ∨ ¬ Runs Host.exe s0 st) a where
  panic := .inl hf
  fail := fun s hs c r st hc ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ he ↦ by
    by_cases hr : Runs Host.exe s0 st
    · have h0 : Runs Host.exe s0 c := Classical.byContradiction fun hn ↦ hc (.inr hn)
      exact .inl (.lib hs he ⟨c, r, ⟨Runs.reaches h0, h1, h2⟩, Runs.reaches h3, h4, h5, h6, h7, Runs.reaches h8⟩)
    · exact .inr hr

/-- **A contract with the run to its return**: the post also has RSP 8 above, and the run from the entry to the
return. -/
theorem Spec.runs {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec e P Q) :
    Spec e P (fun m m' ↦ Q m m' ∧ rspOf m' = rspOf m + 8#64 ∧ Runs Host.exe ⟨m, e⟩ ⟨m', retOf m⟩) := fun m hm ↦
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (h m hm)).mono fun st ⟨⟨h1, h2, h3⟩, h4⟩ ↦
    ⟨h1, h2, h3, h2, by rw [← h1]; exact h4⟩

/-- **The states that no run from `s0` reaches go**: a run from `s0` ends at a state that it reaches. -/
theorem untie {Q : MachineState → Prop} {s0 : MachineState}
    (h : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ StageStop G s0 st ∨ ¬ Runs Host.exe s0 st) s0) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∨ StageStop G s0 st) s0 :=
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ ⟨h, hr⟩ ↦
    h.imp_right fun h ↦ h.resolve_right fun hn ↦ hn hr

end

#guard_axioms named_stopOkC
#guard_axioms untie

end ProverAsm.Layout.X64.Build
