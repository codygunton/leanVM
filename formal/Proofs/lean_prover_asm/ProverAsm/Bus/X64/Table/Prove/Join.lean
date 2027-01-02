module

public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.X64.NullFrom
import ProverAsm.Heavy

/-!
# Stretches of the table sumcheck, one after the other

`stretch_then`: what follows each end of a stretch. `from_at`: a stretch from the place where the run is. `then_at`: the same in a run from an earlier state. `stretch_end`: an end of the whole.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime

set_option Elab.async false

public section

variable [Host] {k i j : Nat} {P Q : MachineData → Prop} {M R : MachineState → Prop}

/-- **A stretch, and what follows each of its ends.** -/
theorem stretch_then (h1 : Stretch k i P M) (h2 : ∀ st, M st → Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k st st') st) : Stretch k i P R := fun m hm ↦
  (eventually_reaches (h1 m hm)).bind fun st ⟨hst, hr⟩ ↦ hst.elim (fun h ↦ (h2 st h).mono fun _ h ↦ h.imp_right fun h ↦ h.up hr (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h) fun h ↦ .done _ (.inr h)

/-- A stretch from the place where the run is. -/
theorem from_at (h : Stretch k j Q R) {st : MachineState} (hst : At k j Q st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k st st') st := by
  obtain ⟨hpc, hq⟩ := hst
  have e : (⟨st.data, Host.addrOf (k + j)⟩ : MachineState) = st := by cases st; exact congrArg _ hpc.symm
  have := h st.data hq
  rwa [e] at this

theorem stretch_end {st : MachineState} (h : R st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k st st') st := .done _ (.inl h)

/-- A stretch from a place where a run from `s0` is. -/
theorem then_at (h : Stretch k j Q R) {s0 st : MachineState} (hr : Reaches s0 st) (hst : At k j Q st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k s0 st') st :=
  (from_at h hst).mono fun _ h ↦ h.imp_right fun h ↦ h.up hr (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h

end

#guard_axioms then_at
#guard_axioms stretch_then

end ProverAsm.Bus.X64.Table.Prove
