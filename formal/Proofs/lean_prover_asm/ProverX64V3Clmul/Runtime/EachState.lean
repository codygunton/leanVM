module

public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverAsm.Runtime.X64.MaskedHost
public import Elf.X64.Sym.AccFrame

/-!
# Each state of a run (x86-64)

`Eventually` says where a run ends, and not what is true before. Here a property of each state of a run (`Runs`) follows from an `Eventually` whose steps are checked:

- `runs_within`: a run whose steps write only the bytes `Wr`, and then stay in one state, has the other bytes as they were in each of its states;
- `runs_off`: a run whose steps start at no address of `ExitAt M`, and then stay in one state, is at none of these addresses before that state.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-- **Each state of a run has `I`, or it comes after a state with `P`**, where each run surely gets to `P` by states with `I`. -/
theorem each_state {exe : Executable} {I P : MachineState → Prop} {s : MachineState} (h : Eventually (fun s Q ↦ I s ∧ _root_.step1 exe s Q) P s) :
    ∀ {st}, Runs exe s st → I st ∨ ∃ p, P p ∧ Runs exe p st := by
  induction h with
  | done s hp => exact fun hr ↦ .inr ⟨s, hp, hr⟩
  | step s mid hs _ ih =>
    intro st hr
    cases hr with
    | refl => exact .inl hs.1
    | step _ _ h3 h4 => exact ih _ (h3 _ hs.2) h4

/-- **A run from a state whose step leads to itself** is in that state. -/
theorem runs_fixed {exe : Executable} {p st : MachineState} (hr : Runs exe p st) (h : _root_.step1 exe p (· = p)) : st = p := by
  induction hr with
  | refl => rfl
  | step _ _ h3 _ ih =>
    have e := h3 _ h
    subst e
    exact ih h

variable [Host] {P : MachineState → Prop} {s st : MachineState}

private theorem within_inv {Rd Wr : BitVec 64 → Prop} {d0 : DataMem} (h : Eventually (step1Acc Rd Wr Host.exe) P s) :
    SameOutside d0 s.data.dmem Wr →
      Eventually (fun s Q ↦ SameOutside d0 s.data.dmem Wr ∧ _root_.step1 Host.exe s Q) (fun st ↦ P st ∧ SameOutside d0 st.data.dmem Wr) s := by
  induction h with
  | done s hp => exact fun h0 ↦ .done _ ⟨hp, h0⟩
  | step s mid hs _ ih =>
    exact fun h0 ↦ .step _ _ ⟨h0, (step1Acc_frame hs).all⟩ fun s' h' ↦ ih s' h'.1 fun p hp ↦ (h'.2 p hp).trans (h0 p hp)

/-- **Each state of a run that writes only `Wr` up to a state with `P`** has the other bytes of the start, or it comes after such a state, which has them. -/
theorem runs_past {Rd Wr : BitVec 64 → Prop} (h : Eventually (step1Acc Rd Wr Host.exe) P s) (hr : Runs Host.exe s st) :
    SameOutside s.data.dmem st.data.dmem Wr ∨ ∃ p, (P p ∧ SameOutside s.data.dmem p.data.dmem Wr) ∧ Runs Host.exe p st :=
  each_state (within_inv (d0 := s.data.dmem) h fun _ _ ↦ rfl) hr

/-- **Each state of a run that writes only `Wr`** has the other bytes of the start, where the run ends in a state that it does not leave. -/
theorem runs_within {Rd Wr : BitVec 64 → Prop} (h : Eventually (step1Acc Rd Wr Host.exe) P s) (hP : ∀ p, P p → _root_.step1 Host.exe p (· = p)) (hr : Runs Host.exe s st) :
    SameOutside s.data.dmem st.data.dmem Wr := by
  rcases runs_past h hr with h | ⟨p, ⟨hp, h⟩, hr⟩
  · exact h
  · rw [runs_fixed hr (hP p hp)]
    exact h

/-- **Each state of a run that does not start a step at `ExitAt M`** is not there, or it is the last state. -/
theorem runs_off {M : Nat → Prop} (hb : s.data.fsBase = Host.tp) (h : Eventually (stepOff M) P s) (hP : ∀ p, P p → _root_.step1 Host.exe p (· = p)) (hr : Runs Host.exe s st) : ¬ ExitAt M st.pc ∨ P st := by
  rcases each_state (I := fun s ↦ ¬ ExitAt M s.pc) (eventually_unguard hb h) hr with h | ⟨p, hp, hr⟩
  · exact .inl h
  · rw [runs_fixed hr (hP p hp)]
    exact .inr hp

end

#guard_axioms each_state
#guard_axioms runs_within
#guard_axioms runs_off

end ProverX64V3Clmul.DispKit
