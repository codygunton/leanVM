module

public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# The library's calls that one run makes

`Seen` relates the state at a call's entry and the state at its return for any call, also one that no run makes. So a failure in `Seen` is not yet a failure in the run that stops.

- `MadeCall s0 l m m'`: the run from `s0` is at the entry of `l` with `m`, and from there it goes to the return address with `m'`.
- `Seen.inRun V s0`: the calls of `V` that the run from `s0` makes. `Refused`, `OpenFailed` and `ReadFailed` of it name a call that failed in this run.
  No clause relates the call to a later state: that it came before a given stop is not said.
- `LibcIn s0 R S e V`: `V` is so, for a library with `HrkLibc`. A walk may then also end in a state that the run from `s0` does not reach (`call_tied`); at the end
  this part is gone (`eventually_tied`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs RunsBy eventually_runsBy)

@[expose] public section

/-- **A call of `l` that the run from `s0` makes**: it is at the entry with `m`, and goes from there to the call's return address with `m'`. -/
def MadeCall [Host] (s0 : MachineState) (l : Label) (m m' : MachineData) : Prop :=
  Runs Host.exe s0 ⟨m, Kraken.label! l⟩ ∧ Runs Host.exe ⟨m, Kraken.label! l⟩ ⟨m', retOf m⟩

/-- **The calls of `V` that the run from `s0` makes.** -/
def Seen.inRun [Host] (V : Seen) (s0 : MachineState) : Seen where
  getrandom m m' := V.getrandom m m' ∧ MadeCall s0 "getrandom" m m'
  syscall m m' := V.syscall m m' ∧ MadeCall s0 "syscall" m m'
  read m m' := V.read m m' ∧ MadeCall s0 "read" m m'
  open64 m m' := V.open64 m m' ∧ MadeCall s0 "open64" m m'

/-- `V` is the calls that the run from `s0` makes of a library with `HrkLibc`. -/
def LibcIn [Host] (s0 : MachineState) {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (V : Seen) : Prop :=
  ∃ W : Seen, HrkLibc R S e W ∧ V = W.inRun s0

end

public section

variable [Host] {s0 st st' : MachineState} {V : Seen} {e : BitVec 64} {m : MachineData}

/-- A run from `st` ends in a state that the run from `s0` reaches through `st`, or in one that it does not reach. -/
theorem call_tied {Q : MachineState → Prop} (h : Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Q st' ∧ Runs Host.exe s0 st ∧ Runs Host.exe st st') ∨ ¬ Runs Host.exe s0 st') st := by
  by_cases hr : Runs Host.exe s0 st
  · exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ h ↦ .inl ⟨h.1, hr, h.2⟩
  · exact .done _ (.inr hr)

/-- The call that `call_tied` names. -/
theorem madeCall {l : Label} (h1 : st.pc = Kraken.label! l) (h2 : st'.pc = retOf st.data) (h : Runs Host.exe s0 st ∧ Runs Host.exe st st') :
    MadeCall s0 l st.data st'.data := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨m', pc'⟩ := st'
  obtain rfl : pc = _ := h1
  obtain rfl : pc' = _ := h2
  exact h

/-- **A call of the library inside a walk**: the walk goes on from the return of a call that the run from `s0` makes. A state that this run does not reach is an end (`hno`). -/
theorem call_bind {l : Label} {Q Q' : MachineState → Prop} (hl : st.pc = Kraken.label! l) (h : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ Q st') st)
    (hno : ∀ st', ¬ Runs Host.exe s0 st' → Q' st')
    (cont : ∀ st', st'.pc = retOf st.data → Q st' → MadeCall s0 l st.data st'.data → Eventually (step1 Host.exe) Q' st') : Eventually (step1 Host.exe) Q' st :=
  Eventually.bind (call_tied (s0 := s0) h) fun _ h ↦ h.elim (fun ⟨⟨h1, h2⟩, h3⟩ ↦ cont _ h1 h2 (madeCall hl h1 h3)) fun h ↦ .done _ (hno _ h)

theorem randFailed_inRun {v : Nat} {f : BitVec 64} (h : RandFailed (V.inRun s0) e v f) : RandFailed V e v f :=
  let ⟨m, m', h1, h2⟩ := h
  ⟨m, m', h1.imp (.imp_left And.left) (.imp_left And.left), h2⟩

theorem refused_inRun (h : Refused (V.inRun s0) e) : Refused V e :=
  let ⟨v, f, h1, h2⟩ := h
  ⟨v, f, randFailed_inRun h1, h2⟩

theorem openFailed_inRun (h : OpenFailed (V.inRun s0) e) : OpenFailed V e :=
  let ⟨m, m', h1, h2⟩ := h
  ⟨m, m', h1.1, h2⟩

theorem readFailed_inRun (h : ReadFailed (V.inRun s0) e) : ReadFailed V e :=
  let ⟨m, m', h1, h2⟩ := h
  ⟨m, m', h1.1, h2⟩

theorem noDevice_inRun (h : NoDevice (V.inRun s0) e m) : NoDevice V e m :=
  ⟨h.1.imp_right fun ⟨v, f, h1, h2⟩ ↦ ⟨v, f, randFailed_inRun h1, h2⟩, h.2.imp openFailed_inRun readFailed_inRun⟩

end

#guard_axioms call_bind

end ProverAsm.Runtime.Hrk
