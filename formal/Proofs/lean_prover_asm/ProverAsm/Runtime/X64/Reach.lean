module

public import ProverX64V3Clmul.Runtime.SetupStopIn
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Runtime.X64.StageStop

/-!
# The run from a state, as the statement's `Reaches` (x86-64)

A named stop's cause (`AnsweredVia`, `StageStop`) is a call that a possible run makes (`Reaches`). The proofs' runs
(`Runs`, `eventually_runsBy`) are such runs:

- `Runs.reaches`, `Reaches.trans`, `eventually_reaches`, `AnsweredVia.trans`;
- `Spec.reaches`: a contract with the run from the entry to the return;
- `At2.walkReach`: a walk whose leaves get the run from the walk's start.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)

@[expose] public section

theorem allOf_imp {α : Type} {P Q : α → Prop} (f : ∀ a, P a → Q a) : ∀ {l : List α}, AllOf P l → AllOf Q l
  | [], _ => trivial
  | _ :: _, h => ⟨f _ h.1, allOf_imp f h.2⟩

variable [Host]

/-- A run of the proofs is a possible run of the statement. -/
theorem Runs.reaches {x y : MachineState} (h : Runs Host.exe x y) : Reaches x y := by
  induction h with
  | refl a => exact .refl a
  | step _ h2 h3 _ ih => exact .step h2 h3 ih

/-- Two possible runs, one after the other. -/
theorem Reaches.trans {x y z : MachineState} (h : Reaches x y) (h' : Reaches y z) : Reaches x z := by
  induction h with
  | refl => exact h'
  | step h1 h2 _ ih => exact .step h1 h2 (ih h')

/-- A cause on the run to `st` is one on the run on to `st'`. -/
theorem AnsweredVia.trans {s0 : MachineState} {l : Label} {e : Int64} {C : BitVec 64 → Prop}
    {why : MachineState → MachineState → Prop} {st st' : MachineState} (h : AnsweredVia s0 l e C why st)
    (h' : Reaches st st') : AnsweredVia s0 l e C why st' :=
  let ⟨c, r, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨c, r, h1, h2, h3, h4, h5, h6, h7.trans h'⟩

/-- **A run from `s` ends at a state that `s` reaches.** -/
theorem eventually_reaches {Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∧ Reaches s st) s :=
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ ⟨hq, hr⟩ ↦ ⟨hq, Runs.reaches hr⟩

/-- **A contract with the run to its return**: the post also has RSP 8 above, and the run from the entry to the
return. -/
theorem Spec.reaches {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec e P Q) :
    Spec e P (fun m m' ↦ Q m m' ∧ rspOf m' = rspOf m + 8#64 ∧ Reaches ⟨m, e⟩ ⟨m', retOf m⟩) := fun m hm ↦
  (eventually_reaches (h m hm)).mono fun st ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h2, by rw [← h1]; exact h4⟩

/-- **A walk from a cut whose leaves get the run from its start**: as `At2.walk`, each leaf's continuation given
that `st` reaches the leaf's state. -/
theorem At2.walkReach {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}
    {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)}
    (hp : NativeRustcX64.Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches st st' →
      Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  (eventually_reaches (At2.walk hp hA hw hret (R := fun s ↦ ∃ lf : Leaf, lf.Holds (A.envAt k g st.data) k s ∧
      ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches st st' → Eventually (step1 Host.exe) R st')
    (allOf_imp (fun lf hc _ hh ↦ .done _ ⟨lf, hh, hc⟩) cont))).bind fun s ⟨⟨_, hh, hc⟩, hr⟩ ↦ hc s hh hr

end

end ProverAsm.Runtime
