module

public import ProverX64V3Clmul.Runtime.SetupStopIn
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
public import Elf.X64.Sym.Cfg.At2
import Elf.X64.Sym.Run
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

/-- **A call of `l`, made at a state that `s` reaches, returned at `st` with RAX `v`**: the call at `c` with the
return address `st.pc`, a run from `c` to `st`, RSP 8 above. -/
def CallAnswered (l : Label) (s st : MachineState) (v : BitVec 64) : Prop :=
  ∃ c, Reaches s c ∧ c.pc = Kraken.label! l ∧ retOf c.data = st.pc ∧ Reaches c st ∧
    rspOf st.data = rspOf c.data + 8#64 ∧ reg st.data .rax = v

theorem CallAnswered.pre {l : Label} {s0 s st : MachineState} {v : BitVec 64} (h0 : Reaches s0 s)
    (h : CallAnswered l s st v) : CallAnswered l s0 st v :=
  let ⟨c, h1, h2⟩ := h
  ⟨c, h0.trans h1, h2⟩

theorem CallAnswered.reaches {l : Label} {s st : MachineState} {v : BitVec 64} (h : CallAnswered l s st v) : Reaches s st :=
  let ⟨_, h1, _, _, h4, _⟩ := h
  h1.trans h4

/-- **A call that answered `0`, the run then on to `st`**, is a cause (`AnsweredVia`). -/
theorem CallAnswered.answered {l : Label} {s r st : MachineState} (h : CallAnswered l s r 0) (hr : Reaches r st) :
    AnsweredVia s l r.pc (· = 0) (fun _ _ ↦ True) st :=
  let ⟨c, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨c, r, ⟨h1, h2, h3⟩, h4, rfl, h5, h6, trivial, hr⟩

/-- **`walk_then` with the run from its start**: each leaf's continuation given that `st` reaches the leaf's
state. -/
theorem walk_thenReach {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Reaches st st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  (eventually_reaches (walk_then hp hw hwf hret hpc hm (R := fun s ↦ ∃ lf : Leaf, lf.Holds env k s ∧
      ∀ st', lf.Holds env k st' → Reaches st st' → Eventually (step1 Host.exe) R st')
    (allOf_imp (fun lf hc _ hh ↦ .done _ ⟨lf, hh, hc⟩) cont))).bind fun s ⟨⟨_, hh, hc⟩, hr⟩ ↦ hc s hh hr

/-- **`exec_then` with the run from its start**: each continuation is given that the block's start reaches it. -/
theorem exec_thenReach {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {m : MachineData}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WF) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hm : Match env S m)
    (cont : ∀ st, Match env S' st.data → PcOk env x (Host.addrOf (k + ds.length)) st →
      Reaches ⟨m, Host.addrOf k⟩ st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ :=
  (eventually_reaches (exec_then (R := fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf (k + ds.length)) st)
    hk hx hwf hret hm fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩)).bind fun st ⟨⟨h1, h2⟩, hr⟩ ↦ cont st h1 h2 hr

/-- **`exec_at` with the run from its start.** -/
theorem exec_atReach {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WF) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Reaches st st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  (eventually_reaches (exec_at (R := fun st' ↦ Match env S' st'.data ∧ PcOk env x (Host.addrOf (k + ds.length)) st')
    hk hx hwf hret hpc hm fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩)).bind fun st' ⟨⟨h1, h2⟩, hr⟩ ↦ cont st' h1 h2 hr

/-- **`call_then` with the run from the call.** -/
theorem call_thenReach {env : Env} {l : Label} {next : Int64} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : PcOk env (.call l) next st) (hspec : Spec (Kraken.Labels.label! l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data → Reaches st st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  (eventually_reaches (call_then (R := fun st' ↦ st'.pc = next ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
    Q st.data st'.data) hpc hspec hP fun _ h1 h2 h3 ↦ .done _ ⟨h1, h2, h3⟩)).bind
    fun st' ⟨⟨h1, h2, h3⟩, hr⟩ ↦ cont st' h1 h2 h3 hr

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
