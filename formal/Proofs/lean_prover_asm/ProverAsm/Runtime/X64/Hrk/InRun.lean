module

public import ProverAsm.Runtime.X64.Hrk.Bounds
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverX64V3Clmul.Runtime.OnRun
import ProverAsm.Heavy

/-!
# The library's calls in the runs from one state

`Seen` relates the state at a call's entry and the state at its return for any call, also one that no run makes. So a failure in `Seen` is not yet a failure in the run that stops.

- `MadeCall s0 l m m'`: a run from `s0` comes to the entry of `l` with `m`, and from there one goes to the return address with `m'`.
- `Seen.inRun V s0`: the calls of `V` that a run from `s0` can make. `Refused`, `OpenFailed` and `ReadFailed` of it name a call that failed in such a run.
  No clause relates the call to a later state: that it came before a given stop is not said.
- `Seen.before V s0 A st`: the calls from the places `A` that a run from `s0` can make and from whose return it can go to `st` (`CallBefore`). Another run may come to `st` with no such call.
- **`Keeps`**: how a walk remembers its own calls and how often it may be asked again. `E n F` is the set of its ends with the calls `F` kept and the bound `n`. The walk of `hashmap_random_keys` is proved once for each such `E`; a set of states (`Main.ends_on`) and one given execution
  (`EntropyAt.lean`) are two of them;
- `LibcIn s0 R S e V`: `V` is so, for a library with `HrkLibc`. A walk may then also end in a state that no run from `s0` reaches (`call_bind`); at the end
  this part is gone (`eventually_tied`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs RunsBy eventually_runsBy eventually_on)

@[expose] public section

/-- **A call of `l` that a run from `s0` can make**: it is at the entry with `m`, and goes from there to the call's return address with `m'`. -/
def MadeCall [Host] (s0 : MachineState) (l : Label) (m m' : MachineData) : Prop :=
  Runs Host.exe s0 ⟨m, Kraken.label! l⟩ ∧ Runs Host.exe ⟨m, Kraken.label! l⟩ ⟨m', retOf m⟩

/-- **The calls of `V` that a run from `s0` can make.** -/
def Seen.inRun [Host] (V : Seen) (s0 : MachineState) : Seen where
  getrandom m m' := V.getrandom m m' ∧ MadeCall s0 "getrandom" m m'
  syscall m m' := V.syscall m m' ∧ MadeCall s0 "syscall" m m'
  read m m' := V.read m m' ∧ MadeCall s0 "read" m m'
  open64 m m' := V.open64 m m' ∧ MadeCall s0 "open64" m m'

/-- **A call of `l` whose entry and whose return to the call's return address are both in `On`**, a set of states, the return reached from the entry. With the states that the run from `s0` reaches this is `MadeCall s0`; with the states of one given
run both are on that run. -/
def MadeOn [Host] (On : MachineState → Prop) (l : Label) (m m' : MachineData) : Prop :=
  On ⟨m, Kraken.label! l⟩ ∧ On ⟨m', retOf m⟩ ∧ Runs Host.exe ⟨m, Kraken.label! l⟩ ⟨m', retOf m⟩

/-- **A call of `l` in `On`, to one of the return addresses `A`, and from whose return the run goes to `st`.** -/
def CallBefore [Host] (On : MachineState → Prop) (A : Label → Int64 → Prop) (l : Label) (m m' : MachineData) (st : MachineState) : Prop :=
  MadeOn On l m m' ∧ A l (retOf m) ∧ Runs Host.exe ⟨m', retOf m⟩ st

/-- **The places from which `hashmap_random_keys`, its code at `k`, and `File::open_c`, at `ko`, call the system**, by the return address. -/
def LeafSite [Host] (k ko : Nat) (l : Label) (a : Int64) : Prop :=
  l = "getrandom" ∧ a = Host.addrOf (k + 33) ∨ l = "syscall" ∧ a = Host.addrOf (k + 68) ∨ l = "read" ∧ a = Host.addrOf (k + 142) ∨ l = "open64" ∧ a = Host.addrOf (ko + 95)

/-- `A` has the places from which the function and `File::open_c` call the system. -/
structure Sites [Host] (A : Label → Int64 → Prop) (k ko : Nat) : Prop where
  getrandom : A "getrandom" (Host.addrOf (k + 33))
  syscall : A "syscall" (Host.addrOf (k + 68))
  read : A "read" (Host.addrOf (k + 142))
  open64 : A "open64" (Host.addrOf (ko + 95))

/-- **The calls of `V` in `On` before `st`**, each from one of the places `A`. -/
def Seen.before [Host] (V : Seen) (On : MachineState → Prop) (A : Label → Int64 → Prop) (st : MachineState) : Seen where
  getrandom m m' := V.getrandom m m' ∧ CallBefore On A "getrandom" m m' st
  syscall m m' := V.syscall m m' ∧ CallBefore On A "syscall" m m' st
  read m m' := V.read m m' ∧ CallBefore On A "read" m m' st
  open64 m m' := V.open64 m m' ∧ CallBefore On A "open64" m m' st

/-- The calls of `V` and those of `W`. -/
def Seen.sup (V W : Seen) : Seen where
  getrandom m m' := V.getrandom m m' ∨ W.getrandom m m'
  syscall m m' := V.syscall m m' ∨ W.syscall m m'
  read m m' := V.read m m' ∨ W.read m m'
  open64 m m' := V.open64 m m' ∨ W.open64 m m'

/-- **The one call of `l` from `c`, with its return `r`**, if `V` has it. -/
def Seen.one (V : Seen) (l : Label) (c r : MachineData) : Seen where
  getrandom m m' := V.getrandom m m' ∧ l = "getrandom" ∧ m = c ∧ m' = r
  syscall m m' := V.syscall m m' ∧ l = "syscall" ∧ m = c ∧ m' = r
  read m m' := V.read m m' ∧ l = "read" ∧ m = c ∧ m' = r
  open64 m m' := V.open64 m m' ∧ l = "open64" ∧ m = c ∧ m' = r

/-- No call. -/
def Seen.none : Seen := ⟨fun _ _ ↦ False, fun _ _ ↦ False, fun _ _ ↦ False, fun _ _ ↦ False⟩

/-- Each call of `V` is one of `W`. -/
structure Seen.Le (V W : Seen) : Prop where
  getrandom : ∀ m m', V.getrandom m m' → W.getrandom m m'
  syscall : ∀ m m', V.syscall m m' → W.syscall m m'
  read : ∀ m m', V.read m m' → W.read m m'
  open64 : ∀ m m', V.open64 m m' → W.open64 m m'

/-- **The ends `E n F` of a walk that keeps the calls `F` that it has made**, with `n` a bound on the results to come that ask for the same call again. `I σ d n` ties the bound to the library's state `σ` and the memory `d`, and `U` is what the contracts say
of a result that asks again. `D n` are the ends after such a result: from there the walk goes on with a smaller bound (`down`), so none is left for `0`. More calls give a larger set of ends (`up`), and a loop may take a new bound (`start`).

At a call of `l`, from one of the places `A`, the walk may go on from each return with this call kept too (`call`). There it does not know yet whether the result asks again: it comes to any `Y` that has the ends `E n`, and `D n` if the result asks again. `Z` has RSP at
each of these calls, and a `syscall` is one of `getrandom` (318). `Cm` is what the contracts say of a call: that it returns, or what holds if it does. -/
structure Keeps [Host] (rt : Runtime) (Cm : CallRel) (U : AskRel) (I : RtState → DataMem → Nat → Prop) (V : Seen) (A : Label → Int64 → Prop) (e : BitVec 64) (Z : BitVec 64 → Prop) (E D : Nat → Seen → MachineState → Prop) : Prop where
  up : ∀ {n : Nat} {F F' : Seen}, Seen.Le F F' → ∀ st, E n F st → E n F' st
  start : ∀ {σ : RtState} {d : DataMem}, rt.Inv σ d → ∀ n, ∃ n', I σ d n' ∧ ∀ F st, E n' F st → E n F st
  frame : ∀ {σ : RtState} {m m' : MachineData} {n : Nat}, I σ m.dmem n → (∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p) → I σ m'.dmem n
  down : ∀ {σ σ' : RtState} {d d' : DataMem} {n : Nat} {F : Seen} {st : MachineState}, U σ d σ' d' → I σ d n → (∀ n' < n, I σ' d' n' → Eventually (step1 Host.exe) (E n' F) st) → Eventually (step1 Host.exe) (D n F) st
  call : ∀ {n : Nat} {l : Label} {F : Seen} {st : MachineState} {P : MachineState → Prop}, st.pc = Kraken.label! l → A l (retOf st.data) → Z (rspOf st.data) → (l = "syscall" → reg st.data .rdi = 318#64) →
    Cm st (fun r ↦ r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ P r) →
    (∀ r, r.pc = retOf st.data → rspOf r.data = rspOf st.data + 8#64 ∧ P r → ∀ Y : Seen → MachineState → Prop, (∀ F st, E n F st → Y F st) → (Asks e l r.data → ∀ F st, D n F st → Y F st) →
      Eventually (step1 Host.exe) (Y (F.sup (V.one l st.data r.data))) r) → Eventually (step1 Host.exe) (E n F) st

/-- `V` is the calls that the runs from `s0` make of a library with `HrkLibc`. -/
def LibcIn [Host] (s0 : MachineState) {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (V : Seen) : Prop :=
  ∃ W : Seen, HrkLibc R S e W ∧ V = W.inRun s0

end

public section

section
variable {V W W' : Seen} {e : BitVec 64}

theorem none_le : Seen.Le .none V := ⟨fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

theorem Seen.Le.refl : Seen.Le V V := ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

theorem Seen.Le.left : Seen.Le V (V.sup W) := ⟨fun _ _ ↦ .inl, fun _ _ ↦ .inl, fun _ _ ↦ .inl, fun _ _ ↦ .inl⟩

theorem Seen.Le.right : Seen.Le W (V.sup W) := ⟨fun _ _ ↦ .inr, fun _ _ ↦ .inr, fun _ _ ↦ .inr, fun _ _ ↦ .inr⟩

theorem Seen.Le.sup (h : Seen.Le V W) (h' : Seen.Le W' W) : Seen.Le (V.sup W') W :=
  ⟨fun _ _ x ↦ x.elim (h.1 _ _) (h'.1 _ _), fun _ _ x ↦ x.elim (h.2 _ _) (h'.2 _ _), fun _ _ x ↦ x.elim (h.3 _ _) (h'.3 _ _), fun _ _ x ↦ x.elim (h.4 _ _) (h'.4 _ _)⟩

theorem Seen.Le.trans (h : Seen.Le V W) (h' : Seen.Le W W') : Seen.Le V W' :=
  ⟨fun _ _ x ↦ h'.1 _ _ (h.1 _ _ x), fun _ _ x ↦ h'.2 _ _ (h.2 _ _ x), fun _ _ x ↦ h'.3 _ _ (h.3 _ _ x), fun _ _ x ↦ h'.4 _ _ (h.4 _ _ x)⟩

theorem RandFailed.mono {v : Nat} {f : BitVec 64} (hl : Seen.Le V W) (h : RandFailed V e v f) : RandFailed W e v f :=
  let ⟨m, m', h1, h2⟩ := h
  ⟨m, m', h1.imp (.imp_left (hl.1 _ _)) (.imp_left (hl.2 _ _)), h2⟩

theorem Refused.mono (hl : Seen.Le V W) (h : Refused V e) : Refused W e :=
  let ⟨v, f, h1, h2⟩ := h
  ⟨v, f, h1.mono hl, h2⟩

theorem FellBack.mono (hl : Seen.Le V W) (h : FellBack V e) : FellBack W e :=
  let ⟨v, f, h1, h2⟩ := h
  ⟨v, f, h1.mono hl, h2⟩

theorem OpenFailed.mono (hl : Seen.Le V W) (h : OpenFailed V e) : OpenFailed W e :=
  let ⟨m, m', h1, h2⟩ := h
  ⟨m, m', hl.4 _ _ h1, h2⟩

theorem ReadFailed.mono (hl : Seen.Le V W) (h : ReadFailed V e) : ReadFailed W e :=
  let ⟨m, m', h1, h2⟩ := h
  ⟨m, m', hl.3 _ _ h1, h2⟩

theorem NoDevice.mono [Kraken.Labels] {m : MachineData} (hl : Seen.Le V W) (h : NoDevice V e m) : NoDevice W e m :=
  ⟨h.1.imp_right (.mono hl), h.2.imp (.mono hl) (.mono hl)⟩

end

variable [Host] {On : MachineState → Prop} {s0 st st' : MachineState} {V : Seen} {e : BitVec 64} {m : MachineData}

/-- The call that `eventually_on` names. -/
theorem madeOn {l : Label} (h1 : st.pc = Kraken.label! l) (h2 : st'.pc = retOf st.data) (h : On st ∧ On st' ∧ Runs Host.exe st st') :
    MadeOn On l st.data st'.data := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨m', pc'⟩ := st'
  obtain rfl : pc = _ := h1
  obtain rfl : pc' = _ := h2
  exact h

/-- **A call of the library inside a walk**: the walk goes on from the return of a call in `On`. A state that is not in `On` is an end (`hno`). -/
theorem call_bind {l : Label} {Q Q' : MachineState → Prop} (hl : st.pc = Kraken.label! l) (h : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ Q st') st)
    (hno : ∀ st', ¬ On st' → Q' st')
    (cont : ∀ st', st'.pc = retOf st.data → Q st' → MadeOn On l st.data st'.data → Eventually (step1 Host.exe) Q' st') : Eventually (step1 Host.exe) Q' st :=
  Eventually.bind (eventually_on (On := On) h) fun _ h ↦ h.elim (fun ⟨⟨h1, h2⟩, h3⟩ ↦ cont _ h1 h2 (madeOn hl h1 h3)) fun h ↦ .done _ (hno _ h)

variable {A : Label → Int64 → Prop}

theorem leafSites {k ko : Nat} : Sites (LeafSite k ko) k ko := ⟨.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)), .inr (.inr (.inr ⟨rfl, rfl⟩))⟩

/-- **A call before `st` is before each later state.** -/
theorem before_mono (h : Runs Host.exe st st') : Seen.Le (V.before On A st) (V.before On A st') :=
  ⟨fun _ _ x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.trans h⟩, fun _ _ x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.trans h⟩, fun _ _ x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.trans h⟩,
    fun _ _ x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.trans h⟩⟩

theorem before_inRun : Seen.Le (V.before (Runs Host.exe s0) A st) (V.inRun s0) :=
  ⟨fun _ _ x ↦ ⟨x.1, x.2.1.1, x.2.1.2.2⟩, fun _ _ x ↦ ⟨x.1, x.2.1.1, x.2.1.2.2⟩, fun _ _ x ↦ ⟨x.1, x.2.1.1, x.2.1.2.2⟩, fun _ _ x ↦ ⟨x.1, x.2.1.1, x.2.1.2.2⟩⟩

/-- A larger set has more. -/
theorem before_sub {On' : MachineState → Prop} (h : ∀ s, On s → On' s) : Seen.Le (V.before On A st) (V.before On' A st) :=
  ⟨fun _ _ x ↦ ⟨x.1, ⟨h _ x.2.1.1, h _ x.2.1.2.1, x.2.1.2.2⟩, x.2.2⟩, fun _ _ x ↦ ⟨x.1, ⟨h _ x.2.1.1, h _ x.2.1.2.1, x.2.1.2.2⟩, x.2.2⟩,
    fun _ _ x ↦ ⟨x.1, ⟨h _ x.2.1.1, h _ x.2.1.2.1, x.2.1.2.2⟩, x.2.2⟩, fun _ _ x ↦ ⟨x.1, ⟨h _ x.2.1.1, h _ x.2.1.2.1, x.2.1.2.2⟩, x.2.2⟩⟩

theorem inRun_le : Seen.Le (V.inRun s0) V := ⟨fun _ _ x ↦ x.1, fun _ _ x ↦ x.1, fun _ _ x ↦ x.1, fun _ _ x ↦ x.1⟩

theorem randFailed_inRun {v : Nat} {f : BitVec 64} (h : RandFailed (V.inRun s0) e v f) : RandFailed V e v f := h.mono inRun_le

theorem refused_inRun (h : Refused (V.inRun s0) e) : Refused V e := h.mono inRun_le

theorem openFailed_inRun (h : OpenFailed (V.inRun s0) e) : OpenFailed V e := h.mono inRun_le

theorem readFailed_inRun (h : ReadFailed (V.inRun s0) e) : ReadFailed V e := h.mono inRun_le

theorem noDevice_inRun (h : NoDevice (V.inRun s0) e m) : NoDevice V e m := h.mono inRun_le

end

#guard_axioms call_bind

end ProverAsm.Runtime.Hrk
