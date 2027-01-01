module

public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Runtime.X64.StageStop
public import ProverAsm.Runtime.X64.BuildStage
public import ProverAsm.Runtime.X64.Reach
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

`StopOkC.named` names a failed call of the C library; `StopOkC.namedVia` one of our functions that answers `0` because
a call inside it failed (`LibSite.through`, the call kept with its reason, `CallRecVia`).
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
at a state that is no stop, a named end of a callee of `G` entered at a state that is no stop, a claim's stop in a dispatch
of `G` that the run came to at a state that is no stop, and the panics as in `StopOk`. -/
class StopOkC (G : Stage) (Stp : MachineState → Prop) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop
    extends PanicOk Stp a where
  fail : ∀ s ∈ G.libs, ∀ c r st, ¬ Stp c → GaveVia s c r st → s.exit st → Stp st
  sub : ∀ d ∈ G.subs, ∀ c st, ¬ Stp c → c.pc = Kraken.label! d.entry → Runs Host.exe c st → d.Ends c st → Stp st
  claim : ∀ d ∈ G.disps, ∀ c st, ¬ Stp c → c.pc = d.start → Runs Host.exe c st → ClaimNull d.calls st → Stp st

end

public section

variable [Host] {G : Stage} {Stp : MachineState → Prop} {a : ProverAsm.Contract.Layout.BuildArgs}

/-- **`StopOk` gives `StopOkC`** for a stage whose calls all end at a failed allocation, whose callees' ends are
failed allocations, and that has no dispatch whose claims may fail: it asks more of `Stp`. -/
theorem StopOkC.of_stopOk [h : StopOk Stp a] (hx : ∀ s ∈ G.libs, ∀ st, s.exit st → FailStop st)
    (hy : ∀ d ∈ G.subs, ∀ c st, d.Ends c st → FailStop st) (hz : G.disps = [] := by rfl) : StopOkC G Stp a :=
  { panic := h.panic, fail := fun s hs _ _ st _ _ he ↦ h.fail st (hx s hs st he),
    sub := fun d hd c st _ _ _ he ↦ h.fail st (hy d hd c st he),
    claim := fun _ hd ↦ absurd (hz ▸ hd) List.not_mem_nil }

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
  sub := fun d hd c st hc hpc _ he ↦ by
    by_cases hr : Runs Host.exe s0 st
    · have h0 : Runs Host.exe s0 c := Classical.byContradiction fun hn ↦ hc (.inr hn)
      exact .inl (.sub hd (Runs.reaches h0) hpc he)
    · exact .inr hr
  claim := fun d hd c st hc hpc hcs he ↦ by
    by_cases hr : Runs Host.exe s0 st
    · have h0 : Runs Host.exe s0 c := Classical.byContradiction fun hn ↦ hc (.inr hn)
      exact .inl (.claim hd (Runs.reaches h0) hpc (Runs.reaches hcs) he)
    · exact .inr hr

/-- **A contract with the run to its return**: the post also has RSP 8 above, and the run from the entry to the
return. -/
theorem Spec.runs {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec e P Q) :
    Spec e P (fun m m' ↦ Q m m' ∧ rspOf m' = rspOf m + 8#64 ∧ Runs Host.exe ⟨m, e⟩ ⟨m', retOf m⟩) := fun m hm ↦
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (h m hm)).mono fun st ⟨⟨h1, h2, h3⟩, h4⟩ ↦
    ⟨h1, h2, h3, h2, by rw [← h1]; exact h4⟩

/-- **The call of `l` that returned to `ret` with the data `d`**, kept in a cut's facts for a stop's cause: at `c`, a
state that is no stop of `Stp`, `l`'s entry with the return address `ret`; a run from `c` to the return, RSP 8 above. -/
def CallRec (Stp : MachineState → Prop) (l : Label) (ret : Int64) (d : MachineData) : Prop :=
  ∃ c : MachineState, ¬ Stp c ∧ c.pc = Kraken.label! l ∧ retOf c.data = ret ∧ Runs Host.exe c ⟨d, ret⟩ ∧
    rspOf d = rspOf c.data + 8#64

/-- **A cut's facts `X` at the return `ret` of a call of `l`**, the call kept (`CallRec`), its answer in RAX the ghost
`res`. -/
abbrev WithCall (Stp : MachineState → Prop) (l : Label) (ret : Int64) (res : Nat)
    (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) :
    Prop :=
  X g σ d ∧ g res = reg d .rax ∧ CallRec Stp l ret d

/-- **The call made at `c1`** (no stop, at `l` with the return address `ret`), with the run of its contract to its
return `d`, is kept. -/
theorem CallRec.of_run {c1 : MachineState} {l : Label} {ret : Int64} {d : MachineData} (hs : ¬ Stp c1)
    (hpc : c1.pc = Kraken.label! l) (hret : retOf c1.data = ret)
    (hruns : Runs Host.exe ⟨c1.data, Kraken.label! l⟩ ⟨d, retOf c1.data⟩) (hrsp : rspOf d = rspOf c1.data + 8#64) :
    CallRec Stp l ret d := by
  refine ⟨c1, hs, hpc, hret, ?_, hrsp⟩
  rcases c1 with ⟨d1, p1⟩
  dsimp only at hpc hret hruns ⊢
  subst hpc
  rw [← hret]
  exact hruns

/-- **A run from a call's return that may come to the stage's exit with the call's answer `0`**: that exit is a stop
of `Stp`, with the call named (`StopOkC.fail`). -/
theorem StopOkC.named [StopOkC G Stp a] {l : Label} {ret : Int64} {exit : MachineState → Prop}
    (hG : LibSite.c l ret exit ∈ G.libs) {st : MachineState} (hpc : st.pc = ret) (hc : CallRec Stp l ret st.data)
    {Q : MachineState → Prop}
    (h : Eventually (step1 Host.exe) (fun s ↦ Q s ∨ Stp s ∨ (exit s ∧ reg st.data .rax = 0)) st) :
    Eventually (step1 Host.exe) (fun s ↦ Q s ∨ Stp s) st := by
  obtain ⟨c, hnc, hcpc, hcret, hruns, hrsp⟩ := hc
  rcases st with ⟨d, p⟩
  dsimp only at hpc
  rw [← hpc] at hruns hcret
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun s ⟨hs, hr⟩ ↦ ?_
  rcases hs with hq | hs | ⟨he, h0⟩
  · exact .inl hq
  · exact .inr hs
  · exact .inr (StopOkC.fail (G := G) (Stp := Stp) (a := a) _ hG c ⟨d, p⟩ s hnc
      ⟨hcpc, hcret.trans hpc, hruns, hpc, hrsp, h0, trivial, hr⟩ he)

/-- **The call of `l` that returned to `ret` with the data `d`, and why a `0` answer failed**: as `CallRec`, and a `0`
in RAX has the reason `why`, from the call's entry to its return (the failed call inside `l`, `Stage.FailedIn`). -/
@[expose] def CallRecVia (Stp : MachineState → Prop) (l : Label) (ret : Int64)
    (why : MachineState → MachineState → Prop) (d : MachineData) : Prop :=
  ∃ c : MachineState, ¬ Stp c ∧ c.pc = Kraken.label! l ∧ retOf c.data = ret ∧ Runs Host.exe c ⟨d, ret⟩ ∧
    rspOf d = rspOf c.data + 8#64 ∧ (reg d .rax = 0 → why c ⟨d, ret⟩)

/-- **A run from the return of a call of our function `l` that may come to the stage's exit with the call's answer
`0`**: that exit is a stop of `Stp`, with the call and the failed call inside it named (`StopOkC.fail`). -/
theorem StopOkC.namedVia [StopOkC G Stp a] {l : Label} {ret : Int64} {G' : Stage} {exit : MachineState → Prop}
    (hG : LibSite.through l ret G' exit ∈ G.libs) {st : MachineState} (hpc : st.pc = ret)
    (hc : CallRecVia Stp l ret G'.FailedIn st.data) {Q : MachineState → Prop}
    (h : Eventually (step1 Host.exe) (fun s ↦ Q s ∨ Stp s ∨ (exit s ∧ reg st.data .rax = 0)) st) :
    Eventually (step1 Host.exe) (fun s ↦ Q s ∨ Stp s) st := by
  obtain ⟨c, hnc, hcpc, hcret, hruns, hrsp, hwhy⟩ := hc
  rcases st with ⟨d, p⟩
  dsimp only at hpc
  subst hpc
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun s ⟨hs, hr⟩ ↦ ?_
  rcases hs with hq | hs | ⟨he, h0⟩
  · exact .inl hq
  · exact .inr hs
  · exact .inr (StopOkC.fail (G := G) (Stp := Stp) (a := a) _ hG c ⟨d, p⟩ s hnc
      ⟨hcpc, hcret, hruns, rfl, hrsp, h0, hwhy h0, hr⟩ he)

/-- **A callee of the stage with its own named ends** (`d ∈ G.subs`): its contract, a run from its entry to its return
or to an end of `d` for that call, gives the contract with the stops `Stp` (`SpecS`'s form). -/
theorem StopOkC.spec [StopOkC G Stp a] {d : SubSite} (hd : d ∈ G.subs) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop}
    (h : ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ d.Ends ⟨m, Kraken.label! d.entry⟩ st)
        ⟨m, Kraken.label! d.entry⟩) (m : MachineData) (hm : P m) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, Kraken.label! d.entry⟩ := by
  by_cases hs : Stp ⟨m, Kraken.label! d.entry⟩
  · exact .done _ (.inr hs)
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (h m hm)).mono fun st ⟨hq, hr⟩ ↦ ?_
  exact hq.imp_right fun he ↦ StopOkC.sub (G := G) (Stp := Stp) (a := a) d hd _ st hs rfl hr he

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
