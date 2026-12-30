module

public import ProverX64V3Clmul.Runtime.SetupStop
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# The stops of the two setups, inside one run (x86-64)

`SetupStop` starts at a setup's entry with any memory, and `StepTo` holds for each state after a state that can not step. So `SetupStop` says little of a run's stop.
Here the stop is one of the run from a given state `s0`:

- `RunsBy R a b`, `Runs a b`: a run from `a` to `b`, each state before `b` able to step, and none of them in `R`;
- `StopsIn`: a stop inside a call that the run from `s0` makes: the call's precondition holds, and it has not returned with its postcondition;
- `SetupStopIn`, `ColdStopIn`: `SetupStop` and `ColdStop` so (`SetupStopIn.setupStop`, `ColdStopIn.coldStop`).

A walk is for any stop set `Stp` that takes the setups' stops (`SetupStops`), as `ColdStop` does (`setupStops_cold`). For the run from `s0` take the stops wanted, or a
state that this run does not reach (`setupStops_tied`): then no walk carries `s0`, and at the end the second part is gone (`eventually_tied`).

The return has the postcondition, not only its address: the trusted contracts say where a call ends, and not that it does not pass the return address before.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **A run from `a` to `b`**: each state before `b` can step, and is not in `R`. -/
inductive RunsBy (exe : Executable) (R : MachineState → Prop) : MachineState → MachineState → Prop
  | refl (a : MachineState) : RunsBy exe R a a
  | step {a b c : MachineState} : ¬ R a → (∃ Q, step1 exe a Q) → StepTo exe a b → RunsBy exe R b c → RunsBy exe R a c

/-- **A run from `a` to `b`**, each state before `b` able to step. -/
abbrev Runs (exe : Executable) : MachineState → MachineState → Prop := RunsBy exe fun _ ↦ False

/-- **The call from `m` has returned**, with its postcondition `Q`. -/
def Returned (Q : MachineData → MachineData → Prop) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data

section
variable [Host]

/-- **A stop inside a call that the run from `s0` makes**: at the entry `e` the precondition `P` holds, and up to the stop the call has not returned. -/
def StopsIn (e : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) (s0 st : MachineState) : Prop :=
  AtStop st ∧ ∃ m, P m ∧ Runs Host.exe s0 ⟨m, e⟩ ∧ RunsBy Host.exe (Returned Q m) ⟨m, e⟩ st

/-- **A stop inside a setup that the run from `s0` calls**: `TOPOLOGY`'s or `POOL`'s, with its trusted contract at a stack `S`. -/
def SetupStopIn (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  (∃ S, TopologyInitSpec rt S tb ∧ ∃ σ, StopsIn (Kraken.label! topologyInitLabel) (TopoInitPre rt S (fun σ _ ↦ σ.tls 0 = tb) σ)
    (fun m m' ↦ (∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m m' σ' T) ∧ m'.df = false) s0 st) ∨
  ∃ S, PoolInitSpec rt S tb off ∧ ∃ σ T, StopsIn (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false) s0 st

/-- **The ends of the run from `s0` in a process with no pool** that are no return: an allocation failure that this run reaches, or a stop inside a setup that it calls. -/
def ColdStopIn (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  AtAllocFailure st ∧ Runs Host.exe s0 st ∨ SetupStopIn rt tb off s0 st

/-- **`Stp` takes the stops of the two setups**, for the runtime `rt`, the thread-local storage `tb` and `SCRATCH`'s offset `off`: a setup's contract with the
stops `AtStop` holds with the stops `Stp`. `alloc`: and the failed allocations of the walk that calls them, no capacity overflow among them. -/
structure SetupStops (Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  alloc : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st
  topo : ∀ {S : Nat} {Rd : RtState → MachineData → Prop}, (∀ σ m, Rd σ m → σ.tls 0 = tb) → TopologyInitSpec rt S tb →
    TopoInitIn AtStop rt S Rd (InStatics (topoStatics tb)) → TopoInitIn Stp rt S Rd (InStatics (topoStatics tb))
  pool : ∀ {S : Nat}, PoolInitSpec rt S tb off → PoolInitIn AtStop rt S tb off → PoolInitIn Stp rt S tb off

end

end

public section

variable {exe : Executable} {R R' Q : MachineState → Prop} {a b c s : MachineState}

theorem RunsBy.mono (hR : ∀ s, R' s → R s) (h : RunsBy exe R a b) : RunsBy exe R' a b := by
  induction h with
  | refl a => exact .refl a
  | step h1 h2 h3 _ ih => exact .step (fun h ↦ h1 (hR _ h)) h2 h3 ih

theorem RunsBy.trans (h : RunsBy exe R a b) (h' : RunsBy exe R b c) : RunsBy exe R a c := by
  induction h with
  | refl a => exact h'
  | step h1 h2 h3 _ ih => exact .step h1 h2 h3 (ih h')

theorem RunsBy.runTo (h : RunsBy exe R a b) : RunTo exe a b := by
  induction h with
  | refl a => exact .refl a
  | step _ _ h3 _ ih => exact .step h3 ih

/-- **A run that surely ends in `Q` ends there first**: it meets no state of `R` before, if `R` is in `Q`. -/
theorem eventually_runsBy (hR : ∀ s, R s → Q s) (h : Eventually (step1 exe) Q s) :
    Eventually (step1 exe) (fun st ↦ Q st ∧ RunsBy exe R s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    by_cases hq : Q s
    · exact .done _ ⟨hq, .refl s⟩
    · exact .step _ (fun st ↦ mid st ∧ StepTo exe s st) (all_meet hs) fun st h ↦
        eventually_weaken _ _ _ st (fun _ h' ↦ ⟨h'.1, .step (fun hr ↦ hq (hR _ hr)) ⟨_, hs⟩ h.2 h'.2⟩) (ih st h.1)

/-- **A run from `s` ends in no state that it does not reach.** -/
theorem eventually_tied {G : MachineState → Prop} (h : Eventually (step1 exe) (fun st ↦ Q st ∨ G st ∨ ¬ Runs exe s st) s) :
    Eventually (step1 exe) (fun st ↦ Q st ∨ G st) s :=
  eventually_weaken _ _ _ s (fun _ h' ↦ h'.1.imp_right fun hg ↦ hg.resolve_right fun hn ↦ hn h'.2) (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h)

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 st : MachineState} {G : MachineState → Prop}

/-- The tied stop is a `SetupStop`. -/
theorem SetupStopIn.setupStop (h : SetupStopIn rt tb off s0 st) : SetupStop st := by
  rcases h with ⟨_, -, _, h, m, -, -, hr⟩ | ⟨_, -, _, _, h, m, -, -, hr⟩
  · exact ⟨h, _, by simp, m, hr.runTo⟩
  · exact ⟨h, _, by simp, m, hr.runTo⟩

/-- The tied stop is a `ColdStop`. -/
theorem ColdStopIn.coldStop (h : ColdStopIn rt tb off s0 st) : ColdStop st := h.imp (·.1) (·.setupStop)

/-- `ColdStop` takes the setups' stops. -/
theorem setupStops_cold {Stp : MachineState → Prop} (h : ∀ st, ColdStop st → Stp st) : SetupStops Stp rt tb off where
  alloc st ha := h st (.inl ha.1)
  topo _ _ hc σ m hm := (callOrStop_cold (by simp) (hc σ) m hm).mono fun _ h' ↦ h'.imp_right (h _)
  pool _ hc σ T m hm := (callOrStop_cold (by simp) (hc σ T) m hm).mono fun _ h' ↦ h'.imp_right (h _)

/-- **`POOL`'s setup, its stops in `Stp`**, from the trusted `PoolInitSpec`. -/
theorem SetupStops.poolIn {Stp : MachineState → Prop} {S : Nat} (h : SetupStops Stp rt tb off) (hdk : DfKept) (hp : PoolInitSpec rt S tb off) :
    PoolInitIn Stp rt S tb off := h.pool hp (.of_spec hdk hp)

/-- A call's contract with its stops inside the run from `s0`, or at a state that this run does not reach. -/
theorem callOrStop_tied {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : CallOrStop AtStop e P Q)
    (hG : ∀ st, StopsIn e P Q s0 st → G st) : CallOrStop (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) e P Q := fun m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, e⟩
  · exact (eventually_runsBy (R := Returned Q m) (fun _ h' ↦ .inl h') (h m hm)).mono fun st h1 ↦ h1.1.imp_right fun hs ↦
      .inl (hG st ⟨hs, m, hm, hr, h1.2⟩)
  · exact .done _ (.inr (.inr hr))

/-- **The failed allocations and the setups' stops inside the run from `s0`**, or a state that this run does not reach. -/
theorem setupStops_abort (ha : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Runs Host.exe s0 st → G st) (h : ∀ st, SetupStopIn rt tb off s0 st → G st) :
    SetupStops (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off where
  alloc st h1 := (Classical.em (Runs Host.exe s0 st)).imp_left (ha st h1)
  topo hRd hs hc σ := callOrStop_tied (hc σ) fun st ⟨h1, m, ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, h2⟩ ↦
    h st (.inl ⟨_, hs, σ, h1, m, ⟨p1, p2, p3, p4, p5, p6, p7, hRd σ m p8⟩, h2⟩)
  pool hs hc σ T := callOrStop_tied (hc σ T) fun st h1 ↦ h st (.inr ⟨_, hs, σ, T, h1⟩)

/-- **The setups' stops inside the run from `s0`**, or a state that this run does not reach. -/
theorem setupStops_tied (h : ∀ st, ColdStopIn rt tb off s0 st → G st) : SetupStops (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off :=
  setupStops_abort (fun st ha hr ↦ h st (.inl ⟨ha.1, hr⟩)) fun st h1 ↦ h st (.inr h1)

end

end

#guard_axioms eventually_tied
#guard_axioms ColdStopIn.coldStop
#guard_axioms setupStops_cold
#guard_axioms setupStops_abort
#guard_axioms setupStops_tied

end ProverX64V3Clmul.DispKit
