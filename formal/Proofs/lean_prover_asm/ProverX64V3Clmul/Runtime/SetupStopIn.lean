module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverX64V3Clmul.Runtime.SetupStopDef
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# The stops of the two setups, inside one run (x86-64)

`SetupStop` starts at a setup's entry with any memory, and `StepTo` holds for each state after a state that can not step. So `SetupStop` says little of a run's stop.
Here the stop is one of the run from a given state `s0`:

- `RunsBy R a b`, `Runs a b`: a run from `a` to `b`, each state before `b` able to step, and none of them in `R`;
- `StopsIn`: a stop inside a call that the run from `s0` makes: the call's precondition holds, and it has not returned with its postcondition;
- `SetupStopOf Et Ep`: a stop in `Et` inside `TOPOLOGY`'s setup, or in `Ep` inside `POOL`'s. `SetupStopIn`: what the trusted contracts allow: an end of `TopologyInitEnd` inside `TOPOLOGY`'s, and inside `POOL`'s one of
  its named ends, for the entry at which the run from `s0` called it (`PoolEndIn`; `SetupStopOf.named`);
- `SetupStopIn`, `ColdStopIn`: `SetupStop` and `ColdStop` so (`SetupStopOf.setupStop`, `ColdStopIn.coldStop`);
- `SetupsEnd Et Ep`: where the trusted contracts hold, the two setups stop in `Et` and in `Ep` only. For `TopologyInitEnd AtStop` and `PoolStopFrom` it is free (`SetupsEnd.wide`); for smaller sets it is a premise.

A walk is for any stop set `Stp` that takes the setups' stops (`SetupStops`), as `ColdStop` does (`setupStops_cold`). For the run from `s0` take the stops wanted, or a
state that this run does not reach (`setupStops_tied`): then no walk carries `s0`, and at the end the second part is gone (`eventually_tied`).

The return has the postcondition, not only its address: the trusted contracts say where a call ends, and not that it does not pass the return address before.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **A run from `a` to `b`**: each state before `b` can step, and is not in `R`. -/
inductive RunsBy (exe : Executable) (R : MachineState → Prop) : MachineState → MachineState → Prop
  | refl (a : MachineState) : RunsBy exe R a a
  | step {a b c : MachineState} : ¬ R a → (∃ Q, Host.stepOn exe a Q) → StepTo exe a b → RunsBy exe R b c → RunsBy exe R a c

/-- **A run from `a` to `b`**, each state before `b` able to step. -/
abbrev Runs (exe : Executable) : MachineState → MachineState → Prop := RunsBy exe fun _ ↦ False

/-- **The call from `m` has returned**, with its postcondition `Q`. -/
def Returned (Q : MachineData → MachineData → Prop) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data

section
variable [Host]

/-- **An end in `E` inside a call that the run from `s0` makes**: at the entry `e` the precondition `P` holds, and up to the end the call has not returned. -/
def EndsIn (E : MachineState → Prop) (e : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) (s0 st : MachineState) : Prop :=
  E st ∧ ∃ m, P m ∧ Runs Host.exe s0 ⟨m, e⟩ ∧ RunsBy Host.exe (Returned Q m) ⟨m, e⟩ st

/-- **A stop inside a call that the run from `s0` makes.** -/
abbrev StopsIn (e : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) (s0 st : MachineState) : Prop := EndsIn AtStop e P Q s0 st

/-- **An end inside a setup that the run from `s0` calls**: `st` itself is in `Et` for `TOPOLOGY`'s, in `Ep` for `POOL`'s. The setup has its trusted contract at a stack `S`, at least
the library's `rt.budget`, and the entry has all that the contract asks. -/
def SetupStopOf (Et Ep : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  (∃ S, rt.budget ≤ S ∧ TopologyInitSpec rt S tb ∧ ∃ σ, EndsIn Et (Kraken.label! topologyInitLabel) (TopoInitPre rt S (fun σ m ↦ TopoSetupIn S σ tb m) σ)
    (fun m m' ↦ (∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m m' σ' T) ∧ m'.df = false) s0 st) ∨
  ∃ S, rt.budget ≤ S ∧ PoolInitSpec rt S tb off ∧ ∃ σ T, EndsIn Ep (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false) s0 st

/-- **A named end of `POOL`'s setup that the run from `s0` calls**: for one entry `m`, a possible run from `s0` comes to the setup's entry with `m`, which has all that the contract asks (for a runtime `rt`: in the build it also owns the hole); from there a
possible run comes to `st` before the call returns; and `st` is an end of `PoolInitEnd` for the setup entered at this `m`. -/
def PoolEndIn (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  ∃ rt S σ T m, PoolInitPre rt S σ T tb off m ∧ Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩ ∧
    RunsBy Host.exe (Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false) m) ⟨m, Kraken.label! poolInitLabel⟩ st ∧
    PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st

/-- **The set of ends for `POOL`'s setup that its trusted contract gives, for the runs from `s0`**: `PoolEndIn`, or a state that no possible run from `s0` comes to. For a state on such a run the second case is empty
(`SetupStopOf.named`). -/
def PoolStopFrom (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop := PoolEndIn tb off s0 st ∨ ¬ Runs Host.exe s0 st

/-- **A stop inside a setup that the run from `s0` calls**: an end of `TopologyInitEnd` inside `TOPOLOGY`'s, a named end inside `POOL`'s (`SetupStopOf.named`). -/
abbrev SetupStopIn (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop := SetupStopOf (TopologyInitEnd AtStop) (PoolStopFrom tb off s0) rt tb off s0 st

/-- **The two setups stop in `Et` and in `Ep` only**, at each stack of at least `rt.budget` where they have their trusted contracts, whose ends are any that these name. -/
structure SetupsEnd (Et Ep : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  topo : ∀ {S : Nat} {Rd : RtState → MachineData → Prop}, rt.budget ≤ S → (∀ σ m, TopoInitPre rt S Rd σ m → TopoSetupIn S σ tb m) → TopologyInitSpec rt S tb →
    TopoInitIn (TopologyInitEnd AtStop) rt S Rd (InStatics (topoStatics tb)) → TopoInitIn Et rt S Rd (InStatics (topoStatics tb))
  pool : ∀ {S : Nat}, rt.budget ≤ S → PoolInitSpec rt S tb off → PoolInitEnds rt S tb off → PoolInitIn Ep rt S tb off

/-- **The ends of the run from `s0` in a process with no pool** that are no return: an allocation failure that this run reaches, or a stop inside a setup that it calls. -/
def ColdStopIn (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  AtAllocFailure st ∧ Runs Host.exe s0 st ∨ SetupStopIn rt tb off s0 st

/-- **`Stp` takes the stops of the two setups**, for the runtime `rt`, the thread-local storage `tb` and `SCRATCH`'s offset `off`: a setup's contract with its
named ends holds with the stops `Stp`. `alloc`: and the failed allocations of the walk that calls them, no capacity overflow among them. -/
structure SetupStops (Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  alloc : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st
  topo : ∀ {S : Nat} {Rd : RtState → MachineData → Prop}, rt.budget ≤ S → (∀ σ m, TopoInitPre rt S Rd σ m → TopoSetupIn S σ tb m) → TopologyInitSpec rt S tb →
    TopoInitIn (TopologyInitEnd AtStop) rt S Rd (InStatics (topoStatics tb)) → TopoInitIn Stp rt S Rd (InStatics (topoStatics tb))
  pool : ∀ {S : Nat}, rt.budget ≤ S → PoolInitSpec rt S tb off → PoolInitEnds rt S tb off → PoolInitIn Stp rt S tb off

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
theorem eventually_runsBy (hR : ∀ s, R s → Q s) {tp : UInt64} (h : Eventually (step1At tp exe) Q s) :
    Eventually (step1At tp exe) (fun st ↦ Q st ∧ RunsBy exe R s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    by_cases hq : Q s
    · exact .done _ ⟨hq, .refl s⟩
    · exact .step _ (fun st ↦ (mid st ∧ StepTo exe s st) ∧ ∃ Q, Host.stepOn exe s Q) (fun ht ↦ Sym.all_mono (fun _ h ↦ ⟨h, _, hs ht⟩) (all_meet (hs ht))) fun st h ↦
        eventually_weaken _ _ _ st (fun _ h' ↦ ⟨h'.1, .step (fun hr ↦ hq (hR _ hr)) h.2 h.1.2 h'.2⟩) (ih st h.1.1)

/-- **A run from `s` ends in no state that it does not reach.** -/
theorem eventually_tied {tp : UInt64} {G : MachineState → Prop} (h : Eventually (step1At tp exe) (fun st ↦ Q st ∨ G st ∨ ¬ Runs exe s st) s) :
    Eventually (step1At tp exe) (fun st ↦ Q st ∨ G st) s :=
  eventually_weaken _ _ _ s (fun _ h' ↦ h'.1.imp_right fun hg ↦ hg.resolve_right fun hn ↦ hn h'.2) (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h)

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 st : MachineState} {G : MachineState → Prop}

/-- **The end itself is in one of the two sets.** -/
theorem SetupStopOf.ends {Et Ep : MachineState → Prop} (h : SetupStopOf Et Ep rt tb off s0 st) : Et st ∨ Ep st :=
  h.imp (fun ⟨_, _, _, _, h⟩ ↦ h.1) fun ⟨_, _, _, _, _, h⟩ ↦ h.1

/-- **`POOL`'s setup for the runs from `s0`**, its ends in `PoolStopFrom`: at the entry `m` that such a run comes to, the end is one of the setup entered at `m`. -/
theorem PoolInitEnds.from {S : Nat} (h : PoolInitEnds rt S tb off) : PoolInitIn (PoolStopFrom tb off s0) rt S tb off := fun σ T m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
  · exact (eventually_runsBy (R := Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false) m) (fun _ h' ↦ .inl h') (h σ T m hm)).mono fun st h1 ↦
      h1.1.imp_right fun he ↦ .inl ⟨rt, S, σ, T, m, hm, hr, h1.2, he⟩
  · exact .done _ (.inr (.inr hr))

/-- **What the trusted contracts say of the runs from `s0`**: `TOPOLOGY`'s setup and `POOL`'s each stop at one of their named ends. -/
theorem SetupsEnd.wide : SetupsEnd (TopologyInitEnd AtStop) (PoolStopFrom tb off s0) rt tb off := ⟨fun _ _ _ h ↦ h, fun _ _ h ↦ h.from⟩
/-- An end inside a setup is on a possible run from `s0`. -/
theorem SetupStopOf.runs {Et Ep : MachineState → Prop} (h : SetupStopOf Et Ep rt tb off s0 st) : Runs Host.exe s0 st := by
  rcases h with ⟨_, -, -, _, -, m, -, h1, h2⟩ | ⟨_, -, -, _, _, -, m, -, h1, h2⟩ <;> exact h1.trans (h2.mono fun _ h ↦ h.elim)

/-- **`SetupStopIn` in plain words**: a named end of `TOPOLOGY`'s setup inside it, or a named end of `POOL`'s, for the entry at which the run from `s0` called it. -/
theorem SetupStopOf.named (h : SetupStopIn rt tb off s0 st) :
    (∃ S, rt.budget ≤ S ∧ TopologyInitSpec rt S tb ∧ ∃ σ, EndsIn (TopologyInitEnd AtStop) (Kraken.label! topologyInitLabel) (TopoInitPre rt S (fun σ m ↦ TopoSetupIn S σ tb m) σ)
      (fun m m' ↦ (∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m m' σ' T) ∧ m'.df = false) s0 st) ∨ PoolEndIn tb off s0 st :=
  have hr := h.runs
  h.imp_right fun ⟨_, _, _, _, _, h, _⟩ ↦ h.resolve_right fun hn ↦ hn hr

/-- A named end of `POOL`'s setup is a `ColdStop`. -/
theorem PoolEndIn.coldStop (h : PoolEndIn tb off s0 st) : ColdStop st :=
  let ⟨_, _, _, _, m, _, _, hr, he⟩ := h
  .inr (.inr ⟨m, hr.runTo, he⟩)

/-- The tied stop is a `SetupStop`. -/
theorem SetupStopOf.setupStop (h : SetupStopIn rt tb off s0 st) : SetupStop st := by
  rcases h.named with ⟨_, -, -, _, h, m, -, -, hr⟩ | ⟨_, _, _, _, m, -, -, hr, he⟩
  · exact .inl ⟨h, m, hr.runTo⟩
  · exact .inr ⟨m, hr.runTo, he⟩

/-- The tied stop is a `ColdStop`. -/
theorem ColdStopIn.coldStop (h : ColdStopIn rt tb off s0 st) : ColdStop st := h.imp (·.1) (·.setupStop)

/-- `ColdStop` takes the setups' stops. -/
theorem setupStops_cold {Stp : MachineState → Prop} (h : ∀ st, ColdStop st → Stp st) : SetupStops Stp rt tb off where
  alloc st ha := h st (.inl ha.1)
  topo _ _ _ hc σ m hm := (callOrStop_cold (hc σ) m hm).mono fun _ h' ↦ h'.imp_right (h _)
  pool _ _ hc σ T m hm := (hc.cold σ T m hm).mono fun _ h' ↦ h'.imp_right (h _)

/-- **`POOL`'s setup, its stops in `Stp`**, from the trusted `PoolInitSpec`. -/
theorem SetupStops.poolIn {Stp : MachineState → Prop} {S : Nat} (h : SetupStops Stp rt tb off) (hS : rt.budget ≤ S) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off)
    (hp : PoolInitSpec rt S tb off) : PoolInitIn Stp rt S tb off := h.pool hS hp (hdk.up hS).pool

/-- A call's contract with its ends inside the run from `s0`, or at a state that this run does not reach. -/
theorem callOrStop_tied {E : MachineState → Prop} {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : CallOrStop E e P Q)
    (hG : ∀ st, EndsIn E e P Q s0 st → G st) : CallOrStop (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) e P Q := fun m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, e⟩
  · exact (eventually_runsBy (R := Returned Q m) (fun _ h' ↦ .inl h') (h m hm)).mono fun st h1 ↦ h1.1.imp_right fun hs ↦
      .inl (hG st ⟨hs, m, hm, hr, h1.2⟩)
  · exact .done _ (.inr (.inr hr))

/-- **The failed allocations and the setups' ends inside the run from `s0`**, or a state that this run does not reach, for the ends `Et` and `Ep` of the two setups. -/
theorem setupStops_ends {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep rt tb off) (ha : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Runs Host.exe s0 st → G st) (h : ∀ st, SetupStopOf Et Ep rt tb off s0 st → G st) :
    SetupStops (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off where
  alloc st h1 := (Classical.em (Runs Host.exe s0 st)).imp_left (ha st h1)
  topo hS hRd hs hc σ := callOrStop_tied (hN.topo hS hRd hs hc σ) fun st ⟨h1, m, hm, h2⟩ ↦
    h st (.inl ⟨_, hS, hs, σ, h1, m, ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hRd σ m hm⟩, h2⟩)
  pool hS hs hc σ T := callOrStop_tied (hN.pool hS hs hc σ T) fun st h1 ↦ h st (.inr ⟨_, hS, hs, σ, T, h1⟩)

/-- **The failed allocations and the setups' stops inside the run from `s0`**, or a state that this run does not reach. -/
theorem setupStops_abort (ha : ∀ st, AllocAbort st → Runs Host.exe s0 st → G st) (h : ∀ st, SetupStopIn rt tb off s0 st → G st) :
    SetupStops (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off := setupStops_ends .wide ha h

/-- **The setups' stops inside the run from `s0`**, or a state that this run does not reach. -/
theorem setupStops_tied (h : ∀ st, ColdStopIn rt tb off s0 st → G st) : SetupStops (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off :=
  setupStops_abort (fun st ha hr ↦ h st (.inl ⟨ha.1, hr⟩)) fun st h1 ↦ h st (.inr h1)

end

end

#guard_axioms eventually_tied
#guard_axioms ColdStopIn.coldStop
#guard_axioms setupStops_cold
#guard_axioms setupStops_ends
#guard_axioms setupStops_abort
#guard_axioms setupStops_tied

end ProverX64V3Clmul.DispKit
