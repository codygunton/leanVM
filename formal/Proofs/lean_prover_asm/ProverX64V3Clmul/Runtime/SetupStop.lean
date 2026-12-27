module

public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import Elf.X64.Sym.Cfg.Step1
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Heavy

/-!
# The stops of the two setups

The trusted contracts of `TOPOLOGY`'s and `POOL`'s setups (`TopologyInitSpec`, `PoolInitSpec`) permit a stop at any entry
of `stopEntries`, a panic included. The end statement permits allocation failures only. So a run that calls a setup can
end in one more way, and this file names it:

- `SetupStop`: the machine is at a stop entry that a run of one of the two setups reaches;
- `ColdStop`: an allocation failure, or a `SetupStop`. It is the stop set of a dispatch in a process with no pool. With
  the two statics initialized, the stop set is `AtAllocFailure`;
- `topoInit_cold`, `poolInit_cold`: the two setups' contracts with the stop set `ColdStop`.

**The one place.** Each walk takes the setups as `TopoInitIn Stp` and `PoolInitIn Stp`, for each `Stp`. If the trusted
contracts get a named stop set, only `topoInit_cold` and `poolInit_cold` change.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **One step can lead from `a` to `b`**: `b` is in each set that the step surely reaches. -/
def StepTo (exe : Executable) (a b : MachineState) : Prop := ∀ Q : MachineState → Prop, step1 exe a Q → Q b

/-- **A run can lead from `a` to `b`.** -/
inductive RunTo (exe : Executable) : MachineState → MachineState → Prop
  | refl (a : MachineState) : RunTo exe a a
  | step {a b c : MachineState} : StepTo exe a b → RunTo exe b c → RunTo exe a c

/-- **A stop inside one of the two setups**: a stop entry that a run from the entry of `TOPOLOGY`'s or `POOL`'s setup
reaches. -/
def SetupStop [Host] (st : MachineState) : Prop :=
  AtStop st ∧ ∃ l ∈ [topologyInitLabel, poolInitLabel], ∃ m : MachineData, RunTo Host.exe ⟨m, Kraken.label! l⟩ st

/-- **The ends of a run in a process with no pool** that are no return: an allocation failure, or a stop inside a
setup. -/
def ColdStop [Host] (st : MachineState) : Prop := AtAllocFailure st ∨ SetupStop st

end

public section

/-- Each result of an instruction's effects is in each set that they surely reach. -/
theorem all_meet {Q : MachineState → Prop} {e : Effects} (h : e.All Q) :
    e.All fun s ↦ Q s ∧ ∀ R : MachineState → Prop, e.All R → R s := by
  induction e with
  | done a => exact ⟨h, fun _ hR ↦ hR⟩
  | undefined _ ih => exact fun v ↦ all_mono (fun s hs ↦ ⟨hs.1, fun R hR ↦ hs.2 R (hR v)⟩) (ih v (h v))
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- **A run that surely ends in `Q` ends there in a state that it can lead to.** -/
theorem eventually_runTo {exe : Executable} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 exe) Q s) : Eventually (step1 exe) (fun st ↦ Q st ∧ RunTo exe s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    exact .step _ (fun st ↦ mid st ∧ StepTo exe s st) (all_meet hs) fun st h ↦
      eventually_weaken _ _ _ st (fun _ h' ↦ ⟨h'.1, .step h.2 h'.2⟩) (ih st h.1)

section
variable [Host]

/-- **A setup's contract with the stop set `ColdStop`.** -/
theorem callOrStop_cold {l : Label} (hl : l ∈ [topologyInitLabel, poolInitLabel]) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : CallOrStop AtStop (Kraken.label! l) P Q) :
    CallOrStop ColdStop (Kraken.label! l) P Q := fun m hm ↦
  (eventually_runTo (h m hm)).mono fun _ hr ↦ hr.1.imp_right fun hs ↦ .inr ⟨hs, l, hl, m, hr.2⟩

/-- **`TOPOLOGY`'s setup, its stops in `ColdStop`**, from `TopologyInitSpec`. -/
theorem topoInit_cold (hdk : DfKept) {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : TopologyInitSpec rt S tb)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop} (hRd : ∀ σ m, Rd σ m → TopoSetupIn S σ tb m)
    (hG : ∀ q, InStatics (topoStatics tb) q → G q) : TopoInitIn ColdStop rt S Rd G := fun σ ↦
  callOrStop_cold (by simp) (TopoInitIn.of_spec hdk h hRd hG σ)

/-- **`POOL`'s setup, its stops in `ColdStop`**, from `PoolInitSpec`. -/
theorem poolInit_cold (hdk : DfKept) {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitSpec rt S tb off) :
    PoolInitIn ColdStop rt S tb off := fun σ T ↦ callOrStop_cold (by simp) (PoolInitIn.of_spec hdk h σ T)

end

end

#guard_axioms topoInit_cold
#guard_axioms poolInit_cold

end ProverX64V3Clmul.DispKit
