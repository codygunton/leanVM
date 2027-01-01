module

public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
public import Elf.X64.Sym.Cfg.Step1
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Heavy

/-!
# The stops of `POOL`'s setup (x86-64)

The contracts of `TOPOLOGY`'s and `POOL`'s setups (`TopologyInitSpec`, `PoolInitSpec`) permit named ends, a stop at any entry of `stopEntries` and so a panic among them
(`TopologyInitEnd`, `PoolInitEnd`). So a run that calls a setup can end in one more way than at a failed allocation:

- `SetupStop`: the machine is at an end of one of the two setups that a run of it reaches;
- `ColdStop`: an allocation failure, or a `SetupStop`. It is the stop set of a dispatch in a process with no pool. With the two statics initialized,
  the stop set is `AtAllocFailure`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **A run can lead from `a` to `b`.** -/
inductive RunTo [Host] (exe : Executable) : MachineState → MachineState → Prop
  | refl (a : MachineState) : RunTo exe a a
  | step {a b c : MachineState} : StepTo exe a b → RunTo exe b c → RunTo exe a c

/-- **A stop inside one of the two setups**: an end of `TOPOLOGY`'s setup (`TopologyInitEnd`) that a run from its entry reaches, or a named end of `POOL`'s setup (`PoolInitEnd`), with a run from
its entry. -/
def SetupStop [Host] (st : MachineState) : Prop :=
  (TopologyInitEnd AtStop st ∧ ∃ m : MachineData, RunTo Host.exe ⟨m, Kraken.label! topologyInitLabel⟩ st) ∨
    ∃ m : MachineData, RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ st ∧ PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st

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
theorem eventually_runTo [Host] {exe : Executable} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 exe) Q s) : Eventually (step1 exe) (fun st ↦ Q st ∧ RunTo exe s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    exact .step _ (fun st ↦ mid st ∧ StepTo exe s st) (fun ht ↦ stepOn_mono (fun _ h ↦ ⟨h.1, h.2.2⟩) (stepOn_meet (hs ht))) fun st h ↦
      eventually_weaken _ _ _ st (fun _ h' ↦ ⟨h'.1, .step h.2 h'.2⟩) (ih st h.1)

variable [Host]

/-- **`TOPOLOGY`'s setup, its stops in `ColdStop`.** -/
theorem callOrStop_cold {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : CallOrStop (TopologyInitEnd AtStop) (Kraken.label! topologyInitLabel) P Q) :
    CallOrStop ColdStop (Kraken.label! topologyInitLabel) P Q := fun m hm ↦
  (eventually_runTo (h m hm)).mono fun _ hr ↦ hr.1.imp_right fun hs ↦ .inr (.inl ⟨hs, m, hr.2⟩)

/-- **`POOL`'s setup, its ends in `ColdStop`.** -/
theorem PoolInitEnds.cold {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitEnds rt S tb off) : PoolInitIn ColdStop rt S tb off := fun σ T m hm ↦
  (eventually_runTo (h σ T m hm)).mono fun _ hr ↦ hr.1.imp_right fun hs ↦ .inr (.inr ⟨m, hr.2, hs⟩)

end

end ProverX64V3Clmul.DispKit
