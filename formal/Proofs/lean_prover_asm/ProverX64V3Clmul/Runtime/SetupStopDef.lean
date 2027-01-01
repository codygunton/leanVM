module

public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
public import Elf.X64.Sym.Cfg.Step1
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Heavy

/-!
# The stops of `POOL`'s setup (x86-64)

`SetupStop`: a stop entry that a run of one of the two setups reaches; `ColdStop`: an allocation failure, or a `SetupStop`;
`poolInit_cold`: `POOL`'s setup with the stops `ColdStop`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **One step can lead from `a` to `b`**: `b` is in each set that the step surely reaches. -/
def StepTo (exe : Executable) (a b : MachineState) : Prop := ∀ Q : MachineState → Prop, _root_.step1 exe a Q → Q b

/-- **A run can lead from `a` to `b`.** -/
inductive RunTo (exe : Executable) : MachineState → MachineState → Prop
  | refl (a : MachineState) : RunTo exe a a
  | step {a b c : MachineState} : StepTo exe a b → RunTo exe b c → RunTo exe a c

/-- **A stop inside one of the two setups**: a stop entry that a run from the entry of `TOPOLOGY`'s setup reaches, or a named end of `POOL`'s setup (`PoolInitEnd`), with a run from
its entry. -/
def SetupStop [Host] (st : MachineState) : Prop :=
  (AtStop st ∧ ∃ m : MachineData, RunTo Host.exe ⟨m, Kraken.label! topologyInitLabel⟩ st) ∨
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
theorem eventually_runTo {exe : Executable} {tp : UInt64} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1At tp exe) Q s) : Eventually (step1At tp exe) (fun st ↦ Q st ∧ RunTo exe s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    exact .step _ (fun st ↦ mid st ∧ StepTo exe s st) (fun ht ↦ all_meet (hs ht)) fun st h ↦
      eventually_weaken _ _ _ st (fun _ h' ↦ ⟨h'.1, .step h.2 h'.2⟩) (ih st h.1)

variable [Host]

/-- **`TOPOLOGY`'s setup, its stops in `ColdStop`.** -/
theorem callOrStop_cold {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : CallOrStop AtStop (Kraken.label! topologyInitLabel) P Q) :
    CallOrStop ColdStop (Kraken.label! topologyInitLabel) P Q := fun m hm ↦
  (eventually_runTo (h m hm)).mono fun _ hr ↦ hr.1.imp_right fun hs ↦ .inr (.inl ⟨hs, m, hr.2⟩)

/-- **`POOL`'s setup, its ends in `ColdStop`.** -/
theorem PoolInitEnds.cold {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitEnds rt S tb off) : PoolInitIn ColdStop rt S tb off := fun σ T m hm ↦
  (eventually_runTo (h σ T m hm)).mono fun _ hr ↦ hr.1.imp_right fun hs ↦ .inr (.inr ⟨m, hr.2, hs⟩)

/-- **The same from `PoolInitSpec`.** -/
theorem poolInit_cold (hdk : DfKept) {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitSpec rt S tb off) :
    PoolInitIn ColdStop rt S tb off := (PoolInitEnds.of_spec hdk h).cold

end

end ProverX64V3Clmul.DispKit
