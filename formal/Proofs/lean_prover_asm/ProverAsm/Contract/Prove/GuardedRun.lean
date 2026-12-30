module

public import ProverAsm.Contract.Prove.PublishCut
import ProverAsm.Heavy

/-!
# The run up to the first exit or stop

- `eventually_first`: each run to `P` is a run that makes no step from a `Bad` state, to `P` or to a `Bad` state;
- `EarlyExit`, `Guarded`: a state at a named exit or at a stop, and a step from a state that is none;
- **`publish_run_guarded`**: `publish_run`'s ends, reached with no `EarlyExit` before, or an `EarlyExit` came first.

**Open: exactly the end `EarlyExit`.** Nothing here excludes it. The contracts of the library say where a call ends, and not which addresses it passes.
-/

namespace ProverAsm.Contract.Prove

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-- **An exit or a stop**: the state is at one of `exits`, at a stop entry or at an allocation failure's. -/
def EarlyExit [Host] (exits : List Int64) (st : MachineState) : Prop := st.pc ∈ exits ∨ AtStop st ∨ AtAllocFailure st

/-- **A guarded step**: one from a state that is no `EarlyExit`. -/
def Guarded [Host] (exits : List Int64) (st : MachineState) (next : MachineState → Prop) : Prop := ¬ EarlyExit exits st ∧ step1 Host.exe st next

end

public section

/-- **A run up to the first `Bad` state**: each run to `P` is one with no step from a `Bad` state, to `P` or to a `Bad` state. -/
theorem eventually_first {step : MachineState → (MachineState → Prop) → Prop} {P Bad : MachineState → Prop} {s : MachineState} (h : Eventually step P s) :
    Eventually (fun st next ↦ ¬ Bad st ∧ step st next) (fun st ↦ P st ∨ Bad st) s := by
  induction h with
  | done s hp => exact .done _ (.inl hp)
  | step s mid hs _ ih =>
    by_cases hb : Bad s
    · exact .done _ (.inr hb)
    · exact .step _ mid ⟨hb, hs⟩ ih

variable [Host]

/-- **Each run is guarded up to the first exit or stop.** -/
theorem eventually_guarded {P : MachineState → Prop} {s : MachineState} (exits : List Int64) (h : Eventually (step1 Host.exe) P s) :
    Eventually (Guarded exits) (fun st ↦ P st ∨ EarlyExit exits st) s := eventually_first h

/-! ## The published run -/

/-- **`publish_run` with the guard.** `h` is its conclusion. The run goes from `cpu::prove`'s entry to directive 23 with the published run, or to a stop of `Stp`, with no `EarlyExit`
before: no return of this call, no arrival at 23 or 67, no stop. From 23 it goes to 69 in the same way. **Or an `EarlyExit` came first**: this second end is exactly the open
property, and nothing here excludes it. -/
theorem publish_run_guarded [CallShape] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off Sc kp ke ρ : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {σ0 : RtState} {m0 : MachineData} {Stp : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ P ebl kbl σ H, e.mem.pages ≤ P ∧ AtPublished kp rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
      (e.unconstrainedReads = [] → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ mx σ1 H1, ExecutionArgs m0 mx ∧
        ProverX64V3Clmul.Shim.ProveExec.At69 mx st'.data ∧
        ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx) st)) s) :
    Eventually (Guarded [retOf m0, Host.addrOf (kp + 23), Host.addrOf (kp + 67)]) (fun st ↦ (Stp st ∨ ∃ P ebl kbl σ H, e.mem.pages ≤ P ∧
      AtPublished kp rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
      (e.unconstrainedReads = [] → Eventually (Guarded [retOf m0, Host.addrOf (kp + 67), Host.addrOf (ke + 69)]) (fun st' ↦ (st'.pc = Host.addrOf (ke + 69) ∧ ∃ mx σ1 H1,
        ExecutionArgs m0 mx ∧ ProverX64V3Clmul.Shim.ProveExec.At69 mx st'.data ∧
        ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx) ∨
        EarlyExit [retOf m0, Host.addrOf (kp + 67), Host.addrOf (ke + 69)] st') st)) ∨
      EarlyExit [retOf m0, Host.addrOf (kp + 23), Host.addrOf (kp + 67)] st) s :=
  eventually_guarded _ (h.mono fun _ ↦ Or.imp_right fun ⟨P, ebl, kbl, σ, H, h1, h2, h3⟩ ↦ ⟨P, ebl, kbl, σ, H, h1, h2, fun hu ↦ eventually_guarded _ (h3 hu)⟩)

end

#guard_axioms eventually_first
#guard_axioms publish_run_guarded

end ProverAsm.Contract.Prove
