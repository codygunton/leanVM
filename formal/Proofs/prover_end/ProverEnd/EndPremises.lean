module

public import ProverAsm.Witness.ColdNoBuild
public import ProverAsm.Witness.ProgramEnds
public import ProverEnd.AnyCall
import ProverEnd.ReplayParts
import ProverAsm.Heavy

/-!
# The premises of the end theorems on one execution hold together, with the replay (x86-64)

The end theorems of P.05, P.06 and P.08 on one given execution take, beside the premises listed in `EntryPremises` and `ProgramPremises`, that each execution of the statement has a replay. `replay_of_execute`: it has one, for each input. So:

- **`entry_premises`**: every premise of `p05_call`, `pool_at_prove_run`, `prove_execution_path`, `publication_ends` and `publication_ends_run` holds at one first call of Prove, on one execution;
- **`program_premises`**: every premise of `program_execution_path`, `program_call_row`, `call_row` and `publication_exact_plain` holds at one call of `cpu::prove`, on one execution.

**They show that the premises do not exclude each other, and no more**, on a model host with a model library. Which end an execution comes to is not said.
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Contract.Prove ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Model.End (ReplayFacts)
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverAsm.Witness.ColdCall ProverAsm.Witness.ProgramEnds
open ProverX64V3Clmul.Execute.ExecOnce

public section

/-- Each execution of the statement has a replay: the premise `hrep` of the end theorems. -/
theorem replay_of_execute (x : ProverAsm.Statement.Input) : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps :=
  fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- **Every premise at Prove's entry, on one execution.** -/
theorem entry_premises : ∃ (_ : Host) (b : ProverX64V3Clmul.Shim.Ctx) (R M : BitVec 64 → Prop) (tb : BitVec 64) (off Sw S Sc ke kp k ks kw : Nat) (T : Nat → MachineState),
    EntryPremises b wInput R M tb off Sw S Sc ke kp k ks kw none T bumpW seenE ∧ (∃ ex, wInput.execution = .ok ex) ∧
      ∀ ex, wInput.execution = .ok ex → ∃ Rp : ReplayFacts wInput.prog wInput.input ex, ReplayParts wInput.prog wInput.input wInput.adv ex Rp.steps := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, h, hx, -⟩ := cold_entry (Sl := 0) (by decide)
  exact ⟨_, b, R, M, _, _, Sw, S, Sc, ke, kp, k, ks, kw, T, h, hx, replay_of_execute _⟩

/-- **Every premise at `cpu::prove`'s call, on one execution.** -/
theorem program_premises : ∃ (_ : Host) (rt : Runtime) (T Sw S Sc ke kp k ks kw : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData)
    (r : Nat → MachineState) (y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow) (es : List ProverAsm.Model.Trace.Emit),
    ProgramPremises rt T Sw S Sc ke kp k ks kw σ wInput program bl tb off H m r y es ∧ (∃ ex, wInput.execution = .ok ex) ∧
      ∀ ex, wInput.execution = .ok ex → ∃ Rp : ReplayFacts wInput.prog wInput.input ex, ReplayParts wInput.prog wInput.input wInput.adv ex Rp.steps := by
  obtain ⟨rt, T, Sw, S, Sc, ke, kp, k, ks, kw, σ, bl, tb, off, H, m, r, y, es, h, hx⟩ := warm_program
  exact ⟨_, rt, T, Sw, S, Sc, ke, kp, k, ks, kw, σ, _, bl, tb, off, H, m, r, y, es, h, hx, replay_of_execute _⟩

end

#guard_axioms entry_premises
#guard_axioms program_premises

end ProverEnd
