import ProverX64V3Clmul.Runtime.Witness.Joint.FinishTwo
import ProverX64V3Clmul.Pool.EarlyTarget
import ProverAsm.Heavy

/-!
# P.05: `finish` to its call of `RowSet::append`, at one state with two threads

**`finish_to_append_met`**: all premises of `Deployment.P05.Target.finish_to_append` hold at the state of `finish_append_two` (directive 3625 of `segments::run`, two threads and
two outputs), and the row's statement applied there.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Fixups

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Pool.FinishCall

/-- **The row's premises hold together**, with the statement applied: from this state `finish` comes to its call of `RowSet::append`, or the run stops at a failed allocation. -/
theorem finish_to_append_met : ∃ (_ : Host) (F : FinG) (st : MachineState), F.T = 2 ∧ F.L = 2 ∧ st.data.dmem = F.d ∧
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ F.LanesFit) st' ∨ st'.pc = Kraken.label! ProverX64V3Clmul.Trace.Append.rowSetAppendSym) st := by
  obtain ⟨_, F, _, _, _, _, _, _, st, ⟨t1, t2⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := finish_append_two
  exact ⟨_, F, st, t1, t2, a17, (Deployment.P05.Target.finish_to_append_holds a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17).mono fun _ h ↦ h.imp_right (·.1)⟩

#guard_axioms finish_to_append_met

end ProverX64V3Clmul.Runtime.Witness.Joint.Fixups
