import ProverX64V3Clmul.KeccakGkr.OpenFn.Row
import ProverAsm.Heavy

/-!
# C9.16: the rounds over the step of the opening

`OpenStepRounds` is the row's text, on the entry and the cuts of `Rows/Open.lean`. An example of its premises, with two threads, is `open_row_two` (`Runtime/Witness/Joint/States/OpenRowTwo.lean`).
-/

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open ProverX64V3Clmul.KeccakGkr.Rows

/-- **C9.16, the rounds over the step** (`step_sumcheck`): from the entry of `open` to two cuts.

*The head of each round* (block 208), for each `r` below the number of the steps' variables: `γ` is drawn, and `r` rounds are done. There the machine holds the specification's state (`openSteps r`): the
transcript with the `r` messages, the challenges in the order of the draws, and the table that is left, a row for each step: the two weights and then the two sums. For `r = 0` this is the batching of the three
claims: the last layer's against its step weight, and the instance's two against the equality table, by `γ` and `γ²`. So the sums that the code makes after `γ` are the specification's. Each next message is a
function of these rows.

*The rounds are done* (block 303): the point has a challenge for each of the steps' variables, its buffer is the one that the slots' part reads, and of the one row that is left the code keeps the two weights, each with its third
word at another place than the first two.

Whether the thread itself or the pool's workers add the sums up is not visible in the state. The one other end is a refused allocation. -/
def OpenStepRounds [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ r, FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ r < a.rounds → st.pc = Kraken.label! ".LOpenOpen_208" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSteps r) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ RowsHeld own m0 (2 ^ (a.rounds - r)) x st.data) ∧
  FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = Kraken.label! ".LOpenOpen_303" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSteps a.rounds) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ EsAt st.data.dmem (opf m0 736) [x.gamma] ∧ StepPoint own m0 x.rs st.data ∧
    SplitAt st.data.dmem (opf m0 64) (opf m0 168) ((x.rows 1).getD 0 0) ∧ SplitAt st.data.dmem (opf m0 240) (opf m0 568) ((x.rows 1).getD 1 0)

theorem OpenStepRounds_holds [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} : OpenStepRounds rt S0 Sw tb cell off := by
  refine ⟨fun r hB hO k hp S a m0 hS hb h ↦ ?_, fun hB hO k hp S a m0 hS hb h ↦ (ProverX64V3Clmul.KeccakGkr.OpenFn.open_steps_row hB hO hp hS hb h).2⟩
  by_cases hr : r < a.rounds
  · exact ((ProverX64V3Clmul.KeccakGkr.OpenFn.open_steps_row hB hO hp hS hb h).1 r hr).mono fun _ h ↦ h.imp_left fun h _ ↦ h
  · exact .done _ (.inl fun h ↦ absurd h hr)

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.OpenStepRounds_holds
