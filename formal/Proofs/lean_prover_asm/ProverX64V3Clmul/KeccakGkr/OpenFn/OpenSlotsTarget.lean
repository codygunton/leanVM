import ProverX64V3Clmul.KeccakGkr.OpenFn.Row
import ProverAsm.Heavy

/-!
# C9.17: the slots, the slices and the whole opening

`SlotSumcheck` is the row's text, on the entry and the cuts of `Rows/Open.lean`. An example of its premises, with two threads, is `open_row_two` (`Runtime/Witness/Joint/States/OpenRowTwo.lean`).
-/

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.KeccakGkr.Prove (drive OpenKPost)
open ProverX64V3Clmul.KeccakGkr.Rows
open LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier

/-- **C9.17, the slots, the slices and the whole opening** (`slot_slices`, `slot_sumcheck`): from the entry of `open` to three cuts.

*The head of each of the six rounds over the slot* (block 426): the machine holds the specification's state (`openSlots r`). For `r = 0` the slices' table has the 64 slices of each of the 64 slots at the steps'
point, also of the slots that no claim weighs, and the weights' table the three claims' weights, batched.

*The rounds are done* (block 446): one slot is left. Its 64 slices are at R14, and the point has six challenges more, at R12. No slice is sent yet.

*The return*: the landed postcondition (`OpenKPost`): the transcript has the whole opening, so the 64 slices are sent once and in their order, and the result has the point, the steps' challenges before the slots', and
the slices. `OpenEntry.model` says that this is the specification's opening. So the three give `open`'s contract with a refused allocation as its one other end. -/
def SlotSumcheck [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ r < qkeccakSlotBits, FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = Kraken.label! ".LOpenOpen_426" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSlots r) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧ SlotsHeld own m0 (2 ^ (qkeccakSlotBits - r)) x st.data) ∧
  (FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = Kraken.label! ".LOpenOpen_446" ∧ ∃ σ' lines own x sp pf, OpenKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.input.openSlots qkeccakSlotBits) a.sponge a.proof = some (x, sp, pf) ∧ OpenTranscript own σ' a m0 sp pf st.data ∧
    reg st.data .r13 = 64 ∧ BufHeld own st.data.dmem (reg st.data .r14) x.slices ∧ reg st.data .rbp = BitVec.ofNat 64 x.rs.length ∧ BufHeld own st.data.dmem (reg st.data .r12) x.rs ∧ StepPoint own m0 x.steps.rs st.data) ∧
  FromOpening rt S0 Sw tb cell off fun S a m0 st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    OpenKPost rt S a.σ a.X a.lines a.shape a.col a.claim a.moved a.sponge a.proof a.openings a.heap m0 st.data

theorem SlotSumcheck_holds [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} : SlotSumcheck rt S0 Sw tb cell off :=
  ⟨fun r hr hB hO _ hp _ _ _ hS hb h ↦ (ProverX64V3Clmul.KeccakGkr.OpenFn.open_slots_row hB hO hp hS hb h).1 r hr,
    fun hB hO _ hp _ _ _ hS hb h ↦ (ProverX64V3Clmul.KeccakGkr.OpenFn.open_slots_row hB hO hp hS hb h).2.1,
    fun hB hO _ hp _ _ _ hS hb h ↦ (ProverX64V3Clmul.KeccakGkr.OpenFn.open_slots_row hB hO hp hS hb h).2.2⟩

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.SlotSumcheck_holds
