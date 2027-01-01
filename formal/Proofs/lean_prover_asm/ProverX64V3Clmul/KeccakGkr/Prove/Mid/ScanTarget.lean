import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanRun
import ProverX64V3Clmul.KeccakGkr.SlotWeights.Spec
import ProverX64V3Clmul.BitFold.Spec
import ProverAsm.Heavy

/-!
# C9.09: the weighted slots and the tables of `BitFold`

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open LeanVM.Protocol.Verifier (KeccakClaim)

/-- **C9.09: the scan of the weighted slots, `BitFold::new` and `slot_weights`.** In `Witness::prove`, from `slot_weights`' return (267) the run reaches 702 with the weighted slots of both tables in groups, or stops (`Scan702Stmt`).
`BitFold::new` builds the byte and the nibble tables of its weights. `slot_weights` returns the claim's weights of the slots, zeros among them, or stops. Each part has its code and its callees' contracts as premises. The scan is the
one of `Witness::prove`; `open` scans its own weights, which is C9.16. -/
def WeightScanAndBitTables [Host] (rt : Runtime) (S : Nat) : Prop :=
  Prove.Scan702Stmt Prove.ScanH ∧
    (∀ k, Placed ProverX64V3Clmul.Field.BitFoldNew.code k → MallocSpec rt S → MemsetSpec rt S → MemcpySpec rt S →
      ProverX64V3Clmul.BitFold.NewSpec rt S) ∧
    (∀ k Sc σ (X : ProverX64V3Clmul.Mle.FillTab.Disp) lines (sh : ProverAsm.Model.KeccakGkr.Shape) (c : KeccakClaim)
      pp wp first count (st : MachineState),
      Placed OpenSlotWeights.code k → ProverX64V3Clmul.Mle.EqTab.EqTableSpec rt Sc X → MallocSpec rt S →
      FreeSpec rt (S + SlotWeights.frameBytes) → st.pc = Host.addrOf k →
      let D := X.W lines st.data.dmem
      SlotWeights.SwPre rt S Sc σ X lines D sh c pp wp first count st.data →
      Eventually (step1 Host.exe) (fun e ↦ AtStop e ∨
        e.pc = retOf st.data ∧ rspOf e.data = rspOf st.data + 8#64 ∧
        SlotWeights.SwPost rt S σ X lines D sh c first count st.data e.data) st)

theorem WeightScanAndBitTables_holds [Host] {rt S} : WeightScanAndBitTables rt S := by
  refine ⟨Prove.scan_267_702, fun _ h1 h2 h3 h4 ↦ ProverX64V3Clmul.BitFold.new_spec h1 h2 h3 h4, ?_⟩
  intro k Sc σ X lines sh c pp wp first count st hp he hm hf hpc D hpre
  have h := SlotWeights.sw_spec hp he hm hf σ lines D sh c pp wp first count
  have hl : Host.addrOf k = Kraken.label! OpenSlotWeights.entryLabel := (hp.label (j := 0) rfl).symm
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  rw [hl]
  exact (h d hpre).mono fun e he ↦ he.symm

#guard_axioms WeightScanAndBitTables_holds

end Deployment.C9.Target
