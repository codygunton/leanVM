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

/-- **C9.09: the scan of the weighted slots, `BitFold::new` and `slot_weights`.** Each part has its code and its callees' contracts as premises.

- In `Witness::prove`, a run from `slot_weights`' return (267) reaches 702 with the weighted slots of both tables in groups (`ExitG`, `P702`), or stops after
  one of the calls of `scanStage` failed: a `malloc`, a `realloc` or the groups' `grow_one`. No bounds check on the way fails. The scan is the one of
  `Witness::prove`; `open` scans its own weights, which is C9.16.
- `BitFold::new` builds the byte and the nibble tables of its weights. It stops after one of its two `malloc`s failed (`nullCalls`), or, for a row that is
  not of one of the lengths `chunkCounts`, at a panic.
- `slot_weights` returns the claim's weights of the slots, zeros among them, or stops after its `malloc` or a call of `eq_table`'s contract (`calls`)
  failed. This holds for sizes that its checks take (`SwFits`) and under the condition `few` of `eq_table`'s contract.

Who gives the sizes: `swFits_prove` for the call in `Witness::prove`, from its precondition and the `1600` weights that `prove` asserts. `eqTable_named_libc`
gives `eq_table`'s contract, `few` being `FewThreads` (less than `2 ^ 56` threads), a fact about the machine; `growOne_named` gives `grow_one`'s. -/
def WeightScanAndBitTables [Host] (rt : Runtime) (S : Nat) : Prop :=
  (∀ k (c : Prove.Call) g (st : MachineState), Placed WitnessProve.code k → Prove.Entry c → MallocSpec c.rt c.S → ReallocSpec c.rt c.S →
      ProverX64V3Clmul.Runtime.GrowOneStopFor AllocStop ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S → Prove.At267 k c g st →
      Eventually (step1 Host.exe) (Prove.ExitG (StageStop (Prove.scanStage k) st) c k) st) ∧
    (∀ k σ ws m0, Placed ProverX64V3Clmul.Field.BitFoldNew.code k → MallocSpec rt S → MemsetSpec rt S → MemcpySpec rt S →
      ProverX64V3Clmul.BitFold.NewPre rt S σ ws m0 →
      Eventually (step1 Host.exe) (fun e ↦
        (e.pc = retOf m0 ∧ rspOf e.data = rspOf m0 + 8#64 ∧ ProverX64V3Clmul.BitFold.NewPost rt S σ ws m0 e.data) ∨
        (AtStop e ∧ ¬ (ws.length = 8 * (ws.length / 8) ∧ ws.length / 8 ∈ ProverX64V3Clmul.BitFold.chunkCounts)) ∨
        ClaimNull (ProverX64V3Clmul.BitFold.nullCalls k) e) ⟨m0, Kraken.label! ProverX64V3Clmul.BitFold.newLabel⟩) ∧
    (∀ k Sc σ (X : ProverX64V3Clmul.Mle.FillTab.Disp) lines (sh : ProverAsm.Model.KeccakGkr.Shape) (c : KeccakClaim)
      pp wp first count (st : MachineState) (calls : List (Kraken.Label × Int64)) (few : Prop),
      Placed OpenSlotWeights.code k →
      (∀ S σ lines D r, SpecNamed (failStage calls) few (Kraken.label! ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel)
        (ProverX64V3Clmul.Mle.EqTab.EqTabPre rt S Sc σ X lines D r) (ProverX64V3Clmul.Mle.EqTab.EqTabPost rt S σ X lines D r)) →
      MallocSpec rt S → FreeSpec rt (S + SlotWeights.frameBytes) → st.pc = Host.addrOf k →
      let D := X.W lines st.data.dmem
      SlotWeights.SwPre rt S Sc σ X lines D sh c pp wp first count st.data →
      Eventually (step1 Host.exe) (fun e ↦ StopIf (failStage (SlotWeights.swCalls k ++ calls)) (SlotWeights.SwFits sh c first count ∧ few) st e ∨
        e.pc = retOf st.data ∧ rspOf e.data = rspOf st.data + 8#64 ∧
        SlotWeights.SwPost rt S σ X lines D sh c first count st.data e.data) st)

theorem WeightScanAndBitTables_holds [Host] {rt S} : WeightScanAndBitTables rt S := by
  refine ⟨fun k c g st hp he hm hr hg hA ↦ Prove.scan_267_702_ends .stage hp he hm hr hg (.refl st) hA,
    fun k σ ws m0 h1 h2 h3 h4 h5 ↦ ProverX64V3Clmul.BitFold.new_ends h1 h2 h3 h4 h5, ?_⟩
  intro k Sc σ X lines sh c pp wp first count st calls few hp he hm hf hpc D hpre
  have h := SlotWeights.sw_named hp he hm hf σ lines D sh c pp wp first count
  have hl : Host.addrOf k = Kraken.label! OpenSlotWeights.entryLabel := (hp.label (j := 0) rfl).symm
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  rw [hl]
  exact (h d hpre).mono fun e he ↦ he.symm

#guard_axioms WeightScanAndBitTables_holds

end Deployment.C9.Target
