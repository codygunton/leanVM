module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotModel
import ProverAsm.Model.KeccakGkr.Open.SlotSlices
import ProverAsm.Model.KeccakGkr.Stage.OpenAt

/-!
# The slices at the steps' point, as the code makes them

`slot0_slices`: the table of slices where the rounds over the slot start is the model's `slot_slices`, which the code's dispatch computes.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open ProverAsm.Model.KeccakGkr (slotSlices size_slotSlices slotSlices_getD sliceTable_getD slotLog_shapeOf)
open ProverAsm.Model.KeccakGkr.Stage
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

public section

theorem shape_slotLog (c : OCall) : c.shape.slotLog = 6 := slotLog_shapeOf c.P

theorem shape_n (c : OCall) : c.shape.n = c.n := rfl

theorem slices_size (c : OCall) (rs : List E) : (slotSlices c.shape c.col rs).size = 4096 := by
  rw [size_slotSlices, shape_slotLog]; rfl

/-- **The slices are the model's.** -/
theorem slot0_slices (c : OCall) (hP : 5 ≤ c.P) (x : StepState) (hx : x.rs.length = c.nv) : (c.slot0 x).slotSlices 64 = (slotSlices c.shape c.col x.rs).toList := by
  have hs := slices_size c x.rs
  unfold SlotState.slotSlices
  refine Eq.trans (congrArg (fun f ↦ (List.range 64).flatMap f) (funext fun o ↦ ?_)) (flat_eq (n := 64) (φ := fun o z ↦ (Array.ofFn (n := 64) fun o : Fin 64 ↦ ((sliceTable c.input.col (c.P + 4) x.rs).getD o.val #[]).getD z 0).getD o 0) (by rw [hs]) fun o ho z hz ↦ ?_)
  · simp only [OCall.slot0, OCall.input, OpenInput.slotStart, List.map_map, Function.comp_def]
  · rw [ofFn_getD ho]
    dsimp only
    rw [sliceTable_getD _ _ _ ho hz, slotSlices_getD _ _ _ hx (show 8 ≤ c.P + 4 by omega) (by rw [shape_slotLog]; exact ho) hz]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    show (if (c.col.getD (i + 2 ^ (c.P + 4) * o) 0).lane.toNat.testBit z = true then _ else _) = if (c.col.getD (o * 2 ^ (c.P + 4) + i) 0).lane.toNat.testBit z = true then _ else _
    rw [Nat.add_comm i, Nat.mul_comm]

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot0_slices
