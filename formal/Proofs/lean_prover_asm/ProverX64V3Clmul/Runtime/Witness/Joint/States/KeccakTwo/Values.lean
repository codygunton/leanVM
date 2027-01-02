import ProverX64V3Clmul.KeccakGkr.Prove.Contract
import ProverAsm.Model.KeccakGkr.Open.Commit
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Model.KeccakGkr.Witness.Equiv
import ProverAsm.Heavy

/-!
# The values of a small Keccak reduction: one step

The reduction has one step, whose input lanes are `1` to `25`. `colV` is the column that the build commits for it, `wV` the witness that `from_committed` rebuilds from the column, `outV` an output claim. All are
terms of the model; no proof evaluates them. The shape has `2 ^ 9` instances, so one block, and the witness has one extent of one block and no padding.
-/

namespace ProverAsm.Witness.KeccakTwo

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Witness ProverAsm.Model.KeccakGkr.Stage

/-- The step's input. -/
def laneV : KeccakState := Vector.ofFn fun i : Fin 25 ↦ UInt64.ofNat (i.val + 1)

/-- The inputs: one step. -/
def inputsV : Array KeccakState := #[laneV]

/-- **The committed column**, `2 ^ 15` words: 50 slots of `2 ^ 9` instances, and 14 spare. -/
@[irreducible] def colV : Array K :=
  Array.ofFn (n := 2 ^ 15) fun i ↦ K.ofLane (writeCommitted ⟨9, 12⟩ inputsV (fun _ ↦ 0) (2 ^ 15) (fun _ ↦ 0) i)

/-- **The rebuilt witness.** -/
def wV : WitnessM := stageWitness 1 colV fun _ ↦ 0

/-- The words of its one extent. -/
@[irreducible] def wordsV : Buf := ((List.range 1).foldl (fun m g ↦ fromCommittedChunk ⟨9, 12⟩ (colBuf colV) (Extent.new 0 1 fun _ ↦ 0) g m) ⟨fun _ ↦ 0, fun _ ↦ 0⟩).ext

/-- **An output claim** of the witness's shape: a point of nine scalars, a weight for each of the 1600 positions, one for each slot and bit of the committed block. -/
def outV : OutputClaim := ⟨List.replicate 9 1, List.replicate 1600 1, 1, Array.replicate 4096 1⟩

theorem colV_size : colV.size = 2 ^ 15 := by
  unfold colV
  exact Array.size_ofFn

theorem packV : packLog 1 = 5 := by decide +kernel

theorem shapeV : toGkrShape (ProverAsm.Model.Orch.shape 1) = ⟨9, 12⟩ := by
  have h : (ProverAsm.Model.Orch.shape 1).nLog = 9 := by decide +kernel
  unfold toGkrShape
  rw [h]
  rfl

/-- **The column is the one that the build writes** for the input. -/
theorem colV_written : WrittenBy (packLog 1) inputsV colV := by
  rw [packV]
  refine ⟨fun _ ↦ 0, 2 ^ 15, fun _ ↦ 0, fun i hi ↦ ?_⟩
  have hi : i < 2 ^ 15 := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [colV_size]; exact hi)]
  unfold colV
  rw [Array.getElem_ofFn]
  rfl

/-- It has the protocol's layout. -/
theorem colV_of : ColOf 5 inputsV (colBuf colV) := colOf_of_writtenBy (Nat.le_refl 5) (packV ▸ colV_written)

theorem wV_eq : wV = fromCommitted ⟨9, 12⟩ 1 (colBuf colV) fun _ ↦ 0 := by
  unfold wV stageWitness
  rw [shapeV]

theorem validV : (Witness.Shape.mk 9 12).Valid := ⟨by decide, by decide, by decide⟩

theorem blocksV : (Witness.Shape.mk 9 12).nBlocks = 1 := by decide

theorem wV_shape : wV.shape = ⟨9, 12⟩ := by rw [wV_eq]; rfl

theorem wV_written : wV.written = 1 := by rw [wV_eq]; rfl

theorem wV_extents : wV.extents = [⟨0, 1, wordsV⟩] := by
  rw [wV_eq, fromCommitted_extents]
  unfold wordsV
  rfl

theorem wV_padding : wV.padding = none := by
  rw [wV_eq]
  show (padding ⟨9, 12⟩ 1 fun _ ↦ 0).map (·.1) = none
  rw [padding, ite_eq_right (by rw [blocksV]; decide)]
  rfl

/-- **The column's first 25 slots are the inputs**, and no input is past the written block. -/
theorem colV_inputs : ∀ l < 25, ∀ x < (1 + 511) / 512 * 512, colBuf colV (l * (Witness.Shape.mk 9 12).n + x) = Keccak.lane (inputOf inputsV x) l := fun l hl x hx ↦ by
  have h := colV_of l (by omega) x (by omega)
  rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl] at h
  exact h

theorem inputsV_past : ∀ x, (1 + 511) / 512 * 512 ≤ x → inputOf inputsV x = zeroState := fun x hx ↦ by
  unfold inputOf
  rw [Array.getElem?_eq_none (by show 1 ≤ x; omega)]
  rfl

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.colV_written
#guard_axioms ProverAsm.Witness.KeccakTwo.wV_extents
#guard_axioms ProverAsm.Witness.KeccakTwo.colV_inputs
