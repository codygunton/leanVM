import ProverAsm.Model.Bus.Leaves.Target
import ProverAsm.Model.RingSwitch.Target

/-!
# The two model targets' premises hold

Neither row speaks of a host; their premises are of the model alone.

- `Model/Bus/Leaves/Target.lean`: `target_eq` takes `Tiling blocks lens`, a block of `blocks` and a row below its
  height. One side with one block of four rows, laid out by `layout`, tiles its leaves (`tiling_leafBlocks`), and its
  block holds row `0`.
- `Model/RingSwitch/Target.lean`: `sumcheckClaim_eq` takes 64 slices and 16 challenges.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Model.Bus.Leaves ProverAsm.Model.RingSwitch

/-- One block of four rows and no coordinate. -/
def blk4 : ProverAsm.Model.Bus.Leaves.Block := ⟨2, 4, []⟩

/-- One side with that block, laid out by `layout`. -/
def side4 : List Side := [([blk4], layout [blk4], #[], 0)]

/-- **The leaves' target**: the side tiles its leaves, and the leaf at row `0` of its block is the block's. -/
example : Tiling (leafBlocks side4 0) (fun s ↦ sideLen (side4.getD s default)) ∧
    leafBlock 0 0 ((layout [blk4]).offsets.getD 0 0) #[] 0 blk4 ∈ leafBlocks side4 0 ∧
    target (leafBlocks side4 0) #[] 0 ((layout [blk4]).offsets.getD 0 0 + 0) =
      (leafBlock 0 0 ((layout [blk4]).offsets.getD 0 0) #[] 0 blk4).leafAt #[] 0 := by
  have ht := tiling_leafBlocks side4 0 fun s hs ↦ by
    obtain rfl : s = 0 := by simp [side4] at hs; omega
    rfl
  have ha : leafBlock 0 0 ((layout [blk4]).offsets.getD 0 0) #[] 0 blk4 ∈ leafBlocks side4 0 :=
    leafBlock_mem (sides := side4) (s := 0) (b := 0) (by decide) (by decide)
  exact ⟨ht, ha, target_eq #[] ht ha (by decide)⟩

/-- **The ring switch's target**: 64 slices and 16 challenges meet `sumcheckClaim_eq`'s premises. -/
example : sumcheckClaim (Array.replicate 64 0) (buildCoordinateWeights (List.replicate 16 0)) =
    ringTarget (Array.replicate 64 (0 : E)).toList ((List.replicate 16 (0 : E)).take ringMapWidth)
      ((List.replicate 16 (0 : E)).drop ringMapWidth) :=
  sumcheckClaim_eq _ _ (by simp) (by simp)

end ProverX64V3Clmul.Runtime.Witness.Joint
