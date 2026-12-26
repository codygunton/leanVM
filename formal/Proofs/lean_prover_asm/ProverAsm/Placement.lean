module

public import Bridge.ProverAsm.StatementX64.Functions

/-!
# Every function of the prover pin placed

Written by `rustc_prover/ingest/placement.py`. For each ingested function `F` of code directory `Dir`,
`Dir.placed_of_F`: from `AllPlaced`, `ProverX64V3Clmul.Dir.F.code` is `Placed` somewhere in the host's program
(`placed_of_mem`: the `i`th function of a list of `proverDirs`).
-/

namespace ProverAsm.Placement

open NativeRustcX64 ProverAsm.Statement.X64

public section

variable [Host] (hP : AllPlaced)
include hP

/-- The `i`th function of a list of `proverDirs` is placed. -/
theorem placed_of_mem {d : List (String × Program)} (hd : d ∈ proverDirs) {i : Nat} (hi : i < d.length) :
    ∃ k, Placed d[i].2 k :=
  hP _ (List.mem_flatten.2 ⟨d, hd, List.getElem_mem hi⟩)

namespace Bus

theorem placed_of_BuildLeavesClosure8Closure0 : ∃ k, Placed ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 0) (by decide)
theorem placed_of_BuildLeavesClosure8Shim : ∃ k, Placed ProverX64V3Clmul.Bus.BuildLeavesClosure8Shim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 1) (by decide)
theorem placed_of_BusFormScaled : ∃ k, Placed ProverX64V3Clmul.Bus.BusFormScaled.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 2) (by decide)
theorem placed_of_CallOnceShim : ∃ k, Placed ProverX64V3Clmul.Bus.CallOnceShim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 3) (by decide)
theorem placed_of_CallOnceShim2 : ∃ k, Placed ProverX64V3Clmul.Bus.CallOnceShim2.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 4) (by decide)
theorem placed_of_CallOnceShim3 : ∃ k, Placed ProverX64V3Clmul.Bus.CallOnceShim3.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 5) (by decide)
theorem placed_of_Closure0Closure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 6) (by decide)
theorem placed_of_Closure0Closure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 7) (by decide)
theorem placed_of_Closure0Closure0Shim : ∃ k, Placed ProverX64V3Clmul.Bus.Closure0Closure0Shim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 8) (by decide)
theorem placed_of_Closure10Closure2Closure0 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 9) (by decide)
theorem placed_of_Closure10Closure2Closure02 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure02.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 10) (by decide)
theorem placed_of_Closure10Closure2Closure03 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 11) (by decide)
theorem placed_of_Closure10Closure2Closure04 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure04.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 12) (by decide)
theorem placed_of_Closure10Closure2Closure05 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure05.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 13) (by decide)
theorem placed_of_Closure2Closure0 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure2Closure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 14) (by decide)
theorem placed_of_Closure3Closure0 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure3Closure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 15) (by decide)
theorem placed_of_Closure6Closure0Closure1 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 16) (by decide)
theorem placed_of_Closure6Closure0Shim : ∃ k, Placed ProverX64V3Clmul.Bus.Closure6Closure0Shim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 17) (by decide)
theorem placed_of_Closure7Closure0FromIter : ∃ k, Placed ProverX64V3Clmul.Bus.Closure7Closure0FromIter.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 18) (by decide)
theorem placed_of_ExpandClosure2 : ∃ k, Placed ProverX64V3Clmul.Bus.ExpandClosure2.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 19) (by decide)
theorem placed_of_FoldAndMessageClosure0Closure1 : ∃ k, Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 20) (by decide)
theorem placed_of_FoldAndMessageClosure0Shim : ∃ k, Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Shim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 21) (by decide)
theorem placed_of_FoldAndMessageScalarClosure0 : ∃ k, Placed ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 22) (by decide)
theorem placed_of_FoldClosure4 : ∃ k, Placed ProverX64V3Clmul.Bus.FoldClosure4.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 23) (by decide)
theorem placed_of_FoldClosure6Closure1 : ∃ k, Placed ProverX64V3Clmul.Bus.FoldClosure6Closure1.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 24) (by decide)
theorem placed_of_FoldClosure6Shim : ∃ k, Placed ProverX64V3Clmul.Bus.FoldClosure6Shim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 25) (by decide)
theorem placed_of_FoldScalarClosure2 : ∃ k, Placed ProverX64V3Clmul.Bus.FoldScalarClosure2.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 26) (by decide)
theorem placed_of_GkrCoarsen : ∃ k, Placed ProverX64V3Clmul.Bus.GkrCoarsen.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 27) (by decide)
theorem placed_of_GkrLeavesLeaves : ∃ k, Placed ProverX64V3Clmul.Bus.GkrLeavesLeaves.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 28) (by decide)
theorem placed_of_GkrProductsInto : ∃ k, Placed ProverX64V3Clmul.Bus.GkrProductsInto.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 29) (by decide)
theorem placed_of_GkrProveProductsWith : ∃ k, Placed ProverX64V3Clmul.Bus.GkrProveProductsWith.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 30) (by decide)
theorem placed_of_GkrQuaternaryLayerStateClosure0 : ∃ k, Placed ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 31) (by decide)
theorem placed_of_GkrQuaternaryLayerStateQuaternaryLayerState : ∃ k, Placed ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateQuaternaryLayerState.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 32) (by decide)
theorem placed_of_GkrQuaternaryLayerStateShim : ∃ k, Placed ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateShim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 33) (by decide)
theorem placed_of_GkrSplitEqSplitEq : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSplitEqSplitEq.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 34) (by decide)
theorem placed_of_GkrSumTasksClosure1 : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSumTasksClosure1.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 35) (by decide)
theorem placed_of_GkrSumTasksClosure12 : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSumTasksClosure12.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 36) (by decide)
theorem placed_of_GkrSumTasksClosure13 : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSumTasksClosure13.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 37) (by decide)
theorem placed_of_GkrSumTasksShim : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSumTasksShim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 38) (by decide)
theorem placed_of_GkrSumTasksShim2 : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSumTasksShim2.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 39) (by decide)
theorem placed_of_GkrSumTasksShim3 : ∃ k, Placed ProverX64V3Clmul.Bus.GkrSumTasksShim3.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 40) (by decide)
theorem placed_of_LeafAccumulateForm : ∃ k, Placed ProverX64V3Clmul.Bus.LeafAccumulateForm.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 41) (by decide)
theorem placed_of_LeafAddTerm : ∃ k, Placed ProverX64V3Clmul.Bus.LeafAddTerm.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 42) (by decide)
theorem placed_of_LeafBlockFill : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockFill.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 43) (by decide)
theorem placed_of_LeafBlockGrowOne : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 44) (by decide)
theorem placed_of_LeafBlockMap : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockMap.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 45) (by decide)
theorem placed_of_LeafBlockVec : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockVec.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 46) (by decide)
theorem placed_of_LeafBusFormBusForm : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBusFormBusForm.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 47) (by decide)
theorem placed_of_LeafBusFormVec3 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBusFormVec3.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 48) (by decide)
theorem placed_of_LeafBusProofBusProof : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBusProofBusProof.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 49) (by decide)
theorem placed_of_LeafColumnClaimGrowOne : ∃ k, Placed ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 50) (by decide)
theorem placed_of_LeafColumnClaimGuard : ∃ k, Placed ProverX64V3Clmul.Bus.LeafColumnClaimGuard.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 51) (by decide)
theorem placed_of_LeafColumnClaimIntoIter : ∃ k, Placed ProverX64V3Clmul.Bus.LeafColumnClaimIntoIter.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 52) (by decide)
theorem placed_of_LeafColumnClaimMap : ∃ k, Placed ProverX64V3Clmul.Bus.LeafColumnClaimMap.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 53) (by decide)
theorem placed_of_LeafCoordFromIter : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordFromIter.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 54) (by decide)
theorem placed_of_LeafCoordInPlaceDrop : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordInPlaceDrop.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 55) (by decide)
theorem placed_of_LeafCoordIntoIter : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordIntoIter.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 56) (by decide)
theorem placed_of_LeafCoordMap : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordMap.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 57) (by decide)
theorem placed_of_LeafCoordVec : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 58) (by decide)
theorem placed_of_LeafCoordVec2 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec2.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 59) (by decide)
theorem placed_of_LeafCoordVec22 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec22.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 60) (by decide)
theorem placed_of_LeafCoordVec3 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 61) (by decide)
theorem placed_of_LeafLayout : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLayout.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 62) (by decide)
theorem placed_of_LeafLeafBlockClosure0 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 63) (by decide)
theorem placed_of_LeafLeafBlockClosure02 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 64) (by decide)
theorem placed_of_LeafLeafBlockClosure03 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure03.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 65) (by decide)
theorem placed_of_LeafLeafBlockClosure04 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure04.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 66) (by decide)
theorem placed_of_LeafLeafBlockClosure05 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure05.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 67) (by decide)
theorem placed_of_LeafLeafBlockGrowOne : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockGrowOne.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 68) (by decide)
theorem placed_of_LeafLeafBlockNext : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 69) (by decide)
theorem placed_of_LeafLeafBlockVec : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockVec.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 70) (by decide)
theorem placed_of_LeafLeafBlockVec2 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockVec2.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 71) (by decide)
theorem placed_of_LeafLeafBlockVec3 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockVec3.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 72) (by decide)
theorem placed_of_LeafProveBalance : ∃ k, Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 73) (by decide)
theorem placed_of_LeafPushTerms : ∃ k, Placed ProverX64V3Clmul.Bus.LeafPushTerms.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 74) (by decide)
theorem placed_of_LeafSourceGrowOne : ∃ k, Placed ProverX64V3Clmul.Bus.LeafSourceGrowOne.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 75) (by decide)
theorem placed_of_MessageClosure0 : ∃ k, Placed ProverX64V3Clmul.Bus.MessageClosure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 76) (by decide)
theorem placed_of_MessageFlush : ∃ k, Placed ProverX64V3Clmul.Bus.MessageFlush.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 77) (by decide)
theorem placed_of_MessageSmallClosure4 : ∃ k, Placed ProverX64V3Clmul.Bus.MessageSmallClosure4.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 78) (by decide)
theorem placed_of_NextLevelClosure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Bus.NextLevelClosure0Closure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 79) (by decide)
theorem placed_of_NextLevelClosure0Shim : ∃ k, Placed ProverX64V3Clmul.Bus.NextLevelClosure0Shim.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 80) (by decide)
theorem placed_of_ProductsIntoClosure0 : ∃ k, Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 81) (by decide)
theorem placed_of_QuaternaryLayerStateLeaveGroups : ∃ k, Placed ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 82) (by decide)
theorem placed_of_RoundMessageScalarClosure1 : ∃ k, Placed ProverX64V3Clmul.Bus.RoundMessageScalarClosure1.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 83) (by decide)
theorem placed_of_TableSumcheckClaimsVec : ∃ k, Placed ProverX64V3Clmul.Bus.TableSumcheckClaimsVec.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 84) (by decide)
theorem placed_of_TableSumcheckMessageSmall : ∃ k, Placed ProverX64V3Clmul.Bus.TableSumcheckMessageSmall.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 85) (by decide)
theorem placed_of_TableSumcheckProve : ∃ k, Placed ProverX64V3Clmul.Bus.TableSumcheckProve.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 86) (by decide)
theorem placed_of_TableSumcheckTableInputVec : ∃ k, Placed ProverX64V3Clmul.Bus.TableSumcheckTableInputVec.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 87) (by decide)
theorem placed_of_TableSumcheckTableVec : ∃ k, Placed ProverX64V3Clmul.Bus.TableSumcheckTableVec.code k :=
  placed_of_mem hP (d := busFns) (List.Mem.head _) (i := 88) (by decide)

end Bus

namespace Commit

theorem placed_of_CutTreeGroupPositions : ∃ k, Placed ProverX64V3Clmul.Commit.CutTreeGroupPositions.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 0) (by decide)
theorem placed_of_CutTreeGroups : ∃ k, Placed ProverX64V3Clmul.Commit.CutTreeGroups.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 1) (by decide)
theorem placed_of_LeafHasherHash : ∃ k, Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 2) (by decide)
theorem placed_of_MerkleBuilderAbsorb : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 3) (by decide)
theorem placed_of_MerkleBuilderComplete : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 4) (by decide)
theorem placed_of_MerkleBuilderFinish : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 5) (by decide)
theorem placed_of_MerkleBuilderNew : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 6) (by decide)
theorem placed_of_MerkleProgressClosure0 : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 7) (by decide)
theorem placed_of_MerkleProgressClosure02 : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 8) (by decide)
theorem placed_of_MerkleProgressProgress : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 9) (by decide)
theorem placed_of_MerkleProgressShim : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleProgressShim.code k :=
  placed_of_mem hP (d := commitFns) (List.Mem.tail _ (List.Mem.head _)) (i := 10) (by decide)

end Commit

namespace Execute

theorem placed_of_ExecErrorNew : ∃ k, Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 0) (by decide)
theorem placed_of_ExecuteCellClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 1) (by decide)
theorem placed_of_ExecuteCellGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 2) (by decide)
theorem placed_of_ExecuteCellHashMap : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellHashMap.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 3) (by decide)
theorem placed_of_ExecuteCellVec : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellVec.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 4) (by decide)
theorem placed_of_ExecuteExecErrorResult : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 5) (by decide)
theorem placed_of_ExecuteExecErrorResult2 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 6) (by decide)
theorem placed_of_ExecuteExecute : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecute.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 7) (by decide)
theorem placed_of_ExecuteExecuteOnce : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 8) (by decide)
theorem placed_of_ExecuteExecuteWith : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 9) (by decide)
theorem placed_of_ExecuteExecutionExecution : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecutionExecution.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 10) (by decide)
theorem placed_of_ExecuteFoldClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 11) (by decide)
theorem placed_of_ExecuteFoldClosure02 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 12) (by decide)
theorem placed_of_ExecuteFoldClosure03 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 13) (by decide)
theorem placed_of_ExecuteFoldHashMap : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldHashMap.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 14) (by decide)
theorem placed_of_ExecuteFoldInsert : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 15) (by decide)
theorem placed_of_ExecuteMem : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteMem.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 16) (by decide)
theorem placed_of_ExecuteMem2 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteMem2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 17) (by decide)
theorem placed_of_ExecuteMemMem : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteMemMem.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 18) (by decide)
theorem placed_of_ExecuteOnceClosure3Closure0 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteOnceClosure3Closure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 19) (by decide)
theorem placed_of_ExecuteOnceClosure3Closure02 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteOnceClosure3Closure02.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 20) (by decide)
theorem placed_of_ExecuteOnceClosure3Closure03 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteOnceClosure3Closure03.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 21) (by decide)
theorem placed_of_ExecuteOnceClosure3Vec : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteOnceClosure3Vec.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 22) (by decide)
theorem placed_of_ExecutePlanClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecutePlanClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 23) (by decide)
theorem placed_of_ExecutePlanNext : ∃ k, Placed ProverX64V3Clmul.Execute.ExecutePlanNext.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 24) (by decide)
theorem placed_of_ExecutePlanPlan : ∃ k, Placed ProverX64V3Clmul.Execute.ExecutePlanPlan.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 25) (by decide)
theorem placed_of_ExecutePlanShim : ∃ k, Placed ProverX64V3Clmul.Execute.ExecutePlanShim.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 26) (by decide)
theorem placed_of_ExecuteRunClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 27) (by decide)
theorem placed_of_ExecuteRunClosure02 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 28) (by decide)
theorem placed_of_ExecuteRunRun : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunRun.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 29) (by decide)
theorem placed_of_ExecuteRunShim : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunShim.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 30) (by decide)
theorem placed_of_ExecuteRunShim2 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunShim2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 31) (by decide)
theorem placed_of_ExecuteRunVec : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunVec.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 32) (by decide)
theorem placed_of_ExecuteRunVec2 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 33) (by decide)
theorem placed_of_ExecuteWalkNext : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 34) (by decide)
theorem placed_of_FinishClosure2Closure0 : ∃ k, Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 35) (by decide)
theorem placed_of_FinishClosure2Shim : ∃ k, Placed ProverX64V3Clmul.Execute.FinishClosure2Shim.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 36) (by decide)
theorem placed_of_GPowExtend : ∃ k, Placed ProverX64V3Clmul.Execute.GPowExtend.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 37) (by decide)
theorem placed_of_GPowFind : ∃ k, Placed ProverX64V3Clmul.Execute.GPowFind.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 38) (by decide)
theorem placed_of_GPowLogMiss : ∃ k, Placed ProverX64V3Clmul.Execute.GPowLogMiss.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 39) (by decide)
theorem placed_of_GPowNew : ∃ k, Placed ProverX64V3Clmul.Execute.GPowNew.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 40) (by decide)
theorem placed_of_HintsBoundedDlog : ∃ k, Placed ProverX64V3Clmul.Execute.HintsBoundedDlog.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 41) (by decide)
theorem placed_of_HintsGPowClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 42) (by decide)
theorem placed_of_HintsGPowClosure02 : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowClosure02.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 43) (by decide)
theorem placed_of_HintsGPowGPow : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 44) (by decide)
theorem placed_of_HintsGPowShim : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowShim.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 45) (by decide)
theorem placed_of_HintsIndexIndex : ∃ k, Placed ProverX64V3Clmul.Execute.HintsIndexIndex.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 46) (by decide)
theorem placed_of_IndexInsert : ∃ k, Placed ProverX64V3Clmul.Execute.IndexInsert.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 47) (by decide)
theorem placed_of_IndexNew : ∃ k, Placed ProverX64V3Clmul.Execute.IndexNew.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 48) (by decide)
theorem placed_of_KeccakKeccakInput : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakKeccakInput.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 49) (by decide)
theorem placed_of_KeccakPlaceValue : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 50) (by decide)
theorem placed_of_MemClosure20 : ∃ k, Placed ProverX64V3Clmul.Execute.MemClosure20.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 51) (by decide)
theorem placed_of_MemConflict : ∃ k, Placed ProverX64V3Clmul.Execute.MemConflict.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 52) (by decide)
theorem placed_of_MemGrow : ∃ k, Placed ProverX64V3Clmul.Execute.MemGrow.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 53) (by decide)
theorem placed_of_MemLink : ∃ k, Placed ProverX64V3Clmul.Execute.MemLink.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 54) (by decide)
theorem placed_of_MemSpread : ∃ k, Placed ProverX64V3Clmul.Execute.MemSpread.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 55) (by decide)
theorem placed_of_MemoryWord : ∃ k, Placed ProverX64V3Clmul.Execute.MemoryWord.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 56) (by decide)
theorem placed_of_PredictionArgs : ∃ k, Placed ProverX64V3Clmul.Execute.PredictionArgs.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 57) (by decide)
theorem placed_of_PredictionOwn : ∃ k, Placed ProverX64V3Clmul.Execute.PredictionOwn.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 58) (by decide)
theorem placed_of_RowSetAppend : ∃ k, Placed ProverX64V3Clmul.Execute.RowSetAppend.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 59) (by decide)
theorem placed_of_SegmentClosure17 : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentClosure17.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 60) (by decide)
theorem placed_of_SegmentLink : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentLink.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 61) (by decide)
theorem placed_of_SegmentOver : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentOver.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 62) (by decide)
theorem placed_of_SegmentSpread : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentSpread.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 63) (by decide)
theorem placed_of_SegmentsEventGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 64) (by decide)
theorem placed_of_SegmentsFixupGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 65) (by decide)
theorem placed_of_SegmentsOverClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 66) (by decide)
theorem placed_of_SegmentsRun : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsRun.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 67) (by decide)
theorem placed_of_SegmentsSegment : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 68) (by decide)
theorem placed_of_SegmentsSegment2 : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegment2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 69) (by decide)
theorem placed_of_SegmentsSegmentSegment : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 70) (by decide)
theorem placed_of_StreamPop : ∃ k, Placed ProverX64V3Clmul.Execute.StreamPop.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 71) (by decide)
theorem placed_of_TraceDrowGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 72) (by decide)
theorem placed_of_TraceDrowGrowOne2 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 73) (by decide)
theorem placed_of_TraceKrowGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.TraceKrowGrowOne.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 74) (by decide)
theorem placed_of_TraceKrowPushMut : ∃ k, Placed ProverX64V3Clmul.Execute.TraceKrowPushMut.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 75) (by decide)
theorem placed_of_TraceRowSetRowSet : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowSetRowSet.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 76) (by decide)
theorem placed_of_TraceRowsClosure0 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 77) (by decide)
theorem placed_of_TraceRowsClosure02 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 78) (by decide)
theorem placed_of_TraceRowsClosure03 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 79) (by decide)
theorem placed_of_TraceRowsRows : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsRows.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 80) (by decide)
theorem placed_of_TraceRowsShim : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsShim.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 81) (by decide)
theorem placed_of_TraceRowsShim2 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsShim2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 82) (by decide)
theorem placed_of_TraceRowsShim3 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsShim3.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 83) (by decide)
theorem placed_of_TraceSrowGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.TraceSrowGrowOne.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 84) (by decide)
theorem placed_of_TraceTraceTrace : ∃ k, Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 85) (by decide)
theorem placed_of_TraceTraceTrace2 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code k :=
  placed_of_mem hP (d := executeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (i := 86) (by decide)

end Execute

namespace Field

theorem placed_of_BitFoldBitFoldBitFold : ∃ k, Placed ProverX64V3Clmul.Field.BitFoldBitFoldBitFold.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 0) (by decide)
theorem placed_of_BitFoldBitFoldVec : ∃ k, Placed ProverX64V3Clmul.Field.BitFoldBitFoldVec.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 1) (by decide)
theorem placed_of_BitFoldNew : ∃ k, Placed ProverX64V3Clmul.Field.BitFoldNew.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 2) (by decide)
theorem placed_of_F64Inv : ∃ k, Placed ProverX64V3Clmul.Field.F64Inv.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 3) (by decide)
theorem placed_of_FieldPowers : ∃ k, Placed ProverX64V3Clmul.Field.FieldPowers.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 4) (by decide)
theorem placed_of_Gf264F64GrowOne : ∃ k, Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 5) (by decide)
theorem placed_of_Gf264F64Vec : ∃ k, Placed ProverX64V3Clmul.Field.Gf264F64Vec.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 6) (by decide)
theorem placed_of_Gf264F64Vec2 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264F64Vec2.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 7) (by decide)
theorem placed_of_Gf264Frobenius : ∃ k, Placed ProverX64V3Clmul.Field.Gf264Frobenius.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 8) (by decide)
theorem placed_of_Gf264x3F192Enumerate : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Enumerate.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 9) (by decide)
theorem placed_of_Gf264x3F192F192 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192F192.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 10) (by decide)
theorem placed_of_Gf264x3F192Fmt : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Fmt.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 11) (by decide)
theorem placed_of_Gf264x3F192GrowOne : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 12) (by decide)
theorem placed_of_Gf264x3F192GrowOne2 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne2.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 13) (by decide)
theorem placed_of_Gf264x3F192GrowOne3 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 14) (by decide)
theorem placed_of_Gf264x3F192PushMut : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 15) (by decide)
theorem placed_of_Gf264x3F192PushMut2 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 16) (by decide)
theorem placed_of_Gf264x3F192Vec : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 17) (by decide)
theorem placed_of_Gf264x3F192Vec2 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec2.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 18) (by decide)
theorem placed_of_Gf264x3F192Vec3 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec3.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 19) (by decide)
theorem placed_of_Gf264x3F192Vec4 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 20) (by decide)
theorem placed_of_Gf264x3F192Vec5 : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec5.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 21) (by decide)
theorem placed_of_MleEvalParClosure0 : ∃ k, Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 22) (by decide)
theorem placed_of_MultilinearEqEval : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearEqEval.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 23) (by decide)
theorem placed_of_MultilinearEqTable : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearEqTable.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 24) (by decide)
theorem placed_of_MultilinearEqTableSerial : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearEqTableSerial.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 25) (by decide)
theorem placed_of_MultilinearFillEqDoubling : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 26) (by decide)
theorem placed_of_MultilinearFillEqTable : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 27) (by decide)
theorem placed_of_MultilinearFoldLadder : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 28) (by decide)
theorem placed_of_MultilinearMleEval : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearMleEval.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 29) (by decide)
theorem placed_of_MultilinearMleEvalPar : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 30) (by decide)
theorem placed_of_MultilinearPackedEq : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 31) (by decide)
theorem placed_of_PrimitivesLog2StrictUsize : ∃ k, Placed ProverX64V3Clmul.Field.PrimitivesLog2StrictUsize.code k :=
  placed_of_mem hP (d := fieldFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (i := 32) (by decide)

end Field

namespace Isa

theorem placed_of_AllocHandleAllocError : ∃ k, Placed ProverX64V3Clmul.Isa.AllocHandleAllocError.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 0) (by decide)
theorem placed_of_AllocRustOom : ∃ k, Placed ProverX64V3Clmul.Isa.AllocRustOom.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 1) (by decide)
theorem placed_of_ConvertsFromUtf8 : ∃ k, Placed ProverX64V3Clmul.Isa.ConvertsFromUtf8.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 2) (by decide)
theorem placed_of_ErrorError : ∃ k, Placed ProverX64V3Clmul.Isa.ErrorError.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 3) (by decide)
theorem placed_of_FieldKClosure0 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure0.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 4) (by decide)
theorem placed_of_FieldKClosure02 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure02.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 5) (by decide)
theorem placed_of_FieldKClosure03 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure03.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 6) (by decide)
theorem placed_of_FieldKClosure04 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure04.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 7) (by decide)
theorem placed_of_FieldKClosure05 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure05.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 8) (by decide)
theorem placed_of_FieldKFromIter : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKFromIter.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 9) (by decide)
theorem placed_of_FieldKVec : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKVec.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 10) (by decide)
theorem placed_of_FieldKVec2 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKVec2.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 11) (by decide)
theorem placed_of_HashKeccakHash : ∃ k, Placed ProverX64V3Clmul.Isa.HashKeccakHash.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 12) (by decide)
theorem placed_of_IndexSliceIndexFail : ∃ k, Placed ProverX64V3Clmul.Isa.IndexSliceIndexFail.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 13) (by decide)
theorem placed_of_IntoIterDyingNext : ∃ k, Placed ProverX64V3Clmul.Isa.IntoIterDyingNext.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 14) (by decide)
theorem placed_of_IsaCompiledProgramCompiledProgram : ∃ k, Placed ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 15) (by decide)
theorem placed_of_IsaOpGrowOne : ∃ k, Placed ProverX64V3Clmul.Isa.IsaOpGrowOne.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 16) (by decide)
theorem placed_of_IsaRHintClosure0 : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintClosure0.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 17) (by decide)
theorem placed_of_IsaRHintGrowOne : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintGrowOne.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 18) (by decide)
theorem placed_of_IsaRHintHashMap : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 19) (by decide)
theorem placed_of_IsaRHintInsert : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintInsert.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 20) (by decide)
theorem placed_of_IsaRHintOption : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintOption.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 21) (by decide)
theorem placed_of_IsaRHintPushMut : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintPushMut.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 22) (by decide)
theorem placed_of_IsaRHintRHint : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 23) (by decide)
theorem placed_of_IsaRHintVec : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintVec.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 24) (by decide)
theorem placed_of_LinuxHashmapRandomKeys : ∃ k, Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 25) (by decide)
theorem placed_of_MapIntoIter : ∃ k, Placed ProverX64V3Clmul.Isa.MapIntoIter.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 26) (by decide)
theorem placed_of_OnceCall : ∃ k, Placed ProverX64V3Clmul.Isa.OnceCall.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 27) (by decide)
theorem placed_of_OptionUnwrapFailed : ∃ k, Placed ProverX64V3Clmul.Isa.OptionUnwrapFailed.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 28) (by decide)
theorem placed_of_ProgramGPow : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramGPow.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 29) (by decide)
theorem placed_of_ProgramNew : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramNew.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 30) (by decide)
theorem placed_of_ProgramProgramProgram : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 31) (by decide)
theorem placed_of_RandomRandomState : ∃ k, Placed ProverX64V3Clmul.Isa.RandomRandomState.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 32) (by decide)
theorem placed_of_RawVecCapacityOverflow : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecCapacityOverflow.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 33) (by decide)
theorem placed_of_RawVecGrowOne : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecGrowOne.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 34) (by decide)
theorem placed_of_RawVecGrowOne2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 35) (by decide)
theorem placed_of_RawVecHandleError : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecHandleError.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 36) (by decide)
theorem placed_of_RawVecInnerFinishGrow : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 37) (by decide)
theorem placed_of_RawVecInnerFinishGrow2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 38) (by decide)
theorem placed_of_RawVecInnerFinishGrow3 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 39) (by decide)
theorem placed_of_ResultResult : ∃ k, Placed ProverX64V3Clmul.Isa.ResultResult.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 40) (by decide)
theorem placed_of_ResultUnwrapFailed : ∃ k, Placed ProverX64V3Clmul.Isa.ResultUnwrapFailed.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 41) (by decide)
theorem placed_of_RustcRustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 42) (by decide)
theorem placed_of_RustcRustAllocErrorHandler : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAllocErrorHandler.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 43) (by decide)
theorem placed_of_RustcRustAllocZeroed : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAllocZeroed.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 44) (by decide)
theorem placed_of_RustcRustRealloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustRealloc.code k :=
  placed_of_mem hP (d := isaFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (i := 45) (by decide)

end Isa

namespace Keccak

theorem placed_of_Keccak256KeccakF : ∃ k, Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k :=
  placed_of_mem hP (d := keccakFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) (i := 0) (by decide)
theorem placed_of_LanesFirstNonce : ∃ k, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k :=
  placed_of_mem hP (d := keccakFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) (i := 1) (by decide)
theorem placed_of_LanesHashManyFromStateUninit : ∃ k, Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k :=
  placed_of_mem hP (d := keccakFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) (i := 2) (by decide)
theorem placed_of_WitnessXor : ∃ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k :=
  placed_of_mem hP (d := keccakFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) (i := 3) (by decide)

end Keccak

namespace KeccakGkr

theorem placed_of_Closure0Closure0Next : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure0Next.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 0) (by decide)
theorem placed_of_Closure0Closure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 1) (by decide)
theorem placed_of_Closure0Closure12 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 2) (by decide)
theorem placed_of_Closure1Closure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 3) (by decide)
theorem placed_of_FoldGroup16 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup16.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 4) (by decide)
theorem placed_of_FoldGroup32 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup32.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 5) (by decide)
theorem placed_of_FoldGroup64 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup64.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 6) (by decide)
theorem placed_of_FoldGroup8 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.FoldGroup8.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 7) (by decide)
theorem placed_of_KeccakGkrOutputClaimOutputClaim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.KeccakGkrOutputClaimOutputClaim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 8) (by decide)
theorem placed_of_OpenAtInstanceClosure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 9) (by decide)
theorem placed_of_OpenAtInstanceShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenAtInstanceShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 10) (by decide)
theorem placed_of_OpenOpen : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 11) (by decide)
theorem placed_of_OpenRowsAndSumsClosure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 12) (by decide)
theorem placed_of_OpenRowsAndSumsClosure12 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 13) (by decide)
theorem placed_of_OpenRowsAndSumsShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 14) (by decide)
theorem placed_of_OpenRowsAndSumsShim2 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsShim2.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 15) (by decide)
theorem placed_of_OpenSlotWeights : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenSlotWeights.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 16) (by decide)
theorem placed_of_OpenStepSumsClosure0 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 17) (by decide)
theorem placed_of_OpenStepSumsClosure02 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure02.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 18) (by decide)
theorem placed_of_OpenStepSumsClosure03 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure03.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 19) (by decide)
theorem placed_of_OpenStepSumsClosure04 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 20) (by decide)
theorem placed_of_OpenStepSumsShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 21) (by decide)
theorem placed_of_OpenStepSumsShim2 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsShim2.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 22) (by decide)
theorem placed_of_OpenStepSumsShim3 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsShim3.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 23) (by decide)
theorem placed_of_OpenStepSumsShim4 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenStepSumsShim4.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 24) (by decide)
theorem placed_of_OpeningIntoPcsClaims : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpeningIntoPcsClaims.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 25) (by decide)
theorem placed_of_PolyEvalNew : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.PolyEvalNew.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 26) (by decide)
theorem placed_of_ProtocolClaimClaim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProtocolClaimClaim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 27) (by decide)
theorem placed_of_ProtocolMuAt : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProtocolMuAt.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 28) (by decide)
theorem placed_of_ProverBind : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverBind.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 29) (by decide)
theorem placed_of_ProverPartClosure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverPartClosure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 30) (by decide)
theorem placed_of_ProverPartMap : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverPartMap.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 31) (by decide)
theorem placed_of_ProverPartShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverPartShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 32) (by decide)
theorem placed_of_ProverPartVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverPartVec.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 33) (by decide)
theorem placed_of_ProverProveLayer : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 34) (by decide)
theorem placed_of_ProverScratchScratch : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverScratchScratch.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 35) (by decide)
theorem placed_of_ProverSumsClosure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 36) (by decide)
theorem placed_of_ProverSumsClosure12 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 37) (by decide)
theorem placed_of_ProverSumsShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 38) (by decide)
theorem placed_of_ProverSumsShim2 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsShim2.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 39) (by decide)
theorem placed_of_ProverSumsVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsVec.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 40) (by decide)
theorem placed_of_ProverSumsVec2 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsVec2.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 41) (by decide)
theorem placed_of_RoundAdd : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 42) (by decide)
theorem placed_of_RunClosure1Closure0 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 43) (by decide)
theorem placed_of_RunClosure1Shim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Shim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 44) (by decide)
theorem placed_of_SkipClmulSkipBlockBox : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockBox.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 45) (by decide)
theorem placed_of_SkipClmulSkipBlockClosure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 46) (by decide)
theorem placed_of_SkipClmulSkipBlockMap : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockMap.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 47) (by decide)
theorem placed_of_SkipClmulSkipBlockShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 48) (by decide)
theorem placed_of_SkipClmulSkipBlockSkipBlock : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockSkipBlock.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 49) (by decide)
theorem placed_of_SkipClmulSkipBlockVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockVec.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 50) (by decide)
theorem placed_of_SlotSlicesClosure0Closure1 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 51) (by decide)
theorem placed_of_SlotSlicesClosure0Shim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Shim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 52) (by decide)
theorem placed_of_SlotSumcheckClosure0 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SlotSumcheckClosure0.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 53) (by decide)
theorem placed_of_WitnessBlockLanesInto : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 54) (by decide)
theorem placed_of_WitnessExtentVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessExtentVec.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 55) (by decide)
theorem placed_of_WitnessFromCommitted : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 56) (by decide)
theorem placed_of_WitnessLayer : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessLayer.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 57) (by decide)
theorem placed_of_WitnessProve : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 58) (by decide)
theorem placed_of_WitnessWitnessClosure0 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 59) (by decide)
theorem placed_of_WitnessWitnessShim : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessShim.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 60) (by decide)
theorem placed_of_WitnessWitnessWitness : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessWitness.code k :=
  placed_of_mem hP (d := keccakGkrFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (i := 61) (by decide)

end KeccakGkr

namespace Ntt

theorem placed_of_AdditiveNttF64Rows : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 0) (by decide)
theorem placed_of_AdditiveNttF64RunLayers : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 1) (by decide)
theorem placed_of_AdditiveNttF64Standard : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 2) (by decide)
theorem placed_of_AdditiveNttF64Transform : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 3) (by decide)
theorem placed_of_AdditiveNttF64Twiddle : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 4) (by decide)
theorem placed_of_CallOnceShim : ∃ k, Placed ProverX64V3Clmul.Ntt.CallOnceShim.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 5) (by decide)
theorem placed_of_CallOnceShim2 : ∃ k, Placed ProverX64V3Clmul.Ntt.CallOnceShim2.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 6) (by decide)
theorem placed_of_CallOnceShim3 : ∃ k, Placed ProverX64V3Clmul.Ntt.CallOnceShim3.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 7) (by decide)
theorem placed_of_DeepDeepPassClosure0 : ∃ k, Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 8) (by decide)
theorem placed_of_DeepDeepPassShim : ∃ k, Placed ProverX64V3Clmul.Ntt.DeepDeepPassShim.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 9) (by decide)
theorem placed_of_DeepPassWithMessage : ∃ k, Placed ProverX64V3Clmul.Ntt.DeepPassWithMessage.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 10) (by decide)
theorem placed_of_EncodeCodewordCodeword : ∃ k, Placed ProverX64V3Clmul.Ntt.EncodeCodewordCodeword.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 11) (by decide)
theorem placed_of_OpeningsBuiltRowsClosure0 : ∃ k, Placed ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 12) (by decide)
theorem placed_of_OpeningsBuiltRowsClosure02 : ∃ k, Placed ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 13) (by decide)
theorem placed_of_OpeningsBuiltRowsShim : ∃ k, Placed ProverX64V3Clmul.Ntt.OpeningsBuiltRowsShim.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 14) (by decide)
theorem placed_of_OpeningsBuiltRowsShim2 : ∃ k, Placed ProverX64V3Clmul.Ntt.OpeningsBuiltRowsShim2.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 15) (by decide)
theorem placed_of_OpeningsRebuildNext : ∃ k, Placed ProverX64V3Clmul.Ntt.OpeningsRebuildNext.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 16) (by decide)
theorem placed_of_ReplicateClosure1Closure0 : ∃ k, Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 17) (by decide)
theorem placed_of_ReplicateClosure1Shim : ∃ k, Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Shim.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 18) (by decide)
theorem placed_of_RunClosure0 : ∃ k, Placed ProverX64V3Clmul.Ntt.RunClosure0.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 19) (by decide)
theorem placed_of_RunClosure02 : ∃ k, Placed ProverX64V3Clmul.Ntt.RunClosure02.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 20) (by decide)
theorem placed_of_RunLayersClosure2 : ∃ k, Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 21) (by decide)
theorem placed_of_RunLayersClosure3 : ∃ k, Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 22) (by decide)
theorem placed_of_RunLayersClosure4 : ∃ k, Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 23) (by decide)
theorem placed_of_ScratchLineRefCell : ∃ k, Placed ProverX64V3Clmul.Ntt.ScratchLineRefCell.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 24) (by decide)
theorem placed_of_SourceReplicate : ∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 25) (by decide)
theorem placed_of_StageFill : ∃ k, Placed ProverX64V3Clmul.Ntt.StageFill.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 26) (by decide)
theorem placed_of_TransposeLaneMajorClosure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 27) (by decide)
theorem placed_of_TransposeLaneMajorClosure0Shim : ∃ k, Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Shim.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 28) (by decide)
theorem placed_of_TwiddlesAdditiveNttF64Closure0 : ∃ k, Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 29) (by decide)
theorem placed_of_TwiddlesAdditiveNttF64Shim : ∃ k, Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Shim.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 30) (by decide)
theorem placed_of_WithMessageClosure1 : ∃ k, Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code k :=
  placed_of_mem hP (d := nttFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (i := 31) (by decide)

end Ntt

namespace Pool

theorem placed_of_CallOnceShim : ∃ k, Placed ProverX64V3Clmul.Pool.CallOnceShim.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 0) (by decide)
theorem placed_of_CallOnceShim2 : ∃ k, Placed ProverX64V3Clmul.Pool.CallOnceShim2.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 1) (by decide)
theorem placed_of_CallOnceShim3 : ∃ k, Placed ProverX64V3Clmul.Pool.CallOnceShim3.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 2) (by decide)
theorem placed_of_Closure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure0.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 3) (by decide)
theorem placed_of_Closure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure02.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 4) (by decide)
theorem placed_of_Closure0Closure1 : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure1.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 5) (by decide)
theorem placed_of_Closure0Closure1Closure0 : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 6) (by decide)
theorem placed_of_Closure0Closure1Closure1 : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure1.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 7) (by decide)
theorem placed_of_Closure0Closure1Closure12 : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 8) (by decide)
theorem placed_of_Closure0Closure1Shim : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 9) (by decide)
theorem placed_of_ParallelDrain : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelDrain.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 10) (by decide)
theorem placed_of_ParallelPoolClosure0 : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 11) (by decide)
theorem placed_of_ParallelPoolClosure02 : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 12) (by decide)
theorem placed_of_ParallelPoolShim : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelPoolShim.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 13) (by decide)
theorem placed_of_ParallelSlotVec : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelSlotVec.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 14) (by decide)
theorem placed_of_ParallelSlotVec2 : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelSlotVec2.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 15) (by decide)
theorem placed_of_TopologyPerfCores : ∃ k, Placed ProverX64V3Clmul.Pool.TopologyPerfCores.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 16) (by decide)
theorem placed_of_TopologyTopologyClosure0 : ∃ k, Placed ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 17) (by decide)
theorem placed_of_TopologyTopologyClosure02 : ∃ k, Placed ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 18) (by decide)
theorem placed_of_TopologyTopologyShim : ∃ k, Placed ProverX64V3Clmul.Pool.TopologyTopologyShim.code k :=
  placed_of_mem hP (d := poolFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (i := 19) (by decide)

end Pool

namespace Prove

theorem placed_of_CpuProve : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProve.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 0) (by decide)
theorem placed_of_CpuProveExecution : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 1) (by decide)
theorem placed_of_DecodeClosure7Map : ∃ k, Placed ProverX64V3Clmul.Prove.DecodeClosure7Map.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 2) (by decide)
theorem placed_of_IsaOp : ∃ k, Placed ProverX64V3Clmul.Prove.IsaOp.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 3) (by decide)
theorem placed_of_IsaRHint : ∃ k, Placed ProverX64V3Clmul.Prove.IsaRHint.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 4) (by decide)
theorem placed_of_LeanvmProverExecute : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverExecute.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 5) (by decide)
theorem placed_of_LeanvmProverPinDecodeHint : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 6) (by decide)
theorem placed_of_LeanvmProverPinDecodeOp : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 7) (by decide)
theorem placed_of_LeanvmProverPinStart : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 8) (by decide)
theorem placed_of_LeanvmProverPinStringOf : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 9) (by decide)
theorem placed_of_LeanvmProverProve : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 10) (by decide)
theorem placed_of_VecVec : ∃ k, Placed ProverX64V3Clmul.Prove.VecVec.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 11) (by decide)
theorem placed_of_VecWithU32 : ∃ k, Placed ProverX64V3Clmul.Prove.VecWithU32.code k :=
  placed_of_mem hP (d := proveFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (i := 12) (by decide)

end Prove

namespace Runtime

theorem placed_of_BufferCapacity : ∃ k, Placed ProverX64V3Clmul.Runtime.BufferCapacity.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 0) (by decide)
theorem placed_of_CStrOpen : ∃ k, Placed ProverX64V3Clmul.Runtime.CStrOpen.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 1) (by decide)
theorem placed_of_CStrStat : ∃ k, Placed ProverX64V3Clmul.Runtime.CStrStat.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 2) (by decide)
theorem placed_of_CStringFromVec : ∃ k, Placed ProverX64V3Clmul.Runtime.CStringFromVec.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 3) (by decide)
theorem placed_of_CStringNew : ∃ k, Placed ProverX64V3Clmul.Runtime.CStringNew.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 4) (by decide)
theorem placed_of_CgroupMount0 : ∃ k, Placed ProverX64V3Clmul.Runtime.CgroupMount0.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 5) (by decide)
theorem placed_of_CgroupMount1 : ∃ k, Placed ProverX64V3Clmul.Runtime.CgroupMount1.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 6) (by decide)
theorem placed_of_CgroupQuotaV1 : ∃ k, Placed ProverX64V3Clmul.Runtime.CgroupQuotaV1.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 7) (by decide)
theorem placed_of_DecodeErrorKind : ∃ k, Placed ProverX64V3Clmul.Runtime.DecodeErrorKind.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 8) (by decide)
theorem placed_of_DeviceInit : ∃ k, Placed ProverX64V3Clmul.Runtime.DeviceInit.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 9) (by decide)
theorem placed_of_FileOpenC : ∃ k, Placed ProverX64V3Clmul.Runtime.FileOpenC.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 10) (by decide)
theorem placed_of_FileReadToString : ∃ k, Placed ProverX64V3Clmul.Runtime.FileReadToString.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 11) (by decide)
theorem placed_of_FindMountpoint : ∃ k, Placed ProverX64V3Clmul.Runtime.FindMountpoint.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 12) (by decide)
theorem placed_of_FinishGrowCore : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 13) (by decide)
theorem placed_of_FinishGrowFiatShamir : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 14) (by decide)
theorem placed_of_FinishGrowIsa : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 15) (by decide)
theorem placed_of_FinishGrowStd : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowStd.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 16) (by decide)
theorem placed_of_FmtPad : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtPad.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 17) (by decide)
theorem placed_of_FmtPadIntegral : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtPadIntegral.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 18) (by decide)
theorem placed_of_FmtStrCore : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtStrCore.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 19) (by decide)
theorem placed_of_FmtStrVerifier : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtStrVerifier.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 20) (by decide)
theorem placed_of_FmtString : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtString.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 21) (by decide)
theorem placed_of_FmtU32 : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtU32.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 22) (by decide)
theorem placed_of_FmtUsize : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtUsize.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 23) (by decide)
theorem placed_of_FmtWrite : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtWrite.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 24) (by decide)
theorem placed_of_FmtWritePrefix : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 25) (by decide)
theorem placed_of_FormatInner : ∃ k, Placed ProverX64V3Clmul.Runtime.FormatInner.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 26) (by decide)
theorem placed_of_FsExists : ∃ k, Placed ProverX64V3Clmul.Runtime.FsExists.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 27) (by decide)
theorem placed_of_FsMetadata : ∃ k, Placed ProverX64V3Clmul.Runtime.FsMetadata.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 28) (by decide)
theorem placed_of_Getenv0 : ∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 29) (by decide)
theorem placed_of_GrowOneVerifier : ∃ k, Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 30) (by decide)
theorem placed_of_IoErrorNew : ∃ k, Placed ProverX64V3Clmul.Runtime.IoErrorNew.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 31) (by decide)
theorem placed_of_IsInterrupted : ∃ k, Placed ProverX64V3Clmul.Runtime.IsInterrupted.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 32) (by decide)
theorem placed_of_MemchrAligned : ∃ k, Placed ProverX64V3Clmul.Runtime.MemchrAligned.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 33) (by decide)
theorem placed_of_OsStrBoundary : ∃ k, Placed ProverX64V3Clmul.Runtime.OsStrBoundary.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 34) (by decide)
theorem placed_of_PathAsPath : ∃ k, Placed ProverX64V3Clmul.Runtime.PathAsPath.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 35) (by decide)
theorem placed_of_PathBufPop : ∃ k, Placed ProverX64V3Clmul.Runtime.PathBufPop.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 36) (by decide)
theorem placed_of_PathComponentEq : ∃ k, Placed ProverX64V3Clmul.Runtime.PathComponentEq.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 37) (by decide)
theorem placed_of_PathNext : ∃ k, Placed ProverX64V3Clmul.Runtime.PathNext.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 38) (by decide)
theorem placed_of_PathNextBack : ∃ k, Placed ProverX64V3Clmul.Runtime.PathNextBack.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 39) (by decide)
theorem placed_of_PathParseBack : ∃ k, Placed ProverX64V3Clmul.Runtime.PathParseBack.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 40) (by decide)
theorem placed_of_PathStartsWith : ∃ k, Placed ProverX64V3Clmul.Runtime.PathStartsWith.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 41) (by decide)
theorem placed_of_PathStripPrefix : ∃ k, Placed ProverX64V3Clmul.Runtime.PathStripPrefix.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 42) (by decide)
theorem placed_of_ReadToEnd : ∃ k, Placed ProverX64V3Clmul.Runtime.ReadToEnd.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 43) (by decide)
theorem placed_of_ReadToStringInner : ∃ k, Placed ProverX64V3Clmul.Runtime.ReadToStringInner.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 44) (by decide)
theorem placed_of_Register : ∃ k, Placed ProverX64V3Clmul.Runtime.Register.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 45) (by decide)
theorem placed_of_ReserveAlloc : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveAlloc.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 46) (by decide)
theorem placed_of_ReserveCore : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 47) (by decide)
theorem placed_of_ReserveFiatShamir : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 48) (by decide)
theorem placed_of_ReserveIsa : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 49) (by decide)
theorem placed_of_ReserveStd : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveStd.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 50) (by decide)
theorem placed_of_ReserveVerifier : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 51) (by decide)
theorem placed_of_SmallProbeFile : ∃ k, Placed ProverX64V3Clmul.Runtime.SmallProbeFile.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 52) (by decide)
theorem placed_of_SmallProbeRef : ∃ k, Placed ProverX64V3Clmul.Runtime.SmallProbeRef.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 53) (by decide)
theorem placed_of_SpawnHooksDrop : ∃ k, Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 54) (by decide)
theorem placed_of_SplitNextBack : ∃ k, Placed ProverX64V3Clmul.Runtime.SplitNextBack.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 55) (by decide)
theorem placed_of_StdioEprint : ∃ k, Placed ProverX64V3Clmul.Runtime.StdioEprint.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 56) (by decide)
theorem placed_of_StringWriteStr : ∃ k, Placed ProverX64V3Clmul.Runtime.StringWriteStr.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 57) (by decide)
theorem placed_of_ThreadNew : ∃ k, Placed ProverX64V3Clmul.Runtime.ThreadNew.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 58) (by decide)
theorem placed_of_ToVecU8 : ∃ k, Placed ProverX64V3Clmul.Runtime.ToVecU8.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 59) (by decide)
theorem placed_of_TrimStd : ∃ k, Placed ProverX64V3Clmul.Runtime.TrimStd.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 60) (by decide)
theorem placed_of_TryStatx : ∃ k, Placed ProverX64V3Clmul.Runtime.TryStatx.code k :=
  placed_of_mem hP (d := runtimeFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (i := 61) (by decide)

end Runtime

namespace Std

theorem placed_of_AllocGlobal : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 0) (by decide)
theorem placed_of_AllocGlobal2 : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 1) (by decide)
theorem placed_of_AllocGlobal3 : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 2) (by decide)
theorem placed_of_AllocGlobal4 : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal4.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 3) (by decide)
theorem placed_of_ArcDropSlow : ∃ k, Placed ProverX64V3Clmul.Std.ArcDropSlow.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 4) (by decide)
theorem placed_of_ArcDropSlow2 : ∃ k, Placed ProverX64V3Clmul.Std.ArcDropSlow2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 5) (by decide)
theorem placed_of_ArrayGuard : ∃ k, Placed ProverX64V3Clmul.Std.ArrayGuard.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 6) (by decide)
theorem placed_of_ArrayGuard2 : ∃ k, Placed ProverX64V3Clmul.Std.ArrayGuard2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 7) (by decide)
theorem placed_of_BoxedBox : ∃ k, Placed ProverX64V3Clmul.Std.BoxedBox.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 8) (by decide)
theorem placed_of_BoxedBox2 : ∃ k, Placed ProverX64V3Clmul.Std.BoxedBox2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 9) (by decide)
theorem placed_of_CellUnsafeCell : ∃ k, Placed ProverX64V3Clmul.Std.CellUnsafeCell.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 10) (by decide)
theorem placed_of_DrainDrain : ∃ k, Placed ProverX64V3Clmul.Std.DrainDrain.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 11) (by decide)
theorem placed_of_FlattenFlatten : ∃ k, Placed ProverX64V3Clmul.Std.FlattenFlatten.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 12) (by decide)
theorem placed_of_GetOrInitClosure0 : ∃ k, Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 13) (by decide)
theorem placed_of_HasherWrite : ∃ k, Placed ProverX64V3Clmul.Std.HasherWrite.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 14) (by decide)
theorem placed_of_IntoIterIntoIter : ∃ k, Placed ProverX64V3Clmul.Std.IntoIterIntoIter.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 15) (by decide)
theorem placed_of_LifecyclePacket : ∃ k, Placed ProverX64V3Clmul.Std.LifecyclePacket.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 16) (by decide)
theorem placed_of_MakeHasherClosure0 : ∃ k, Placed ProverX64V3Clmul.Std.MakeHasherClosure0.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 17) (by decide)
theorem placed_of_MapIntoIter : ∃ k, Placed ProverX64V3Clmul.Std.MapIntoIter.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 18) (by decide)
theorem placed_of_MutexMutexGuard : ∃ k, Placed ProverX64V3Clmul.Std.MutexMutexGuard.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 19) (by decide)
theorem placed_of_OnceLockOnceLock : ∃ k, Placed ProverX64V3Clmul.Std.OnceLockOnceLock.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 20) (by decide)
theorem placed_of_PoisonPoisonError : ∃ k, Placed ProverX64V3Clmul.Std.PoisonPoisonError.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 21) (by decide)
theorem placed_of_PoisonPoisonError2 : ∃ k, Placed ProverX64V3Clmul.Std.PoisonPoisonError2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 22) (by decide)
theorem placed_of_PoisonPoisonError3 : ∃ k, Placed ProverX64V3Clmul.Std.PoisonPoisonError3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 23) (by decide)
theorem placed_of_RawVecGrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 24) (by decide)
theorem placed_of_RawVecGrowOne2 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 25) (by decide)
theorem placed_of_RawVecGrowOne3 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 26) (by decide)
theorem placed_of_RawVecGrowOne4 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 27) (by decide)
theorem placed_of_RawVecGrowOne5 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne5.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 28) (by decide)
theorem placed_of_RawVecGrowOne6 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne6.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 29) (by decide)
theorem placed_of_RawVecGrowOne7 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 30) (by decide)
theorem placed_of_RawVecInnerFinishGrow : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 31) (by decide)
theorem placed_of_RawVecInnerFinishGrow2 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 32) (by decide)
theorem placed_of_RawVecInnerFinishGrow3 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 33) (by decide)
theorem placed_of_RawVecInnerFinishGrow4 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 34) (by decide)
theorem placed_of_ResultExpect : ∃ k, Placed ProverX64V3Clmul.Std.ResultExpect.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 35) (by decide)
theorem placed_of_ResultResult : ∃ k, Placed ProverX64V3Clmul.Std.ResultResult.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 36) (by decide)
theorem placed_of_ResultResult2 : ∃ k, Placed ProverX64V3Clmul.Std.ResultResult2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 37) (by decide)
theorem placed_of_SetHashSet : ∃ k, Placed ProverX64V3Clmul.Std.SetHashSet.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 38) (by decide)
theorem placed_of_SpawnhookChildSpawnHooks : ∃ k, Placed ProverX64V3Clmul.Std.SpawnhookChildSpawnHooks.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 39) (by decide)
theorem placed_of_SpecFromIterNestedFromIter : ∃ k, Placed ProverX64V3Clmul.Std.SpecFromIterNestedFromIter.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 40) (by decide)
theorem placed_of_StringString : ∃ k, Placed ProverX64V3Clmul.Std.StringString.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 41) (by decide)
theorem placed_of_StringString2 : ∃ k, Placed ProverX64V3Clmul.Std.StringString2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 42) (by decide)
theorem placed_of_TrimMatchesIsWhitespace : ∃ k, Placed ProverX64V3Clmul.Std.TrimMatchesIsWhitespace.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 43) (by decide)
theorem placed_of_UsizeLt : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 44) (by decide)
theorem placed_of_UsizeLt2 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 45) (by decide)
theorem placed_of_UsizeLt3 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 46) (by decide)
theorem placed_of_UsizeLt4 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt4.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 47) (by decide)
theorem placed_of_UsizeUsizeLt : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 48) (by decide)
theorem placed_of_UsizeUsizeLt2 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 49) (by decide)
theorem placed_of_UsizeUsizeLt3 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 50) (by decide)
theorem placed_of_UsizeUsizeLt4 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt4.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 51) (by decide)
theorem placed_of_UsizeUsizeLt5 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt5.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 52) (by decide)
theorem placed_of_UsizeUsizeLt6 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt6.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 53) (by decide)
theorem placed_of_VecVec : ∃ k, Placed ProverX64V3Clmul.Std.VecVec.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 54) (by decide)
theorem placed_of_VecVec2 : ∃ k, Placed ProverX64V3Clmul.Std.VecVec2.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 55) (by decide)
theorem placed_of_VecVec3 : ∃ k, Placed ProverX64V3Clmul.Std.VecVec3.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 56) (by decide)
theorem placed_of_VecVec4 : ∃ k, Placed ProverX64V3Clmul.Std.VecVec4.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 57) (by decide)
theorem placed_of_VecVec5 : ∃ k, Placed ProverX64V3Clmul.Std.VecVec5.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 58) (by decide)
theorem placed_of_VecVec6 : ∃ k, Placed ProverX64V3Clmul.Std.VecVec6.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 59) (by decide)
theorem placed_of_WriteWriteAll : ∃ k, Placed ProverX64V3Clmul.Std.WriteWriteAll.code k :=
  placed_of_mem hP (d := stdFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (i := 60) (by decide)

end Std

namespace Transcript

theorem placed_of_FiatShamirProverFiatShamirStateClosure0 : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 0) (by decide)
theorem placed_of_FiatShamirProverFiatShamirStateShim : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateShim.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 1) (by decide)
theorem placed_of_FiatShamirStateDuplex : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 2) (by decide)
theorem placed_of_FiatShamirStateObserve : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 3) (by decide)
theorem placed_of_ProverStateAddMerkleOpening : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddMerkleOpening.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 4) (by decide)
theorem placed_of_ProverStateAddRoot : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 5) (by decide)
theorem placed_of_ProverStateAddScalar : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 6) (by decide)
theorem placed_of_ProverStateGrind : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 7) (by decide)
theorem placed_of_ProverStateIntoProof : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 8) (by decide)
theorem placed_of_ProverStateSampleVec : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 9) (by decide)
theorem placed_of_ProverStateSend : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateSend.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 10) (by decide)
theorem placed_of_TranscriptProverStateProverState : ∃ k, Placed ProverX64V3Clmul.Transcript.TranscriptProverStateProverState.code k :=
  placed_of_mem hP (d := transcriptFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (i := 11) (by decide)

end Transcript

namespace Verifier

theorem placed_of_AddAdd : ∃ k, Placed ProverX64V3Clmul.Verifier.AddAdd.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 0) (by decide)
theorem placed_of_CountedClosure0 : ∃ k, Placed ProverX64V3Clmul.Verifier.CountedClosure0.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 1) (by decide)
theorem placed_of_ESquare : ∃ k, Placed ProverX64V3Clmul.Verifier.ESquare.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 2) (by decide)
theorem placed_of_FieldClmul : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldClmul.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 3) (by decide)
theorem placed_of_FieldEBTreeMap : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldEBTreeMap.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 4) (by decide)
theorem placed_of_FieldEDyingNext : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 5) (by decide)
theorem placed_of_FieldEGlobal : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldEGlobal.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 6) (by decide)
theorem placed_of_FlushesBytecode : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesBytecode.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 7) (by decide)
theorem placed_of_FlushesKeccakClosure6 : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure6.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 8) (by decide)
theorem placed_of_FlushesKeccakClosure8 : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure8.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 9) (by decide)
theorem placed_of_FlushesMemory : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesMemory.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 10) (by decide)
theorem placed_of_FlushesMemoryCols : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesMemoryCols.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 11) (by decide)
theorem placed_of_FlushesMemoryIfAny : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesMemoryIfAny.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 12) (by decide)
theorem placed_of_FlushesPair : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesPair.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 13) (by decide)
theorem placed_of_FlushesStateDerived : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesStateDerived.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 14) (by decide)
theorem placed_of_FormAddScaled : ∃ k, Placed ProverX64V3Clmul.Verifier.FormAddScaled.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 15) (by decide)
theorem placed_of_HashKeccakF : ∃ k, Placed ProverX64V3Clmul.Verifier.HashKeccakF.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 16) (by decide)
theorem placed_of_KeccakColumnsClosure2Chain : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2Chain.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 17) (by decide)
theorem placed_of_KeccakColumnsClosure2SizeHint : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 18) (by decide)
theorem placed_of_KeccakColumnsClosure2SizeHint2 : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 19) (by decide)
theorem placed_of_KeccakWeightsOf : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakWeightsOf.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 20) (by decide)
theorem placed_of_LayoutCol : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutCol.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 21) (by decide)
theorem placed_of_LayoutColsClosure0 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure0.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 22) (by decide)
theorem placed_of_LayoutColsClosure02 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure02.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 23) (by decide)
theorem placed_of_LayoutColsClosure03 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure03.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 24) (by decide)
theorem placed_of_LayoutColsClosure04 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure04.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 25) (by decide)
theorem placed_of_LayoutFlushesArith : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFlushesArith.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 26) (by decide)
theorem placed_of_LayoutFlushesFlushes : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 27) (by decide)
theorem placed_of_LayoutFormConcat : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormConcat.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 28) (by decide)
theorem placed_of_LayoutFormFlatMap : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormFlatMap.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 29) (by decide)
theorem placed_of_LayoutFormForm : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormForm.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 30) (by decide)
theorem placed_of_LayoutFormForm2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 31) (by decide)
theorem placed_of_LayoutFormGrowOne : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 32) (by decide)
theorem placed_of_LayoutFormIntoIter : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormIntoIter.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 33) (by decide)
theorem placed_of_LayoutFormIntoIter2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 34) (by decide)
theorem placed_of_LayoutFormOnce : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormOnce.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 35) (by decide)
theorem placed_of_LayoutFormOption : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormOption.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 36) (by decide)
theorem placed_of_LayoutFormOption2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormOption2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 37) (by decide)
theorem placed_of_LayoutFormOption3 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormOption3.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 38) (by decide)
theorem placed_of_LayoutFormSpecExtend : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 39) (by decide)
theorem placed_of_LayoutFormVec : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormVec.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 40) (by decide)
theorem placed_of_LayoutFormVec2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormVec2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 41) (by decide)
theorem placed_of_LayoutFormVec3 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormVec3.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 42) (by decide)
theorem placed_of_LayoutFormVec4 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormVec4.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 43) (by decide)
theorem placed_of_LayoutFormVec5 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormVec5.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 44) (by decide)
theorem placed_of_LayoutLayoutLimb : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 45) (by decide)
theorem placed_of_LayoutProd : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutProd.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 46) (by decide)
theorem placed_of_LayoutTableTable : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableTable.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 47) (by decide)
theorem placed_of_LayoutTableTable2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableTable2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 48) (by decide)
theorem placed_of_LayoutTableTable3 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableTable3.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 49) (by decide)
theorem placed_of_LayoutTableVec : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableVec.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 50) (by decide)
theorem placed_of_LayoutTableVec2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableVec2.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 51) (by decide)
theorem placed_of_LayoutTables : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTables.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 52) (by decide)
theorem placed_of_LayoutValueColumn : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutValueColumn.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 53) (by decide)
theorem placed_of_MulMul : ∃ k, Placed ProverX64V3Clmul.Verifier.MulMul.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 54) (by decide)
theorem placed_of_MultilinearStackOffsets : ∃ k, Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 55) (by decide)
theorem placed_of_StackOffsetsClosure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 56) (by decide)
theorem placed_of_StackOffsetsClosure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 57) (by decide)
theorem placed_of_StackOffsetsClosure0Closure03 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 58) (by decide)
theorem placed_of_StackOffsetsClosure0Closure04 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 59) (by decide)
theorem placed_of_StackOffsetsClosure0Closure05 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 60) (by decide)
theorem placed_of_StackOffsetsClosure0Closure06 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 61) (by decide)
theorem placed_of_StackOffsetsClosure0Vec : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 62) (by decide)
theorem placed_of_TablesClosure1 : ∃ k, Placed ProverX64V3Clmul.Verifier.TablesClosure1.code k :=
  placed_of_mem hP (d := verifierFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (i := 63) (by decide)

end Verifier

namespace Whir

theorem placed_of_BasisExtendTable : ∃ k, Placed ProverX64V3Clmul.Whir.BasisExtendTable.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 0) (by decide)
theorem placed_of_BasisFlush : ∃ k, Placed ProverX64V3Clmul.Whir.BasisFlush.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 1) (by decide)
theorem placed_of_BasisPatternPattern : ∃ k, Placed ProverX64V3Clmul.Whir.BasisPatternPattern.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 2) (by decide)
theorem placed_of_BasisPatternVec : ∃ k, Placed ProverX64V3Clmul.Whir.BasisPatternVec.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 3) (by decide)
theorem placed_of_BasisProjectionProjection : ∃ k, Placed ProverX64V3Clmul.Whir.BasisProjectionProjection.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 4) (by decide)
theorem placed_of_BasisRingGrowOne : ∃ k, Placed ProverX64V3Clmul.Whir.BasisRingGrowOne.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 5) (by decide)
theorem placed_of_BasisRingRing : ∃ k, Placed ProverX64V3Clmul.Whir.BasisRingRing.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 6) (by decide)
theorem placed_of_BasisRingVec : ∃ k, Placed ProverX64V3Clmul.Whir.BasisRingVec.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 7) (by decide)
theorem placed_of_BasisTermsClosure0 : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsClosure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 8) (by decide)
theorem placed_of_BasisTermsClosure02 : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsClosure02.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 9) (by decide)
theorem placed_of_BasisTermsClosure03 : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsClosure03.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 10) (by decide)
theorem placed_of_BasisTermsShim : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsShim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 11) (by decide)
theorem placed_of_BasisTermsShim2 : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsShim2.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 12) (by decide)
theorem placed_of_BasisTermsShim3 : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsShim3.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 13) (by decide)
theorem placed_of_BasisTermsTerms : ∃ k, Placed ProverX64V3Clmul.Whir.BasisTermsTerms.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 14) (by decide)
theorem placed_of_CallOnceShim : ∃ k, Placed ProverX64V3Clmul.Whir.CallOnceShim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 15) (by decide)
theorem placed_of_CallOnceShim2 : ∃ k, Placed ProverX64V3Clmul.Whir.CallOnceShim2.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 16) (by decide)
theorem placed_of_CallOnceShim3 : ∃ k, Placed ProverX64V3Clmul.Whir.CallOnceShim3.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 17) (by decide)
theorem placed_of_Closure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 18) (by decide)
theorem placed_of_Closure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure02.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 19) (by decide)
theorem placed_of_Closure0Closure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure0Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 20) (by decide)
theorem placed_of_Closure0Closure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure0Closure02.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 21) (by decide)
theorem placed_of_Closure0Closure0Shim : ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure0Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 22) (by decide)
theorem placed_of_Closure0Closure0Shim2 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure0Shim2.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 23) (by decide)
theorem placed_of_Closure1Closure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 24) (by decide)
theorem placed_of_Closure1Closure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure02.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 25) (by decide)
theorem placed_of_Closure1Closure0Shim : ∃ k, Placed ProverX64V3Clmul.Whir.Closure1Closure0Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 26) (by decide)
theorem placed_of_Closure1Closure0Shim2 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure1Closure0Shim2.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 27) (by decide)
theorem placed_of_Closure3Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.Closure3Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 28) (by decide)
theorem placed_of_EqualBlocksClosure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 29) (by decide)
theorem placed_of_EqualBlocksClosure0Shim : ∃ k, Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 30) (by decide)
theorem placed_of_Fold1bRowsClosure0Closure1 : ∃ k, Placed ProverX64V3Clmul.Whir.Fold1bRowsClosure0Closure1.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 31) (by decide)
theorem placed_of_Fold1bRowsClosure0Shim : ∃ k, Placed ProverX64V3Clmul.Whir.Fold1bRowsClosure0Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 32) (by decide)
theorem placed_of_FoldAndMsgLsbClosure0 : ∃ k, Placed ProverX64V3Clmul.Whir.FoldAndMsgLsbClosure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 33) (by decide)
theorem placed_of_LigeroWitnessOpen : ∃ k, Placed ProverX64V3Clmul.Whir.LigeroWitnessOpen.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 34) (by decide)
theorem placed_of_OpenClosure0 : ∃ k, Placed ProverX64V3Clmul.Whir.OpenClosure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 35) (by decide)
theorem placed_of_PcsCommittedCommitted : ∃ k, Placed ProverX64V3Clmul.Whir.PcsCommittedCommitted.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 36) (by decide)
theorem placed_of_PcsOpen : ∃ k, Placed ProverX64V3Clmul.Whir.PcsOpen.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 37) (by decide)
theorem placed_of_ProjectClosure0 : ∃ k, Placed ProverX64V3Clmul.Whir.ProjectClosure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 38) (by decide)
theorem placed_of_ProvePrepareClosure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.ProvePrepareClosure0Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 39) (by decide)
theorem placed_of_ProvePrepareClosure0Shim : ∃ k, Placed ProverX64V3Clmul.Whir.ProvePrepareClosure0Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 40) (by decide)
theorem placed_of_RecursiveProverWithPreparedBasisClosure2Closure1 : ∃ k, Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 41) (by decide)
theorem placed_of_RecursiveProverWithPreparedBasisClosure2Shim : ∃ k, Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 42) (by decide)
theorem placed_of_RingSwitchDeferredRingSwitchOutputInPlaceDstDataSrcBufDrop : ∃ k, Placed ProverX64V3Clmul.Whir.RingSwitchDeferredRingSwitchOutputInPlaceDstDataSrcBufDrop.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 43) (by decide)
theorem placed_of_RingSwitchDeferredRingSwitchOutputMap : ∃ k, Placed ProverX64V3Clmul.Whir.RingSwitchDeferredRingSwitchOutputMap.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 44) (by decide)
theorem placed_of_RingSwitchDeferredRingSwitchOutputVec : ∃ k, Placed ProverX64V3Clmul.Whir.RingSwitchDeferredRingSwitchOutputVec.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 45) (by decide)
theorem placed_of_RingSwitchRingFoldVec : ∃ k, Placed ProverX64V3Clmul.Whir.RingSwitchRingFoldVec.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 46) (by decide)
theorem placed_of_RingSwitchRingSwitchProveStateGrowOne : ∃ k, Placed ProverX64V3Clmul.Whir.RingSwitchRingSwitchProveStateGrowOne.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 47) (by decide)
theorem placed_of_RingSwitchRingSwitchProveStateVec : ∃ k, Placed ProverX64V3Clmul.Whir.RingSwitchRingSwitchProveStateVec.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 48) (by decide)
theorem placed_of_RoundMsgLsbClosure2Closure1 : ∃ k, Placed ProverX64V3Clmul.Whir.RoundMsgLsbClosure2Closure1.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 49) (by decide)
theorem placed_of_RoundMsgLsbClosure2Shim : ∃ k, Placed ProverX64V3Clmul.Whir.RoundMsgLsbClosure2Shim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 50) (by decide)
theorem placed_of_StackOpenOpenBatchMixedWhirStacked : ∃ k, Placed ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 51) (by decide)
theorem placed_of_StackOpenRingSwitchOpenRingSwitchOpen : ∃ k, Placed ProverX64V3Clmul.Whir.StackOpenRingSwitchOpenRingSwitchOpen.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 52) (by decide)
theorem placed_of_StackOpenStackClaimInPlaceDrop : ∃ k, Placed ProverX64V3Clmul.Whir.StackOpenStackClaimInPlaceDrop.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 53) (by decide)
theorem placed_of_StackOpenStackClaimVec : ∃ k, Placed ProverX64V3Clmul.Whir.StackOpenStackClaimVec.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 54) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure0Closure0 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 55) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure0Closure02 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure02.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 56) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure0Closure03 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 57) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure0Closure04 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure04.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 58) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure0Closure05 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 59) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure1 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure1.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 60) (by decide)
theorem placed_of_TransposeForwardNttSparseExtClosure3 : ∃ k, Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure3.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 61) (by decide)
theorem placed_of_WhirAccumulateMsgChunksClosure1 : ∃ k, Placed ProverX64V3Clmul.Whir.WhirAccumulateMsgChunksClosure1.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 62) (by decide)
theorem placed_of_WhirAccumulateMsgChunksShim : ∃ k, Placed ProverX64V3Clmul.Whir.WhirAccumulateMsgChunksShim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 63) (by decide)
theorem placed_of_WhirAdjacentDots : ∃ k, Placed ProverX64V3Clmul.Whir.WhirAdjacentDots.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 64) (by decide)
theorem placed_of_WhirFoldAndMsgLsb : ∃ k, Placed ProverX64V3Clmul.Whir.WhirFoldAndMsgLsb.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 65) (by decide)
theorem placed_of_WhirFoldLsb : ∃ k, Placed ProverX64V3Clmul.Whir.WhirFoldLsb.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 66) (by decide)
theorem placed_of_WhirGlueClosure0 : ∃ k, Placed ProverX64V3Clmul.Whir.WhirGlueClosure0.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 67) (by decide)
theorem placed_of_WhirGlueShim : ∃ k, Placed ProverX64V3Clmul.Whir.WhirGlueShim.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 68) (by decide)
theorem placed_of_WhirInduceEvalSkAtVks : ∃ k, Placed ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 69) (by decide)
theorem placed_of_WhirLanesDot : ∃ k, Placed ProverX64V3Clmul.Whir.WhirLanesDot.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 70) (by decide)
theorem placed_of_WhirLanesFoldRows : ∃ k, Placed ProverX64V3Clmul.Whir.WhirLanesFoldRows.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 71) (by decide)
theorem placed_of_WhirLigeroWitnessLigeroWitness : ∃ k, Placed ProverX64V3Clmul.Whir.WhirLigeroWitnessLigeroWitness.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 72) (by decide)
theorem placed_of_WhirProverDataProverData : ∃ k, Placed ProverX64V3Clmul.Whir.WhirProverDataProverData.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 73) (by decide)
theorem placed_of_WhirRecursiveProverWithPreparedBasis : ∃ k, Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 74) (by decide)
theorem placed_of_WhirRoundMsgLsb : ∃ k, Placed ProverX64V3Clmul.Whir.WhirRoundMsgLsb.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 75) (by decide)
theorem placed_of_WhirSampleQueriesOrdered : ∃ k, Placed ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered.code k :=
  placed_of_mem hP (d := whirFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (i := 76) (by decide)

end Whir

namespace Witness

theorem placed_of_CallOnceShim : ∃ k, Placed ProverX64V3Clmul.Witness.CallOnceShim.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 0) (by decide)
theorem placed_of_CallOnceShim2 : ∃ k, Placed ProverX64V3Clmul.Witness.CallOnceShim2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 1) (by decide)
theorem placed_of_CallOnceShim3 : ∃ k, Placed ProverX64V3Clmul.Witness.CallOnceShim3.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 2) (by decide)
theorem placed_of_CallOnceShim4 : ∃ k, Placed ProverX64V3Clmul.Witness.CallOnceShim4.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 3) (by decide)
theorem placed_of_CallOnceShim5 : ∃ k, Placed ProverX64V3Clmul.Witness.CallOnceShim5.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 4) (by decide)
theorem placed_of_CallOnceShim6 : ∃ k, Placed ProverX64V3Clmul.Witness.CallOnceShim6.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 5) (by decide)
theorem placed_of_Closure0Closure2 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 6) (by decide)
theorem placed_of_Closure0Closure22 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure22.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 7) (by decide)
theorem placed_of_Closure0Closure23 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure23.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 8) (by decide)
theorem placed_of_Closure0Closure24 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure24.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 9) (by decide)
theorem placed_of_Closure2Closure2 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure2Closure2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 10) (by decide)
theorem placed_of_Closure5Closure2 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure5Closure2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 11) (by decide)
theorem placed_of_Closure5Closure3Closure0 : ∃ k, Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 12) (by decide)
theorem placed_of_Closure5Closure3Shim : ∃ k, Placed ProverX64V3Clmul.Witness.Closure5Closure3Shim.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 13) (by decide)
theorem placed_of_LayoutLayoutLayout : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutLayout.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 14) (by decide)
theorem placed_of_LayoutLayoutOf : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 15) (by decide)
theorem placed_of_LayoutOfClosure2 : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutOfClosure2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 16) (by decide)
theorem placed_of_LayoutOffsetCoords : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutOffsetCoords.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 17) (by decide)
theorem placed_of_SplitStackClosure1Closure0 : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 18) (by decide)
theorem placed_of_SplitStackClosure1Closure02 : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure02.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 19) (by decide)
theorem placed_of_SplitStackClosure1Closure03 : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure03.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 20) (by decide)
theorem placed_of_SplitStackClosure1Closure04 : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure04.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 21) (by decide)
theorem placed_of_SplitStackClosure1Closure05 : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 22) (by decide)
theorem placed_of_SplitStackClosure3Closure0 : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 23) (by decide)
theorem placed_of_SplitStackClosure3Shim : ∃ k, Placed ProverX64V3Clmul.Witness.SplitStackClosure3Shim.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 24) (by decide)
theorem placed_of_TableCountColumns : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 25) (by decide)
theorem placed_of_TableCountColumns2 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 26) (by decide)
theorem placed_of_TableCountColumns3 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns3.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 27) (by decide)
theorem placed_of_TableCountColumns4 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns4.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 28) (by decide)
theorem placed_of_TableCountColumns5 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns5.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 29) (by decide)
theorem placed_of_TableFill : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 30) (by decide)
theorem placed_of_TableFill2 : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 31) (by decide)
theorem placed_of_TableFill3 : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill3.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 32) (by decide)
theorem placed_of_TableFill4 : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill4.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 33) (by decide)
theorem placed_of_TableFill5 : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill5.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 34) (by decide)
theorem placed_of_TableNCommittedColumns : ∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 35) (by decide)
theorem placed_of_TableNCommittedColumns2 : ∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 36) (by decide)
theorem placed_of_TableNCommittedColumns3 : ∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns3.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 37) (by decide)
theorem placed_of_TableNCommittedColumns4 : ∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns4.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 38) (by decide)
theorem placed_of_TableNCommittedColumns5 : ∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns5.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 39) (by decide)
theorem placed_of_TablePadding : ∃ k, Placed ProverX64V3Clmul.Witness.TablePadding.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 40) (by decide)
theorem placed_of_TablePadding2 : ∃ k, Placed ProverX64V3Clmul.Witness.TablePadding2.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 41) (by decide)
theorem placed_of_TablePadding3 : ∃ k, Placed ProverX64V3Clmul.Witness.TablePadding3.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 42) (by decide)
theorem placed_of_TablePadding4 : ∃ k, Placed ProverX64V3Clmul.Witness.TablePadding4.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 43) (by decide)
theorem placed_of_TablePadding5 : ∃ k, Placed ProverX64V3Clmul.Witness.TablePadding5.code k :=
  placed_of_mem hP (d := witnessFns) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (i := 44) (by decide)

end Witness

end

end ProverAsm.Placement
