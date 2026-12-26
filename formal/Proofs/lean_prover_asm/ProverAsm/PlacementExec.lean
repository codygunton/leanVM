module

public import ProverAsm.PlacementFmt
public import ProverX64V3Clmul.Execute.ExecOnce.CodePlaced
import ProverAsm.Heavy

/-!
# The code of `execute_once`'s inner calls is placed

`hintsPlaced_of_allPlaced`, `walkMemPlaced_of_allPlaced` and `execOncePlaced_of_allPlaced`: the placements that
the executor's compositions take, from the image's placement `AllPlaced`. `isa::keccak::place_value` is ingested, but
`proverFunctions` does not list it, so its placement is the hypothesis `hPV`; producer:
PLACE6b (QsMain), which adds it to the list.
-/

namespace ProverAsm.Placement

open NativeRustcX64 ProverAsm.Statement.X64
open ProverX64V3Clmul.Hints (HintsPlaced)
open ProverX64V3Clmul.Execute.WalkMem (WalkMemPlaced)
open ProverX64V3Clmul.Execute.ExecOnce (ExecOncePlaced)

public section

variable [Host] (hP : AllPlaced)
include hP

/-- **The g-power table's functions are placed**, from the image's placement. -/
theorem hintsPlaced_of_allPlaced : HintsPlaced where
  insert := Execute.placed_of_IndexInsert hP
  indexNew := Execute.placed_of_IndexNew hP
  gpowNew := Execute.placed_of_GPowNew hP
  extend := Execute.placed_of_GPowExtend hP
  find := Execute.placed_of_GPowFind hP
  logMiss := Execute.placed_of_GPowLogMiss hP
  dlog := Execute.placed_of_HintsBoundedDlog hP
  tableInit := Execute.placed_of_HintsGPowClosure0 hP
  tableClosure := Execute.placed_of_HintsGPowClosure02 hP
  inv := Field.placed_of_F64Inv hP
  frobenius := Field.placed_of_Gf264Frobenius hP
  growOne := Field.placed_of_Gf264F64GrowOne hP
  finishGrow := Std.placed_of_RawVecInnerFinishGrow hP

/-- **`walk::<Mem>` and its callees are placed**, from the image's placement. -/
theorem walkMemPlaced_of_allPlaced (hPV : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) :
    WalkMemPlaced where
  walk := Execute.placed_of_ExecuteMem hP
  hints := hintsPlaced_of_allPlaced hP
  fmt := fmtPlaced_of_allPlaced hP
  errNew := Execute.placed_of_ExecErrorNew hP
  heapBase := Execute.placed_of_ExecuteMem2 hP
  memGrow := Execute.placed_of_MemGrow hP
  memLink := Execute.placed_of_MemLink hP
  conflict := Execute.placed_of_MemConflict hP
  spread := Execute.placed_of_MemSpread hP
  keccakFault := Execute.placed_of_MemClosure20 hP
  shuntNext := Execute.placed_of_ExecuteWalkNext hP
  placeValue := hPV
  pop := Execute.placed_of_StreamPop hP
  rowSetDrop := Execute.placed_of_TraceRowSetRowSet hP
  cellGrowOne := Execute.placed_of_ExecuteCellGrowOne hP
  drowVecGrowOne := Execute.placed_of_TraceDrowGrowOne hP
  lanesGrowOne := Std.placed_of_RawVecGrowOne2 hP
  u32GrowOne := Std.placed_of_RawVecGrowOne7 hP
  u32Reserve := Runtime.placed_of_ReserveCore hP
  finishGrow := Runtime.placed_of_FinishGrowCore hP

/-- **`execute_once`'s inner calls are placed**, from the image's placement. -/
theorem execOncePlaced_of_allPlaced (hPV : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) :
    ExecOncePlaced where
  walkMem := walkMemPlaced_of_allPlaced hP hPV
  segRun := Execute.placed_of_SegmentsRun hP
  outVecDrop := Execute.placed_of_ExecuteRunVec2 hP
  segmentDrop := Execute.placed_of_SegmentsSegmentSegment hP
  own := Execute.placed_of_PredictionOwn hP
  rustAlloc := Isa.placed_of_RustcRustAlloc hP

end

#guard_axioms execOncePlaced_of_allPlaced

end ProverAsm.Placement
