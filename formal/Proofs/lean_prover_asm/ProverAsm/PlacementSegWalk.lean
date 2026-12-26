module

public import ProverAsm.PlacementExec
public import ProverX64V3Clmul.Execute.SegWalk.Placed
import ProverAsm.Heavy

/-!
# `walk::<Segment>` and its callees are placed

`segWalkPlaced_of_allPlaced`: the placements that `segWalk_of_contracts` takes, from the image's placement `AllPlaced`.
`isa::keccak::place_value` is ingested, but `proverFunctions` does not list it, so its placement is the hypothesis
`hPV`; producer: PLACE6b (EntryFacts), which adds it to the list.
-/

namespace ProverAsm.Placement

open NativeRustcX64 ProverAsm.Statement.X64

public section

/-- **`walk::<Segment>` and its callees are placed**, from the image's placement. -/
theorem segWalkPlaced_of_allPlaced [Host] (hP : AllPlaced)
    (hPV : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k) :
    ProverX64V3Clmul.Execute.SegWalk.SegWalkPlaced where
  walk := Execute.placed_of_SegmentsSegment hP
  hints := hintsPlaced_of_allPlaced hP
  fmt := fmtPlaced_of_allPlaced hP
  errNew := Execute.placed_of_ExecErrorNew hP
  heapBase := Execute.placed_of_SegmentsSegment2 hP
  keccakFault := Execute.placed_of_MemClosure20 hP
  shuntNext := Execute.placed_of_ExecuteWalkNext hP
  placeValue := hPV
  link := Execute.placed_of_SegmentLink hP
  readK := Execute.placed_of_SegmentClosure17 hP
  pop := Execute.placed_of_StreamPop hP
  rowSetDrop := Execute.placed_of_TraceRowSetRowSet hP
  eventGrowOne := Execute.placed_of_SegmentsEventGrowOne hP
  pendGrowOne := Std.placed_of_RawVecGrowOne4 hP
  fixupGrowOne := Execute.placed_of_SegmentsFixupGrowOne hP
  drowVecGrowOne := Execute.placed_of_TraceDrowGrowOne hP
  lanesGrowOne := Std.placed_of_RawVecGrowOne2 hP
  u32GrowOne := Std.placed_of_RawVecGrowOne7 hP
  u32Reserve := Runtime.placed_of_ReserveCore hP
  krowPushMut := Execute.placed_of_TraceKrowPushMut hP
  finishGrow := Runtime.placed_of_FinishGrowCore hP

end

#guard_axioms segWalkPlaced_of_allPlaced

end ProverAsm.Placement
