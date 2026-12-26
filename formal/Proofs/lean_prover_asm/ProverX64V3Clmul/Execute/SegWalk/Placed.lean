module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentClosure17
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import ProverAsm.Runtime.X64.Fmt.Placed
public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import ProverX64V3Clmul.Hints.Placed

/-!
# `walk::<Segment>`'s functions are placed

`SegWalkPlaced`: `walk::<Segment>` and the functions it reaches whose contracts are proved, a part of the image's
placement. `over`, `spread`, the cache's insert and `keccak_input` have no proof yet, so no
field (`SegWalkOpen`, `SegWalk/OfContracts.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64

@[expose] public section

/-- **The code of `walk::<Segment>`** and of its proved callees is in the program. -/
structure SegWalkPlaced [Host] : Prop where
  walk : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k
  hints : ProverX64V3Clmul.Hints.HintsPlaced
  fmt : ProverAsm.Runtime.X64.Fmt.FmtPlaced
  errNew : ∃ k, Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k
  heapBase : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegment2.code k
  keccakFault : ∃ k, Placed ProverX64V3Clmul.Execute.MemClosure20.code k
  shuntNext : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k
  placeValue : ∃ k, Placed ProverX64V3Clmul.Execute.KeccakPlaceValue.code k
  link : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentLink.code k
  readK : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentClosure17.code k
  pop : ∃ k, Placed ProverX64V3Clmul.Execute.StreamPop.code k
  rowSetDrop : ∃ k, Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode k
  eventGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k
  pendGrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code k
  fixupGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code k
  drowVecGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k
  lanesGrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k
  u32GrowOne : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k
  u32Reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k
  krowPushMut : ∃ k, Placed ProverX64V3Clmul.Execute.TraceKrowPushMut.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k

end

end ProverX64V3Clmul.Execute.SegWalk
