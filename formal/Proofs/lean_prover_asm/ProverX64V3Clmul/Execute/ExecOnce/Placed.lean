module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import ProverX64V3Clmul.Execute.WalkMem.Placed

/-!
# `execute_once`'s inner calls are placed

`ExecOncePlaced`: the code that `executeOnce_of_parts` takes, each function at some address. A part of the image's
placement.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64
open ProverX64V3Clmul.Execute.WalkMem (WalkMemPlaced)

@[expose] public section

/-- **The code of `execute_once`'s inner calls** is in the program. -/
structure ExecOncePlaced [Host] : Prop where
  walkMem : WalkMemPlaced
  segRun : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsRun.code k
  outVecDrop : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code k
  segmentDrop : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code k
  own : ∃ k, Placed ProverX64V3Clmul.Execute.PredictionOwn.code k
  rustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k

end

end ProverX64V3Clmul.Execute.ExecOnce
