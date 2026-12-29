module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import ProverAsm.Runtime.LibcWitness.Pool
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import ProverX64V3Clmul.DropGlue.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Room

/-!
# Part of `FirstHalf` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf`:
`AtRan`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The segments' run returned** (2131): what the join of the workers hands to the merge: `Ran`, the outputs' bytes in
RBX, what the outputs hold (`RanSegs`, `RanKeep`, `RanCounts`) and the counts of the serial state at the pass's head
(`Prep.CountsBy`, which `countsBy_dispatch` keeps from pass to pass). -/
structure AtRan [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  ran : Ran c s t yp p n es' bl own σ tb st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)
  outs : ∃ (ob : BitVec 64) (pg : Nat → BitVec 64) (obl : Nat → List Region),
    RanSegs c yp p n ob pg obl own st.data.dmem ∧
      RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem ∧
      RanCounts c ob (segmentCount n c.threads) st.data.dmem
  counts : Prep.CountsBy s

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
