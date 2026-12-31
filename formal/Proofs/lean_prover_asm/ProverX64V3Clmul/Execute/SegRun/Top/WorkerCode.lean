module

public import ProverX64V3Clmul.Execute.ExtraPlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Callees
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentOver
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceSrowGrowOne
import ProverAsm.Heavy

/-!
# The code that P.06's claims reach: the frozen lists, and the placed bodies of a claim's callees (x86-64)

- `walkCode`, `dispatchCode`, `workerCode`: the frozen text's lists (`completedEvents`), with `mergeCode` and `errorFormatCode` of `FinishFrameOf`;
- `workerPlaced_of`: `Prep.WorkerPlaced` from `PinnedCalleePlacement fns workerCode`, the alignment of `place_value`'s constant, and `ExtraPlaced`: the placed functions that the frozen lists do not name.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul ProverX64V3Clmul.Execute

@[expose] public section

/-- The code that the interpreter's walk reaches (frozen text: `walkCode`). -/
def walkCode : List (List Directive) :=
  mergeCode ++ [GPowFind.code, GPowLogMiss.code, GPowExtend.code, HintsBoundedDlog.code,
    HintsGPowGPow.code, HintsGPowClosure0.code, Isa.OnceCall.code, StreamPop.code,
    KeccakKeccakInput.code, KeccakPlaceValue.code, TraceDrowGrowOne.code,
    TraceKrowGrowOne.code, TraceKrowPushMut.code, TraceSrowGrowOne.code,
    ExecuteMem2.code, ExecuteWalkNext.code, IndexInsert.code, IndexNew.code,
    HintsGPowClosure02.code, Std.RawVecGrowOne2.code, Std.RawVecInnerFinishGrow.code,
    Field.Gf264F64GrowOne.code, Field.F64Inv.code, Field.Gf264Frobenius.code]

/-- The pool's dispatcher (frozen text: `dispatchCode`). -/
def dispatchCode : List (List Directive) :=
  [Pool.ParallelDrain.code, Pool.ParallelPoolClosure0.code, Pool.ParallelPoolClosure02.code,
   Pool.TopologyTopologyClosure0.code, Pool.TopologyTopologyClosure02.code]

/-- The code of a claim and of its dispatch (frozen text: `workerCode`). -/
def workerCode : List (List Directive) :=
  walkCode ++ dispatchCode ++ [ExecuteMem.code, SegmentsSegment.code, ExecuteRunClosure0.code, ExecuteRunShim.code,
    PredictionOwn.code, GPowNew.code, SegmentLink.code, SegmentOver.code, SegmentSpread.code,
    SegmentsEventGrowOne.code, SegmentsFixupGrowOne.code, SegmentsOverClosure0.code]

end

/-- A code is in `workerCode`. -/
local macro "wcode" : tactic => `(tactic| simp only [dispatchCode, errorFormatCode, mergeCode, walkCode, workerCode, List.mem_append, List.mem_cons, true_or, or_true])

/-- A code is in `extraCode`. -/
local macro "mcode" : tactic => `(tactic| simp only [extraCode, List.mem_cons, true_or, or_true])

public section

/-- **The placed code of a claim's callees.** -/
theorem workerPlaced_of [Host] {fns : List (Kraken.Label × List Directive)} (h : PinnedCalleePlacement fns workerCode) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (hx : ExtraPlaced) : Prep.WorkerPlaced := by
  have P : ∀ {b : List Directive}, b ∈ workerCode → ∃ k, NativeRustcX64.Placed b k := fun hb ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (h.1 hb)
    exact h.2 g hg
  exact {
    walk := P (by wcode), rowSet := P (by wcode), args := P (by wcode), argsRehash := P (by wcode), own := P (by wcode), outDrop := P (by wcode), segDrop := P (by wcode)
    callees := {
      errNew := P (by wcode),
      over := P (by wcode),
      overRehash := P (by wcode),
      spread := P (by wcode),
      cacheInsert := hx _ (by mcode),
      cacheRehash := hx _ (by mcode),
      find := P (by wcode),
      readK := hx _ (by mcode),
      link := P (by wcode),
      linksRehash := P (by wcode),
      heapBase := hx _ (by mcode),
      pop := P (by wcode),
      alloc := P (by wcode),
      inv := P (by wcode),
      frobenius := P (by wcode),
      finishGrow := P (by wcode),
      pend := hx _ (by mcode),
      event := P (by wcode),
      fixup := P (by wcode),
      chunks := P (by wcode),
      lanes := P (by wcode),
      u32 := P (by wcode)
      format := ⟨P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode)⟩
      keccak := ⟨P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode)⟩
      align := hal }
    dlog := {
      closure := P (by wcode), gpowNew := P (by wcode), extend := P (by wcode), indexNew := P (by wcode), insert := P (by wcode), growOne := P (by wcode)
      finishGrow := P (by wcode), inv := P (by wcode), frobenius := P (by wcode), dlog := P (by wcode), init := P (by wcode) } }

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.workerPlaced_of
