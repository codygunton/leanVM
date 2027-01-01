module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import ProverX64V3Clmul.Runtime.RealRun.Rows.RunEntry

/-!
# C6.02: `segments::finish`'s entry, from the segments' join

`Deployment.C6.Target.RealFinishEntry`. Three stops of one call of `segments::run`: its entry (the state `c.m0`), directive 2028 (after a setup of the pool) and directive 2131 (`AtRan`: the segments have run). `RunEntry.lean` reads them. The stacks of the model are free: chosen by the row.
What the walk's model state and the decoded plan decide is open: the model's run of the segments, the steps, the links. The run with one thread has no segments and does not reach the second stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_02 : Row :=
  let e : StopReq := { id := "segments_run@0", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 0 }
  let w : StopReq := { id := RunE.setupId, sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 2028, after := some e.id, sameThread := true }
  let a : StopReq := { id := "segments_run@2131", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 2131, after := some e.id, sameThread := true }
  { id := "C6.02", thm := "Deployment.C6.Target.RealFinishEntry", work := ["C6.02"], stops := [e, w, a]
    premises := List.flatten [
      ["MergeLib.alloc", "MergeLib.free", "MergeLib.bcmp", "MergeLib.memcpy", "MergeLib.bcmpDf", "MergeLib.args", "MergeLib.grow", "MergeLib.link", "MergeLib.conflict", "MergeLib.spread", "MergeLib.outDrop", "MergeLib.errDrop", "MergeLib.rehash", "MergeLib.reserve"].map fun k ↦ .notChecked k "a contract over all states",
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" a.id ProverX64V3Clmul.Execute.SegmentsRun.code,
        RunE.layoutAll e.id a.id "EntryFacts.layout", RunE.openP "EntryFacts.kit" "the workers' kit's reads are read-only bytes: the kit is not decoded", RunE.heldP e.id a.id "EntryFacts.held",
        RunE.openP "LinksBy" "a statement on the walk's model state: its links are within its steps"],
      RunE.atSite e.id a.id false,
      [RunE.runP e.id a.id "forall" "" fun h R s w t ↦ letI : Host := h; RunE.sitePool R s w t],
      ["Fit.sr", "Fit.sm", "Fit.sa", "Fit.sap", "Fit.sw", "Fit.sd"].map fun k ↦ .notChecked k "free: z, the stacks of the model, chosen by the row",
      [RunE.runP e.id a.id "AtRan.ran" "Sofar's clauses swap.live, handed, fresh, image, dispOff, wOk, tabReads, tabSrc; the model's pass and steps; the outputs' blocks; TABLE's values; what c.K reads" fun h R s w t ↦ letI : Host := h; RunE.baseParts R s w t false ++ RunE.slotsParts s t,
        RunE.runP e.id a.id "AtRan.rbx" "that the number is segmentCount n c.threads" fun _ _ _ _ t ↦ [("RBX is the outputs' bytes", fun _ ↦ let n := (t.reg .rbx).toNat; decide (n % 584 = 0 ∧ 0 < n ∧ n / 584 ≤ 4096))],
        RunE.openP "AtRan.outs" "the outputs against the model's segments", RunE.openP "AtRan.counts" "a statement on the walk's model state",
        RunE.runP e.id a.id "le" "that the number is segmentCount n c.threads" fun _ _ _ _ t ↦ [("at least two segments, by RBX", fun _ ↦ decide (2 * 584 ≤ (t.reg .rbx).toNat))],
        RunE.openP "exists" "the model's run of the segments and their merge"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
