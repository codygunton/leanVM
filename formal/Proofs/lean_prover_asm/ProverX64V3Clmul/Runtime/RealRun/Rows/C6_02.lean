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
public import ProverX64V3Clmul.Runtime.RealRun.Rows.RunSegcuts

/-!
# C6.02: `segments::finish`'s entry, from the segments' join

`Deployment.Executor.RealFinishEntry`. Two stops of one call of `segments::run`: its entry (the state `c.m0`) and directive 2131 (`AtRan`: the segments have run). `RunEntry.lean` reads them. The stacks of the model are free: chosen by the row.
What the walk's model state and the decoded plan decide is `by theorem` (`RunSegcuts.lean`, with what that leaves out); the machine's part of such a premise is a `+` check. The run with one thread has no segments and does not reach the second stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_02 : Row :=
  let e := RunE.runStop; let a := RunE.joinStop
  { id := "C6.02", thm := "Deployment.Executor.RealFinishEntry", work := ["C6.02"], stops := [RunE.callStop, e, RunE.setupStop, a, RunE.finStop]
    premises := List.flatten [
      ["MergeLib.alloc", "MergeLib.free", "MergeLib.bcmp", "MergeLib.memcpy", "MergeLib.bcmpDf", "MergeLib.args", "MergeLib.grow", "MergeLib.link", "MergeLib.conflict", "MergeLib.spread", "MergeLib.outDrop", "MergeLib.errDrop", "MergeLib.rehash", "MergeLib.reserve"].map fun k ↦ .notChecked k "a contract over all states",
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" a.id ProverX64V3Clmul.Execute.SegmentsRun.code,
        RunE.segcuts ["EntryFacts.layout", "EntryFacts.kit", "LinksBy", "AtRan.ran", "AtRan.rbx", "AtRan.outs", "AtRan.counts", "AtSite.toPoolSite"],
        RunE.layoutAll e.id a.id "+ EntryFacts.layout: all but runOff's kit reads", RunE.heldP e.id a.id "EntryFacts.held"],
      RunE.besides ["AtSite.toPoolSite"] (RunE.atSite e.id a.id false),
      [RunE.runP e.id a.id "forall" "" fun h R s w t ↦ letI : Host := h; RunE.sitePool R s w t],
      ["Fit.sr", "Fit.sm", "Fit.sa", "Fit.sap", "Fit.sw", "Fit.sd"].map fun k ↦ .notChecked k "free: z, the stacks of the model, chosen by the row",
      [RunE.runP e.id a.id "+ AtRan.ran: Base and HeadSlots, but the plan's shared reads and the outputs' events and seeds" "" fun h R s w t ↦ letI : Host := h; RunE.baseParts R s w t false ++ RunE.sofarRest R s w t false ++ RunE.slotsParts s t,
        RunE.runP e.id a.id "+ AtRan.rbx: RBX is the outputs' bytes" "" fun _ _ _ _ t ↦ [("RBX is the outputs' bytes", fun _ ↦ let n := (t.reg .rbx).toNat; decide (n % 584 = 0 ∧ 0 < n ∧ n / 584 ≤ 4096))],
        RunE.runP e.id a.id "le" "that RBX is 584 * segmentCount n c.threads: AtRan.rbx, which the theorem gives, and that the product does not wrap" fun _ _ _ _ t ↦ [("at least two segments, by RBX", fun _ ↦ decide (2 * 584 ≤ (t.reg .rbx).toNat))],
        RunE.openP "exists" "no theorem gives it: that the model's segments and their merge succeed. The run comes to finish (3625), which suggests it",
        RunE.runP e.id a.id "+ exists: outputs 0 and 1 have steps" "" fun _ _ _ _ t ↦ [0, 1].map fun i ↦ (s!"output {i} has steps", fun _ ↦
          let o := RunE.at' (Append.wb t (Fin.fw t 536)) (584 * i); mappedAtB t o 584 && decide (wordVal t o 8 ≠ 2 ^ 64 - 1 ∧ 0 < wordVal t (RunE.at' o 264) 8))]] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
