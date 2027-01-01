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
public import ProverX64V3Clmul.Execute.SegRun.Top.FinDrops

/-!
# C6.02: `segments::finish`'s entry, at the join

`Deployment.Executor.RealFinishEntry`. One stop: directive 3625 of `segments::run` (the join, `AtRan`), the first arrival.

**The premises on the context `c`, the walk's ghosts and the runtime's states** (`SegRunPre`, `AtFin`, `AtSite`, `FinG`'s fields) have no check written yet: each is a `not checked` premise with this reason, so the row is not complete.
What is checked: the placements of the functions (on the record's host, and their bytes in memory at the stop), and the registers at the stop. The stacks of the model (`Sd`, `Sf`, the budget) are free: chosen by the row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_02 : Row :=
  { id := "C6.02", thm := "Deployment.Executor.RealFinishEntry", work := ["C6.02"], stops := [{ id := "s", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3625 }]
    premises := List.flatten [
      [.notChecked "MergeLib.alloc" "a contract over all states"],
      [.notChecked "MergeLib.free" "a contract over all states"],
      [.notChecked "MergeLib.bcmp" "a contract over all states"],
      [.notChecked "MergeLib.memcpy" "a contract over all states"],
      [.notChecked "MergeLib.bcmpDf" "a contract over all states"],
      [.notChecked "MergeLib.args" "a contract over all states"],
      [.notChecked "MergeLib.grow" "a contract over all states"],
      [.notChecked "MergeLib.link" "a contract over all states"],
      [.notChecked "MergeLib.conflict" "a contract over all states"],
      [.notChecked "MergeLib.spread" "a contract over all states"],
      [.notChecked "MergeLib.outDrop" "a contract over all states"],
      [.notChecked "MergeLib.errDrop" "a contract over all states"],
      [.notChecked "MergeLib.rehash" "a contract over all states"],
      [.notChecked "MergeLib.reserve" "a contract over all states"],
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" "s" ProverX64V3Clmul.Execute.SegmentsRun.code],
      [.notChecked "EntryFacts.layout" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "EntryFacts.kit" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "EntryFacts.held" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "LinksBy" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "SegRunPre.rt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.df" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.align" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.shared" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.planWF" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.ins" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.readsOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.readsGot" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.counts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.cnts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.empty" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.emptyLive" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.objs" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.live" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.disj" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.res" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.jt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.wconsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.roTable" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.constsTable" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.ro" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.objsMapped" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.countsLen" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.streamsLen" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.fpLt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.pos" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.consts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.table" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.wOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.wGot" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.errConsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.roReads" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.noPrint" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.marks" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.pool" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.poolReads" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.poolNeeds" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.stackLive" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.planHead" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.runRo" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.segRo" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.segPools" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.rowsAligned" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "SegRunPre.hole" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "AtSite.toPoolSite" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "AtSite.inTask" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "AtSite.clear" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "Fit.sr" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "Fit.sm" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "Fit.sa" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "Fit.sap" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "Fit.sw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "Fit.sd" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "AtRan.ran" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "AtRan.rbx" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "AtRan.outs" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "AtRan.counts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "le" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "exists" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
