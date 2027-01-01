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
# C6.01: the walk's row emission

`Deployment.Executor.RowEmission`. No stop: the two parts are about the walk's entry (`WalkMemPre`) and a worker's claim (`SegWalkPre`), whose states are not a stop of the main thread's recorded run.

**The premises on the context `c`, the walk's ghosts and the runtime's states** (`SegRunPre`, `AtFin`, `AtSite`, `FinG`'s fields) have no check written yet: each is a `not checked` premise with this reason, so the row is not complete.
What is checked: the placements of the functions (on the record's host, and their bytes in memory at the stop), and the registers at the stop. The stacks of the model (`Sd`, `Sf`, the budget) are free: chosen by the row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_01 : Row :=
  { id := "C6.01", thm := "Deployment.Executor.RowEmission", work := ["C6.01"], stops := []
    premises := List.flatten [
      [placedP "c1:Placed" ProverX64V3Clmul.Execute.ExecuteMem.code],
      [.notChecked "c1:forall" "a contract over all states"],
      [.notChecked "c1:pre.WalkMemPre.rt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.df" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.align" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.stop" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.shared" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.planWF" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.ins" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.readsOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.counts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.empty" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.objs" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.live" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.disj" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.res" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.jt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.wconsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.roTable" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.constsTable" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.ro" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.stopOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.objsMapped" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.countsLen" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.streamsLen" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.fpLt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.pos" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.consts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.cnts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.table" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.wOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.wGot" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c1:pre.WalkMemPre.errConsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:ClaimTable.off" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.got" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.noWrap" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.map" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.mine" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.gotMap" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.hole" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.consts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.shared" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:ClaimTable.other" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [placedP "c2:Placed" ProverX64V3Clmul.Execute.SegmentsSegment.code],
      [placedP "c2:Placed#2" ProverX64V3Clmul.Execute.TraceRowSetRowSet.code],
      [.notChecked "c2:CalleeCode.errNew" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.over" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.overRehash" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.spread" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.cacheInsert" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.cacheRehash" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.find" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.readK" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.link" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.linksRehash" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.heapBase" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.pop" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.alloc" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.inv" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.frobenius" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.finishGrow" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.pend" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.event" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.fixup" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.chunks" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.lanes" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.u32" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.format" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.keccak" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:CalleeCode.align" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:DlogPlaced.toClosurePlaced" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:DlogPlaced.dlog" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:DlogPlaced.init" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:le" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.rt.StackOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.rt.Inv" "a contract over all states"],
      [.notChecked "c2:pre.SegWalkPre.rt.LiveApart" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.rt.forall" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.rt.GotSlots" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.rt.GotOffStack" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.df" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.align" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.stop" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.shared" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.objs" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.caps" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.fresh" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.rowsNew" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.live" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.disj" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.res" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.pageCount" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.page" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.cells" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.wOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.wGot" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.countsLe" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.countsRoom" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.stopOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.pos" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.objsMapped" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.countsLen" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.planWF" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.names" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.emptyCtrl" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.readsOk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.gLive" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.pages" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.roOff" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.segConsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.errConsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.keccakConsts" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.ownPaged" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.table" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.hints" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.pools" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.roApart" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.jt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.SegWalkPre.sites" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.WalkIn.rt" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.stk" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.res" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.seg" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.run" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.lanes" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.own" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.cells" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.pgt" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.stop" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.shared" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.names" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.gtab" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.gblocks" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.consts" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.segConsts" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.jt" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.prog" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.sites" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.short" "a contract over all states"],
      [.notChecked "c2:pre.WalkIn.frozen" "a contract over all states"],
      [.notChecked "c2:pre.WalkModel.cache" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:pre.WalkModel.streams" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "c2:pre.WalkModel.stop" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "c2:pre.Or" "a contract over all states"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
