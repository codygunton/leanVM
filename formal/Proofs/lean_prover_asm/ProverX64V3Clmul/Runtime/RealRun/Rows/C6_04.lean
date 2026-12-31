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
# C6.04: `segments::finish`, the per-pc counts

`Deployment.Executor.FinishPcCounts`. One stop: directive 3847 of `segments::run`, the first arrival (the counts' loop). `F : FinG` is read from the finish context, which has no check yet.

**The premises on the context `c`, the walk's ghosts and the runtime's states** (`SegRunPre`, `AtFin`, `AtSite`, `FinG`'s fields) have no check written yet: each is a `not checked` premise with this reason, so the row is not complete.
What is checked: the placements of the functions (on the record's host, and their bytes in memory at the stop), and the registers at the stop. The stacks of the model (`Sd`, `Sf`, the budget) are free: chosen by the row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_04 : Row :=
  { id := "C6.04", thm := "Deployment.Executor.FinishPcCounts", work := ["C6.04"], stops := [{ id := "s", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3847 }]
    premises := List.flatten [
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" "s" ProverX64V3Clmul.Execute.SegmentsRun.code],
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#2" "s" ProverX64V3Clmul.Execute.FinishClosure2Closure0.code],
      [.notChecked "RustAllocSpec" "a contract over all states"],
      [.notChecked "ClaimDrains" "a contract over all states"],
      [.notChecked "le" "free: Sd, a stack of the model, chosen by the row"],
      [.notChecked "le#2" "free: rt.budget and Sd, chosen by the row"],
      [.notChecked "PassCtx.stack" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.rtp" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.scr" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.ex" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.topo" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.cellW" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.topoNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.poolNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.panicNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.tlt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.itM" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.itOff" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.itStk" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.stat" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "PassCtx.ro" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "CntIn.sa" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.wL" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.wBase" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.wEnd" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.wIt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.wRs" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.rsTot" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.rsP" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.rsNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.rsStill" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.out" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.outNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.segW" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.apart" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.totNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.cntNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.cnt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.cntPool" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.vt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.vtNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "CntIn.vtOff" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [atStop "s" "pc" (fun _ ↦ true) (fun _ ↦ "") "the stop is at directive 3847 of segments::run, by its request"],
      [atStop "s" "reg" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "R := rsp, chosen"],
      [atStop "s" "df" dfB fun _ ↦ "df is set"],
      [atStop "s" "dmem" (fun _ ↦ true) (fun _ ↦ "") "d := the stop's memory, chosen"],
      [.notChecked "forall" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
