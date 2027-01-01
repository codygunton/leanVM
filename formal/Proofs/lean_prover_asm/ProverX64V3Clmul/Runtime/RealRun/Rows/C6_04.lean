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
public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinState

/-!
# C6.04: `segments::finish`, the per-pc counts

`Deployment.C6.Target.FinishPcCounts`. One stop: directive 3847 of `segments::run`, the first arrival (the counts' loop). `F : FinG` is read from the memory there (`FinState.lean`), `rs` is the frame's word at 120.
The stacks of the model (`Sd`, `Sa`, the budget) are free: chosen by the row. The run with one thread has no segments and does not reach the stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_04 : Row :=
  { id := "C6.04", thm := "Deployment.C6.Target.FinishPcCounts", work := ["C6.04"], stops := [{ id := "segments_run@3847#1", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3847 }]
    premises := List.flatten [
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" "segments_run@3847#1" ProverX64V3Clmul.Execute.SegmentsRun.code],
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#2" "segments_run@3847#1" ProverX64V3Clmul.Execute.FinishClosure2Closure0.code],
      [.notChecked "RustAllocSpec" "a contract over all states"],
      [.notChecked "ClaimDrains" "a contract over all states"],
      [.notChecked "le" "free: Sd, a stack of the model, chosen by the row"],
      [.notChecked "le#2" "free: rt.budget and Sd, chosen by the row"],
      Fin.keysP "segments_run@3847#1" "PassCtx." Fin.passCtxKeys ["stack", "rtp", "scr", "ex", "topo", "cellW", "topoNw", "poolNw", "panicNw", "tlt", "itM", "itOff", "itStk", "stat", "ro"] Fin.finGhosts,
      [.notChecked "CntIn.sa" "free: Sa, a stack of the model, chosen by the row"],
      Fin.keysP "segments_run@3847#1" "CntIn." Fin.cntInKeys ["wL", "wBase", "wEnd", "wIt", "wRs", "rsTot", "rsP", "rsNw", "rsStill", "out", "outNw", "segW", "apart", "totNw", "cntNw", "cnt", "cntPool", "vt", "vtNw", "vtOff"] Fin.finGhosts,
      [atStop "segments_run@3847#1" "pc" (fun _ ↦ true) (fun _ ↦ "") "the stop is at directive 3847 of segments::run, by its request"],
      [atStop "segments_run@3847#1" "reg" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "R := rsp, chosen"],
      [atStop "segments_run@3847#1" "df" dfB fun _ ↦ "df is set"],
      [atStop "segments_run@3847#1" "dmem" (fun _ ↦ true) (fun _ ↦ "") "d := the stop's memory, chosen"],
      Fin.keysP "segments_run@3847#1" "" Fin.cntSums ["forall"] Fin.finGhosts ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
