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
# C6.03: `segments::finish`, the first pass (the fixups)

`Deployment.C6.Target.FinishMemoryFixup`. One stop: directive 3625 of `segments::run`, the first arrival (`.LSegmentsRun_567`, `merge`'s join). `F : FinG` is read from the memory there (`FinState.lean`): the frame's words, the outputs, their fixups and overlay tables.
The stacks of the model (`Sd`, the budget) are free: chosen by the row. The run with one thread has no segments and does not reach the stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_03 : Row :=
  { id := "C6.03", thm := "Deployment.C6.Target.FinishMemoryFixup", work := ["C6.03"], stops := [{ id := "segments_run@3625#1", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3625 }]
    premises := List.flatten [
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" "segments_run@3625#1" ProverX64V3Clmul.Execute.SegmentsRun.code],
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#2" "segments_run@3625#1" ProverX64V3Clmul.Execute.ExecuteRunClosure02.code],
      [.notChecked "ClaimDrains" "a contract over all states"],
      [{ name := "le", check := fun _ ↦ (verdictOf (decide (208 ≤ Fin.sD)) "", s!"Sd = {Fin.sD}") }],
      [.notChecked "le#2" "free: rt and its budget, a model choice"],
      Fin.keysP "segments_run@3625#1" "FinPre." Fin.finPreKeys ["stack", "pool", "steps", "rows", "blks", "bytes"] Fin.finGhosts,
      Fin.keysP "segments_run@3625#1" "FixPre." Fin.fixKeys ["wIt", "outLow", "segs", "jtNw", "jt", "apart", "reads", "still", "low", "pool", "vt", "vtNw", "vtOff"] Fin.finGhosts,
      [atStop "segments_run@3625#1" "pc" (fun _ ↦ true) (fun _ ↦ "") "the stop is at directive 3625 of segments::run, by its request"],
      [atStop "segments_run@3625#1" "reg" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "R := rsp, chosen"],
      [atStop "segments_run@3625#1" "df" dfB fun _ ↦ "df is set"],
      [atStop "segments_run@3625#1" "dmem" (fun _ ↦ true) (fun _ ↦ "") "d := the stop's memory, chosen"],
      Fin.keysP "segments_run@3625#1" "" Fin.fixSums ["forall", "forall#2"] Fin.finGhosts ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
