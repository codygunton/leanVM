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
# C6.03: `segments::finish`, the first pass (the fixups)

`Deployment.Executor.FinishMemoryFixup`. One stop: directive 3625 of `segments::run`, the first arrival (`.LSegmentsRun_567`, `merge`'s join). `F : FinG` is read from the finish context, which has no check yet.

**The premises on the context `c`, the walk's ghosts and the runtime's states** (`SegRunPre`, `AtFin`, `AtSite`, `FinG`'s fields) have no check written yet: each is a `not checked` premise with this reason, so the row is not complete.
What is checked: the placements of the functions (on the record's host, and their bytes in memory at the stop), and the registers at the stop. The stacks of the model (`Sd`, `Sf`, the budget) are free: chosen by the row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_03 : Row :=
  { id := "C6.03", thm := "Deployment.Executor.FinishMemoryFixup", work := ["C6.03"], stops := [{ id := "s", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3625 }]
    premises := List.flatten [
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed" "s" ProverX64V3Clmul.Execute.SegmentsRun.code],
      [ProverX64V3Clmul.Runtime.RealRun.placedAt "Placed#2" "s" ProverX64V3Clmul.Execute.ExecuteRunClosure02.code],
      [.notChecked "ClaimDrains" "a contract over all states"],
      [.notChecked "le" "free: Sd, a stack of the model, chosen by the row"],
      [.notChecked "le#2" "free: rt.budget and Sd, chosen by the row"],
      [.notChecked "FinPre.stack" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FinPre.pool" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FinPre.steps" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FinPre.rows" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FinPre.blks" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FinPre.bytes" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "FixPre.wIt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.outLow" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.segs" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.jtNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.jt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.apart" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.reads" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.still" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.low" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.pool" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.vt" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.vtNw" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states", .notChecked "FixPre.vtOff" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [atStop "s" "pc" (fun _ ↦ true) (fun _ ↦ "") "the stop is at directive 3625 of segments::run, by its request"],
      [atStop "s" "reg" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "R := rsp, chosen"],
      [atStop "s" "df" dfB fun _ ↦ "df is set"],
      [atStop "s" "dmem" (fun _ ↦ true) (fun _ ↦ "") "d := the stop's memory, chosen"],
      [.notChecked "forall" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"],
      [.notChecked "forall#2" "no check written: a predicate on the context c, the walk's ghosts and the runtime's states"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
