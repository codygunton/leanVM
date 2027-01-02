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
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore

/-!
# C6.09: `segments::finish`, the drops

`Deployment.C6.Target.FinishPublished`. Three stops of one call of `segments::run`: its entry (the state `c.m0`), directive 2028 (after a setup of the pool) and directive 3625 (`AtFin`, `finish`'s start). `RunEntry.lean` reads them. The stacks of the model are free: chosen by the row.
What the walk's model state and the decoded plan decide is open. The run with one thread has no segments and does not reach the second stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_09 : Row :=
  let e : StopReq := { id := "segments_run@0", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 0 }
  let w : StopReq := { id := RunE.setupId, sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 2028, after := some e.id, sameThread := true }
  let a : StopReq := { id := "segments_run@3625", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3625, after := some e.id, sameThread := true }
  let left := "the outputs' other blocks (events, links, hints)"
  { id := "C6.09", thm := "Deployment.C6.Target.FinishPublished", work := ["C6.09"], stops := [e, w, a]
    premises := List.flatten [
      [placedP "Placed" ProverX64V3Clmul.Execute.SegmentsRun.code,
        placedP "Placed#2" ProverX64V3Clmul.Execute.ExecuteRunClosure02.code,
        placedP "Placed#3" ProverX64V3Clmul.Execute.FinishClosure2Closure0.code,
        placedP "Placed#4" ProverX64V3Clmul.Execute.RowSetAppend.code,
        placedP "Placed#5" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        placedP "Placed#6" ProverX64V3Clmul.Execute.TraceRowsClosure03.code,
        placedP "Placed#7" ProverX64V3Clmul.Execute.TraceRowsClosure02.code,
        placedP "Placed#8" ProverX64V3Clmul.DropGlue.RunVec2.oCode,
        placedP "Placed#9" ProverX64V3Clmul.DropGlue.RowSet.rsCode,
        placedP "Placed#10" ProverX64V3Clmul.DropGlue.Seg.sCode,
        placedP "Placed#11" ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code, placedP "Placed#12" ProverX64V3Clmul.Runtime.ReserveCore.code, placedP "Placed#13" ProverX64V3Clmul.Runtime.FinishGrowCore.code],
      [RunE.runP e.id a.id "AtFin.base" "Sofar's clauses swap.live, handed, fresh, image, dispOff, wOk, tabReads, tabSrc; TABLE's values; what c.K reads" fun h R s w t ↦ letI : Host := h; RunE.baseParts R s w t true,
        RunE.openP "AtFin.pass" "the model's pass", RunE.openP "AtFin.passE" "the model's steps", RunE.runP e.id a.id "AtFin.slots" "" fun h _ s _ t ↦ letI : Host := h; RunE.slotsParts s t,
        RunE.openP "AtFin.env" "the environment of the callees over the decoded plan: its places are SegRunPre's", RunE.openP "AtFin.model" "the model's segments and their merge",
        RunE.runP e.id a.id "AtFin.ownLive" left fun _ _ _ _ t ↦ [("ownLive", fun _ ↦ let l := setOf (Append.liveL t); (RunE.outB t).all fun b ↦ decide (0 < b.2) && l.contains (keyOf b))],
        RunE.runP e.id a.id "AtFin.disj" left fun h _ s _ t ↦ letI : Host := h; [("disj", fun _ ↦ sepSelfB (RunE.lvAt s t true))],
        RunE.runP e.id a.id "AtFin.objs" left fun h _ s _ t ↦ letI : Host := h; let f := (Fin.R t - 8#64, 2456); [("objs", fun _ ↦ sepSelfB (f :: RunE.objs s ++ RunE.lvAt s t true)), ("mapped", fun _ ↦ (f :: RunE.objs s).all fun r ↦ mappedAtB t r.1 r.2)]],
      RunE.atSite e.id a.id true,
      ["Fit.sr", "Fit.sm", "Fit.sa", "Fit.sap", "Fit.sw", "Fit.sd"].map fun k ↦ .notChecked k "free: z, the stacks of the model, chosen by the row",
      RunE.entryPre e.id a.id, RunE.layoutP e.id a.id "Layout.", RunE.poolHeld e.id a.id "PoolHeld.",
      [RunE.runP e.id a.id "FinInput.env" "off what c.K reads: the kit's reads are not decoded" fun h R s w t ↦ letI : Host := h; RunE.sitePool R s w t ++
          [("off TABLE, c.E's reads and the image", fun _ ↦ sepB (RunE.siteW R t ++ RunE.setupW R s w) (RunE.tableR t ++ RunE.envR ++ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions ++ [(RunE.pl s, 8)]))],
        RunE.openP "FinInput.kit" "the workers' kit's reads: the kit is not decoded",
        RunE.runP e.id a.id "FinInput.group" "" fun h R s w t ↦ letI : Host := h; [("group", fun _ ↦ decide (wordVal t (RunE.at' (RunE.ma s) 704) 8 ≠ 0) || sepB [(Append.wb t (RunE.at' (RunE.ma s) 696), 16)] (RunE.siteW R t ++ RunE.setupW R s w))],
        RunE.runP e.id a.id "LinksStatic" "" fun h _ s _ t ↦ letI : Host := h; [("LinksStatic", fun _ ↦ RunE.linksB s t)]],
      ["ClaimDrains", "MemcpySpec", "RustAllocSpec", "MallocSpec", "ReallocSpec", "TlsGetAddrSpec", "PltJmp", "FreeSpec", "FreeSpec#2"].map fun k ↦ .notChecked k "a contract over all states",
      ["le", "le#2", "le#3", "le#4"].map fun k ↦ .notChecked k "free: a stack of the model or the budget, chosen by the row"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
