module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.RunEntry
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldInsert
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentClosure17
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentLink
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentOver
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsEventGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsFixupGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
public import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow

/-!
# C6.01: the walk's row emission

`Deployment.C6.Target.RowEmission`. Two stops: the first entry of `walk::<Mem>`, on the main thread, and the first entry of `walk::<Segment>`, on the thread of a claim. The run with one thread has no segments and does not reach the second.

- First part: `σ`, `bl`, `tb` as in `RunEntry.lean`, which has the clauses (the two functions take the same objects in the same registers); `S + walkFrame` is its `S0`. `stop` is what the 24 bytes at R9 say. The plan, the program, the state `x` and the steps `es` are not decoded, nor is what `K` reads.
- Second part: the placements; of the claim's state, what the registers and the constants say. The claim's own `F`, `R`, `W`, `Z`, its decoded objects and the plan are not read.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Runtime.RealRun.Rows.RunE (at' stk0 objs walkW bl0 segKeys saneAt areaB pools bytesAt jtE ma ra la)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb)

@[expose] public section

namespace C601

def stop24 (s : Stop) : Blk := (s.reg .r9, 24)

section
variable [Kraken.Labels]

/-- The clauses of the walk's entry that are not `SegRunPre`'s too. -/
def ownKeys (s : Stop) : Option String → Parts
  | some "stop" => [("the tag and 24 bytes", fun _ ↦ decide (wordVal s (s.reg .r9) 4 ≤ 2) && mappedAtB s (s.reg .r9) 24)]
  | some "stopOk" => [("stopOk", fun _ ↦ mappedAtB s (s.reg .r9) 24 && noWrapB (s.reg .r9) 24 && sepB [stop24 s] (stk0 s :: walkW s))]
  | _ => []

end

/-- The clause `k` of `WalkMemPre` at the stop `e`; `left` what the check does not say. -/
def walkP (e k : String) (left : String) : Premise :=
  { name := "c1:pre.WalkMemPre." ++ k, stops := [e], proved := false, check := fun c ↦ c.at e fun s0 ↦ c.onHost fun h ↦ letI : Host := h
      let s := s0.quiet; let g := "σ: Stop.σP, the other threads' stacks the runtime's; bl, tb: by the objects' headers; S + walkFrame = 19472 (a choice)"
      if !(fits s.dataRegions && saneAt s (ma s) (ra s) (la s)) then (.fails "a count passes the bound", g) else
      let parts := ownKeys s (some k) ++ (((segKeys h).lookup k).map fun f ↦ f.1 c.rcd s).getD []
      let bad := parts.filterMap fun p ↦ if p.2 () then none else some p.1
      if parts.isEmpty then (.fails "no such clause", g) else if !bad.isEmpty then (.fails (", ".intercalate bad), g) else if left.isEmpty then (.holds, g) else (.notChecked s!"the rest holds; left: {left}", g) }

def segObjs (s : Stop) : List Blk := [(s.reg .rdi, 104), (s.reg .rdx, 272), (s.reg .rcx, 288), (s.reg .r8, 24)]
def segStk (s : Stop) : Blk := (s.reg .rsp - BitVec.ofNat 64 8192, 8200)

section
variable [Kraken.Labels]

def segParts (R : Rec) (s : Stop) : String → Parts
  | "df" => [("df", fun _ ↦ dfB s)]
  | "align" => [("align", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8))]
  | "stop" => [("Stop::At", fun _ ↦ wordAtB s (s.reg .r9) 4 2 && mappedAtB s (s.reg .r9) 24)]
  | "rowsNew" => [("the six tables", fun _ ↦ (List.range 6).all fun t ↦ wordAtB s (at' (s.reg .rcx) (56 + 32 * t)) 8 8)]
  | "res" => [("res", fun _ ↦ mappedAtB s (s.reg .rdi) 104)]
  | "objsMapped" => [("objsMapped", fun _ ↦ (segObjs s).all fun r ↦ mappedAtB s r.1 r.2)]
  | "emptyCtrl" => [("the four tables", fun _ ↦ [88, 120, 152, 192].all fun o ↦ decide (wordVal s (at' (s.reg .rdx) (o + 8)) 8 ≠ 0) || decide (wb s (at' (s.reg .rdx) o) = addrOf SegRun.Args.emptyGroupLabel))]
  | "stopOk" => [("stopOk", fun _ ↦ mappedAtB s (s.reg .r9) 24 && noWrapB (s.reg .r9) 24 && sepB [stop24 s] (segStk s :: segObjs s))]
  | "jt" => [("jt", fun _ ↦ [0, 1].all fun t ↦ (SegRun.segJtTargets t).zipIdx.all fun (l, j) ↦ jtE s (SegRun.segJtLabel t) j (Kraken.label! l).toBitVec)]
  | "segConsts" => [("the bytes", fun _ ↦ pools s SegWalk.segConsts), ("their places", fun _ ↦ let l := ProverAsm.Runtime.HashTable.poolRegions SegWalk.segConsts; sepB l (segStk s :: segObjs s) && l.all fun r ↦ mappedAtB s r.1 r.2 && offOwnB R s r)]
  | "errConsts" => [("the strings", fun _ ↦ errConsts.all fun p ↦ bytesAt s p.1 p.2), ("their places", fun _ ↦ sepB errConstRegions [segStk s] && errConstRegions.all fun r ↦ mappedAtB s r.1 r.2 && offOwnB R s r)]
  | "rt" => [("rt", fun _ ↦ rtPreB R s 8192)]
  | _ => []

end

/-- The clauses `k` of `SegWalkPre` at the entry `e` of `walk::<Segment>`. -/
def segP (e k key left : String) : Premise :=
  { name := key, stops := [e], proved := false, check := fun c ↦ c.at e fun s0 ↦ c.onHost fun h ↦ letI : Host := h
      let s := s0.quiet; let g := "the first claim's walk; σ: Stop.σP, the other threads' stacks the runtime's; S = 8192 (a choice)"
      let parts := segParts c.rcd s k; let bad := parts.filterMap fun p ↦ if p.2 () then none else some p.1
      if parts.isEmpty then (.fails "no such clause", g) else if !(fits s.dataRegions) || !bad.isEmpty then (.fails (", ".intercalate bad), g) else if left.isEmpty then (.holds, g) else (.notChecked s!"the rest holds; left: {left}", g) }

end C601

def rowC6_01 : Row :=
  let e : StopReq := { id := "walk_mem@0", sym := some (symOf ProverX64V3Clmul.Execute.ExecuteMem.code), directive := some 0 }
  let s : StopReq := { id := "walk_segment@0", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsSegment.code), directive := some 0 }
  { id := "C6.01", thm := "Deployment.C6.Target.RowEmission", work := ["C6.01"], stops := [e, s]
    premises := List.flatten [
      [placedP "c1:Placed" ProverX64V3Clmul.Execute.ExecuteMem.code, .notChecked "c1:forall" "a contract over all states", .notChecked "c1:Held" "free: K, whose Held is RowsHeld by choice", RunE.openP "c1:forall#2" "a statement on the model: the steps before the walk are of the program", RunE.openP "c1:WalkIn.stopIn" "a statement on the model: a Stop::At names one of the run's streams", RunE.openP "c1:WalkIn.sizes" "a statement on the model: the run's lists are within its steps"],
      [C601.walkP e.id "rt" "",
        C601.walkP e.id "df" "",
        C601.walkP e.id "align" "",
        C601.walkP e.id "stop" "",
        RunE.openP "c1:pre.WalkMemPre.shared" "the decoded plan, K's reads or the walk's model state: not read from the record",
        RunE.openP "c1:pre.WalkMemPre.planWF" "the decoded plan, K's reads or the walk's model state: not read from the record",
        RunE.openP "c1:pre.WalkMemPre.ins" "the decoded plan, K's reads or the walk's model state: not read from the record",
        RunE.openP "c1:pre.WalkMemPre.readsOk" "the decoded plan, K's reads or the walk's model state: not read from the record",
        RunE.openP "c1:pre.WalkMemPre.counts" "the decoded plan, K's reads or the walk's model state: not read from the record",
        C601.walkP e.id "empty" "",
        RunE.openP "c1:pre.WalkMemPre.objs" "the decoded plan, K's reads or the walk's model state: not read from the record",
        C601.walkP e.id "live" "",
        C601.walkP e.id "disj" "",
        C601.walkP e.id "res" "",
        C601.walkP e.id "jt" "",
        C601.walkP e.id "wconsts" "",
        C601.walkP e.id "roTable" "",
        C601.walkP e.id "constsTable" "",
        C601.walkP e.id "ro" "",
        C601.walkP e.id "stopOk" "",
        C601.walkP e.id "objsMapped" "",
        RunE.openP "c1:pre.WalkMemPre.countsLen" "the decoded plan, K's reads or the walk's model state: not read from the record",
        RunE.openP "c1:pre.WalkMemPre.streamsLen" "the decoded plan, K's reads or the walk's model state: not read from the record",
        C601.walkP e.id "fpLt" "",
        C601.walkP e.id "pos" "",
        C601.walkP e.id "consts" "FROBENIUS's 6144 bytes are not compared with the table",
        RunE.openP "c1:pre.WalkMemPre.cnts" "the decoded plan, K's reads or the walk's model state: not read from the record",
        C601.walkP e.id "table" "the powers in a TABLE that is built are not compared",
        C601.walkP e.id "wOk" "off what K reads: not decoded",
        C601.walkP e.id "wGot" "",
        C601.walkP e.id "errConsts" "off what K reads: not decoded"],
      [RunE.openP "c2:ClaimTable.off" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.got" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.noWrap" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.map" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.mine" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.gotMap" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.hole" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.consts" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.shared" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:ClaimTable.other" "the claim's own memory and its decoded objects: not read from the record",
        placedP "c2:Placed" ProverX64V3Clmul.Execute.SegmentsSegment.code,
        placedP "c2:Placed#2" ProverX64V3Clmul.Execute.TraceRowSetRowSet.code,
        placedP "c2:CalleeCode.errNew" ProverX64V3Clmul.Execute.ExecErrorNew.code,
        placedP "c2:CalleeCode.over" ProverX64V3Clmul.Execute.SegmentOver.code,
        placedP "c2:CalleeCode.overRehash" ProverX64V3Clmul.Execute.SegmentsOverClosure0.code,
        placedP "c2:CalleeCode.spread" ProverX64V3Clmul.Execute.SegmentSpread.code,
        placedP "c2:CalleeCode.cacheInsert" ProverX64V3Clmul.Execute.ExecuteFoldInsert.code,
        placedP "c2:CalleeCode.cacheRehash" ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code,
        placedP "c2:CalleeCode.find" ProverX64V3Clmul.Execute.GPowFind.code,
        placedP "c2:CalleeCode.readK" ProverX64V3Clmul.Execute.SegmentClosure17.code,
        placedP "c2:CalleeCode.link" ProverX64V3Clmul.Execute.SegmentLink.code,
        placedP "c2:CalleeCode.linksRehash" ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code,
        placedP "c2:CalleeCode.heapBase" ProverX64V3Clmul.Execute.SegmentsSegment2.code,
        placedP "c2:CalleeCode.pop" ProverX64V3Clmul.Execute.StreamPop.code,
        placedP "c2:CalleeCode.alloc" ProverX64V3Clmul.Std.AllocGlobal.code,
        placedP "c2:CalleeCode.inv" ProverX64V3Clmul.Field.F64Inv.code,
        placedP "c2:CalleeCode.frobenius" ProverX64V3Clmul.Field.Gf264Frobenius.code,
        placedP "c2:CalleeCode.finishGrow" ProverX64V3Clmul.Runtime.FinishGrowCore.code,
        placedP "c2:CalleeCode.pend" ProverX64V3Clmul.Std.RawVecGrowOne4.code,
        placedP "c2:CalleeCode.event" ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code,
        placedP "c2:CalleeCode.fixup" ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code,
        placedP "c2:CalleeCode.chunks" ProverX64V3Clmul.Execute.TraceDrowGrowOne.code,
        placedP "c2:CalleeCode.lanes" ProverX64V3Clmul.Std.RawVecGrowOne2.code,
        placedP "c2:CalleeCode.u32" ProverX64V3Clmul.Std.RawVecGrowOne7.code,
        allOf "c2:CalleeCode.format" ([ProverX64V3Clmul.Runtime.FormatInner.code, ProverX64V3Clmul.Runtime.FmtWrite.code, ProverX64V3Clmul.Runtime.StringWriteStr.code, ProverX64V3Clmul.Runtime.ReserveAlloc.code, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code, ProverX64V3Clmul.Runtime.FmtPad.code, ProverX64V3Clmul.Runtime.FmtPadIntegral.code, ProverX64V3Clmul.Runtime.FmtWritePrefix.code, ProverX64V3Clmul.Runtime.FmtStrVerifier.code, ProverX64V3Clmul.Runtime.FmtStrCore.code, ProverX64V3Clmul.Runtime.FmtString.code, ProverX64V3Clmul.Runtime.FmtUsize.code, ProverX64V3Clmul.Runtime.FmtU32.code].zipIdx.map fun (F, i) ↦ placedP s!"c2:CalleeCode.format#{i}" F),
        allOf "c2:CalleeCode.keccak" ([ProverX64V3Clmul.Execute.KeccakKeccakInput.code, ProverX64V3Clmul.Execute.MemClosure20.code, ProverX64V3Clmul.Execute.KeccakPlaceValue.code, ProverX64V3Clmul.Execute.ExecuteWalkNext.code, ProverX64V3Clmul.Execute.TraceKrowPushMut.code].zipIdx.map fun (F, i) ↦ placedP s!"c2:CalleeCode.keccak#{i}" F),
        { name := "c2:CalleeCode.align", check := fun c ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (decide ((addrOf ".LCPI195_0").toNat % 32 = 0)) s!"{(addrOf ".LCPI195_0").toNat}", "") },
        allOf "c2:DlogPlaced.toClosurePlaced" ([ProverX64V3Clmul.Execute.HintsGPowClosure02.code, ProverX64V3Clmul.Execute.GPowNew.code, ProverX64V3Clmul.Execute.GPowExtend.code, ProverX64V3Clmul.Execute.IndexNew.code, ProverX64V3Clmul.Execute.IndexInsert.code, ProverX64V3Clmul.Field.Gf264F64GrowOne.code, ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code, ProverX64V3Clmul.Field.F64Inv.code, ProverX64V3Clmul.Field.Gf264Frobenius.code].zipIdx.map fun (F, i) ↦ placedP s!"c2:DlogPlaced.toClosurePlaced#{i}" F),
        placedP "c2:DlogPlaced.dlog" ProverX64V3Clmul.Execute.HintsBoundedDlog.code,
        placedP "c2:DlogPlaced.init" ProverX64V3Clmul.Execute.HintsGPowClosure0.code,
        .notChecked "c2:le" "free: T, and rt.budget",
        C601.segP s.id "rt" "c2:pre.SegWalkPre.rt.StackOk & c2:pre.SegWalkPre.rt.LiveApart & c2:pre.SegWalkPre.rt.forall & c2:pre.SegWalkPre.rt.GotSlots & c2:pre.SegWalkPre.rt.GotOffStack" "",
        .notChecked "c2:pre.SegWalkPre.rt.Inv" "free: rt.Inv, a free predicate",
        C601.segP s.id "df" "c2:pre.SegWalkPre.df" "",
        C601.segP s.id "align" "c2:pre.SegWalkPre.align" "",
        C601.segP s.id "stop" "c2:pre.SegWalkPre.stop" "the pc, the stream and the pops against the model's stop",
        RunE.openP "c2:pre.SegWalkPre.shared" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.objs" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.caps" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.fresh" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "rowsNew" "c2:pre.SegWalkPre.rowsNew" "",
        RunE.openP "c2:pre.SegWalkPre.live" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.disj" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "res" "c2:pre.SegWalkPre.res" "",
        RunE.openP "c2:pre.SegWalkPre.pageCount" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.page" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.cells" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.wOk" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.wGot" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.countsLe" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.countsRoom" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "stopOk" "c2:pre.SegWalkPre.stopOk" "the segment's blocks",
        RunE.openP "c2:pre.SegWalkPre.pos" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "objsMapped" "c2:pre.SegWalkPre.objsMapped" "",
        RunE.openP "c2:pre.SegWalkPre.countsLen" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.planWF" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.names" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "emptyCtrl" "c2:pre.SegWalkPre.emptyCtrl" "",
        RunE.openP "c2:pre.SegWalkPre.readsOk" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.gLive" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.pages" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.roOff" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "segConsts" "c2:pre.SegWalkPre.segConsts" "the segment's blocks and what K reads",
        C601.segP s.id "errConsts" "c2:pre.SegWalkPre.errConsts" "off TABLE",
        RunE.openP "c2:pre.SegWalkPre.keccakConsts" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.ownPaged" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.table" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.hints" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.pools" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.SegWalkPre.roApart" "the claim's own memory and its decoded objects: not read from the record",
        C601.segP s.id "jt" "c2:pre.SegWalkPre.jt" "",
        RunE.openP "c2:pre.SegWalkPre.sites" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.rt" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.stk" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.res" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.seg" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.run" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.lanes" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.own" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.cells" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.pgt" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.stop" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.shared" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.names" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.gtab" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.gblocks" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.consts" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.segConsts" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.jt" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.prog" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.sites" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.short" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkIn.frozen" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkModel.cache" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkModel.streams" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.WalkModel.stop" "the claim's own memory and its decoded objects: not read from the record",
        RunE.openP "c2:pre.Or" "the claim's own memory and its decoded objects: not read from the record"]] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
