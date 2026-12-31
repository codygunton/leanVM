module

public import ProverX64V3Clmul.Runtime.RealRun.BuildArgs

/-!
# `BuildPre` at a stop

`BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m`, the precondition of the witness build at directive 118 of `prove_execution`, checked part by part: `buildParts` has each part with a name, and
`BuildPre` follows from all of them and from the runtime's invariant, which is a model choice (`buildPre_of`, `BuildPreOf.lean`).

The ghosts: those of the pool (`Pool.lean`), `tb` the arriving thread's FS base, the arguments `buildArgsOf` with the bytes that they are read from as their inputs (`argFoot`), and `S` all of the
thread's stack below RSP (`buildStack`). `BuildAreas` has the regions, made once for a stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout (buildVtables fillRodata)
open ProverAsm.Model.Layout (LayoutRs)

@[expose] public section

/-- `S`: the mapped stack below RSP, but its lowest 8 bytes. -/
def buildStack (s : Stop) : Nat := (s.reg .rsp).toNat - s.thread.stackLo - 8

section
variable [Kraken.Labels]

/-- The tables that the fragment and its callees read. -/
def buildTabs : List (Label × List UInt8) :=
  buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables

/-- **The regions of `BuildPre`** at a stop. -/
structure BuildAreas where
  /-- The frame. -/
  frame : BitVec 64 × Nat
  /-- `IN_TASK`. -/
  inTask : BitVec 64 × Nat
  /-- What the build reads of its caller. -/
  reads : List (BitVec 64 × Nat)
  /-- The blocks that it frees. -/
  taken : List (BitVec 64 × Nat)
  /-- The trace's blocks. -/
  trace : List (BitVec 64 × Nat)
  /-- The layout's blocks. -/
  lay : List (BitVec 64 × Nat)
  /-- The vtables and the `tls_index`. -/
  vt : List (BitVec 64 × Nat)
  /-- The tables. -/
  tabs : List (BitVec 64 × Nat)
  /-- `TABLES`' buffers. -/
  powers : List (BitVec 64 × Nat)

def buildAreas (s : Stop) (L : LayoutRs) : BuildAreas where
  frame := (s.reg .rsp, 2888)
  inTask := (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)
  reads := buildReadsOf s
  taken := takenOf s
  trace := traceBlocksOf s (off s.execPtr 56)
  lay := layoutBlocksOf s s.layoutPtr L
  vt := vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  tabs := tableRegions buildTabs
  powers := gPowBlocksOf s

def rcRange : BitVec 64 × Nat := (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)
def powersConstRange : BitVec 64 × Nat := (addrOf gPowersConst, 16)
def powTablesRange : BitVec 64 × Nat := (addrOf gPowTablesLabel, 56)

/-- `rod`: the read-only constants. -/
def BuildAreas.rod (A : BuildAreas) : List (BitVec 64 × Nat) := A.tabs ++ [rcRange, powersConstRange]
/-- `rs`: what is off the frame and the scratches. -/
def BuildAreas.rs (A : BuildAreas) : List (BitVec 64 × Nat) := A.reads ++ [A.inTask] ++ A.taken ++ A.trace ++ (A.vt ++ A.rod)
/-- `rw`: what is pairwise apart. -/
def BuildAreas.rw (A : BuildAreas) : List (BitVec 64 × Nat) := A.reads ++ [A.inTask] ++ A.taken ++ A.trace ++ (A.vt ++ [rcRange])
/-- `ro`: the read-only data, `TABLES` and the panic counter. -/
def BuildAreas.ro (A : BuildAreas) : List (BitVec 64 × Nat) := A.tabs ++ A.vt ++ [rcRange, powersConstRange, (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), powTablesRange]
/-- `rd`: `ro` but the counter. -/
def BuildAreas.rd (A : BuildAreas) : List (BitVec 64 × Nat) := A.tabs ++ A.vt ++ [rcRange, powersConstRange, powTablesRange]
/-- The arguments' bytes but the layout's 208, which are in the frame. -/
def BuildAreas.foot (A : BuildAreas) : List (BitVec 64 × Nat) := A.reads ++ (A.taken ++ A.trace) ++ A.lay
/-- `proveBuildLoc.frame`: the frame's bytes that the fragment writes. -/
def frameParts (s : Stop) : List (BitVec 64 × Nat) := [(0, 472), (480, 2408)].map fun r ↦ (off (s.reg .rsp) r.1, r.2)
/-- The fragment's own regions in `FragmentFrame`. -/
def BuildAreas.shared (s : Stop) (A : BuildAreas) : List (BitVec 64 × Nat) :=
  frameParts s ++ A.taken ++ [A.inTask] ++ A.reads ++ A.trace ++ (A.vt ++ A.rod) ++ [powTablesRange]

/-- The pool's memory and its threads' (`PoolLate`). -/
def poolLateRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := poolRanges s ++ if 2 ≤ s.threadCount then lateRanges R s else []

/-- `VtableSlotAt`. -/
def vtableSlotB (s : Stop) (vt : Label) (o : Nat) (f : Label) : Bool :=
  wordAtB s (addrOf vt + BitVec.ofNat 64 o) 8 (Kraken.label! f).toBitVec.toNat && noWrapB (addrOf vt) (o + 8)

/-- `TableVtablesAt`. -/
def tableVtablesB (s : Stop) : Bool :=
  tableVtables.all fun v ↦ vtableSlotB s v.vtable tableNCommitted v.nCommitted && vtableSlotB s v.vtable tablePadding v.padding && vtableSlotB s v.vtable tableFill v.fill

/-- The `n` words from `a` are `x, x h, x h², …`. -/
def powersB (s : Stop) (h : K) : Nat → K → BitVec 64 → Bool
  | 0, _, _ => true
  | n + 1, x, a => bytesB s a x.toBytes && powersB s h n (x * h) (a + 8#64)

/-- `GPowTablesAt`, for a `TABLES` that is built. -/
def gPowTablesB (R : Rec) (s : Stop) : Bool :=
  let a := addrOf gPowTablesLabel; let L := (s.σP R).live
  offOwnB R s powTablesRange && mappedAtB s a 56 && noWrapB a 56 && decide (a.toNat % 8 = 0) && wordAtB s (a + 48#64) 4 0 &&
    (List.range 2).all fun k ↦
      let v := off a (24 * k); let cap := usizeOf s v; let b := vecPtr s v
      mappedAtB s v 24 && decide (usizeOf s (off v 16) = 2 ^ 16) && decide (2 ^ 16 ≤ cap) && L.contains (b, 8 * cap) && noWrapB b (8 * 2 ^ 16) &&
        powersB s (g ^ 2 ^ (16 * k)) (2 ^ 16) 1 b

/-- `FragmentFrame`. -/
def fragmentFrameB (R : Rec) (s : Stop) (S size : Nat) (rs ro : List (BitVec 64 × Nat)) : Bool :=
  let f := (s.reg .rsp - 8#64, size + 8); let scr := s.scratches.regions s.threadCount
  decide (8 ≤ (s.reg .rsp).toNat) && noWrapB (s.reg .rsp) size && mappedAtB s (s.reg .rsp) size && offOwnB R s f && regionsApartB [f] scr &&
    sharedApartB R s S (f :: rs) ro && gotApartB f.1 f.2 && offStackB s S scr && (s.σP R).live.all fun b ↦ apartB b.1 b.2 f.1 f.2

/-- **The parts of `BuildPre`**, each with its name, in the order of the text. A part is a function, so that a premise computes only the parts that it takes. -/
def buildParts (R : Rec) (s : Stop) (S : Nat) (L : LayoutRs) (A : BuildAreas) : List (String × (Unit → Bool)) :=
  let F := A.foot; let live := (s.σP R).live; let late := poolLateRanges R s; let scr := s.scratches.regions s.threadCount
  [("df, rsp", fun _ ↦ dfB s && decide ((s.reg .rsp).toNat % 16 = 0)),
    ("FragmentFrame", fun _ ↦ fragmentFrameB R s S 2888 (A.shared s) (tlsIndexRegions [addrOf inTaskTlsIndexLabel])),
    ("RtPre", fun _ ↦ rtPreB R s S),
    ("PoolReady", fun _ ↦ poolReadyB R s),
    ("liveIn", fun _ ↦ decide (usizeOf s (off (s.reg .rsp) 112) = usizeOf s (off (s.reg .r12) 16))),
    ("tls_index", fun _ ↦ mappedAtB s (addrOf inTaskTlsIndexLabel) 16 && wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0),
    ("IN_TASK", fun _ ↦ wordAtB s A.inTask.1 1 0),
    ("ExecAt", fun _ ↦ execAtB s s.execPtr),
    ("ProgAt", fun _ ↦ progAtB s (s.reg .r12)),
    ("BlocksAt", fun _ ↦ blocksAtB s (s.reg .rbx)),
    ("LayoutAt", fun _ ↦ layoutAtB s s.layoutPtr L),
    ("inputs: not owned", fun _ ↦ F.all (offOwnB R s) && offOwnB R s (s.layoutPtr, 208)),
    ("inputs: off the stack", fun _ ↦ offStackB s S F && offStackB s S [(s.layoutPtr, 208)]),
    ("inputs: off the frame", fun _ ↦ regionsApartB F [A.frame]),
    ("inputs: off the pool", fun _ ↦ regionsApartB ((s.layoutPtr, 208) :: F) late),
    ("inputs: off the scratches", fun _ ↦ regionsApartB ((s.layoutPtr, 208) :: F) scr),
    ("inputs: GotApart", fun _ ↦ regionsApartB ((s.layoutPtr, 208) :: F) runtimeGotRanges),
    ("inputs: off the read-only data and IN_TASK", fun _ ↦ regionsApartB ((s.layoutPtr, 208) :: F) (A.ro ++ [A.inTask])),
    ("the blocks are live", fun _ ↦ (A.taken ++ A.trace).all live.contains),
    ("RegionsRo", fun _ ↦ regionsRoB R s S A.rw (A.tabs ++ [powersConstRange])),
    ("the frame is off rs", fun _ ↦ regionsApartB [A.frame] A.rs),
    ("ScratchPre", fun _ ↦ scratchPreB s (A.rs ++ [powTablesRange] ++ A.powers)),
    ("TablesAt", fun _ ↦ tablesAtB s S (buildTabs ++ ProverAsm.Statement.Keccak.keccakFTables)),
    ("RcAt", fun _ ↦ rcAtB s),
    ("gPowersConst", fun _ ↦ wordAtB s (addrOf gPowersConst) 16 gPowersConstWord && decide ((addrOf gPowersConst).toNat % 16 = 0)),
    ("VtablesAt", fun _ ↦ vtablesAtB s buildJobVtables && tableVtablesB s && vtablesAtB s tableFillVtables && vtableSlotB s gPowInitVtableLabel 32 gPowInitLabel),
    ("GPowTablesAt, built", fun _ ↦ gPowTablesB R s),
    ("TABLES is off the stack", fun _ ↦ offStackRangeB s S powTablesRange.1 56),
    ("TABLES is off rs and the frame", fun _ ↦ regionsApartB [powTablesRange] (A.frame :: A.rs)),
    ("PanicFree", fun _ ↦ panicFreeB s S (A.rd ++ scr)),
    ("RodataSafe", fun _ ↦ rodataSafeB R s A.ro),
    ("the layout's placements, KECCAK's height", fun _ ↦ lanesNoneB L),
    ("gPowBlocks are off the stack", fun _ ↦ A.powers.all fun b ↦ offStackRangeB s S b.1 b.2),
    ("gPowBlocks are off rs, the frame and TABLES", fun _ ↦ regionsApartB A.powers (A.frame :: (A.rs ++ [powTablesRange]))),
    ("GotApart TABLES", fun _ ↦ gotApartB powTablesRange.1 56),
    ("ShiftsFit", fun _ ↦ shiftsFitB L),
    ("TableVars", fun _ ↦ tableVarsB L),
    ("CarveOk", fun _ ↦ carveOkB L),
    ("BytecodeWindowFits", fun _ ↦ windowFitsB s L),
    ("CountsBelowSpan", fun _ ↦ countsBelowB s),
    ("BytecodeCountsBelow", fun _ ↦ bytecodeBelowB s),
    ("FillRodataPlaced", fun _ ↦ regionsApartB fillRodata [powTablesRange]),
    ("RowsFitTaus", fun _ ↦ rowsFitB s L),
    ("BlocksOffPool", fun _ ↦ regionsApartB (A.powers ++ A.trace) late),
    ("the placements' block", fun _ ↦ A.lay.contains (vecPtr s (off s.layoutPtr 72), 24 * usizeOf s (off s.layoutPtr 72)) && A.lay.all fun b ↦ mappedAtB s b.1 b.2 && noWrapB b.1 b.2),
    ("LayoutOff", fun _ ↦ regionsApartB A.lay A.taken),
    ("HoleUnmapped", fun _ ↦ fits s.dataRegions && holeB s)]

/-- **`BuildPre`**, but the runtime's invariant (`buildPre_of`). -/
def buildPreB (R : Rec) (s : Stop) (S : Nat) (L : LayoutRs) : Bool := (buildParts R s S L (buildAreas s L)).all (·.2 ())

/-- The ghosts' values. -/
def buildText (R : Rec) (s : Stop) (L : LayoutRs) (A : BuildAreas) : String :=
  let e := s.execPtr
  s!"S = {buildStack s}, a: {usizeOf s (off e 16)} pages of {usizeOf s (off e 24)} cells, rows {(tableRowsAt (off e 56)).map fun t ↦ usizeOf s (off t.1 24)}, {usizeOf s (off (s.reg .r12) 16)} instructions, \
    {usizeOf s (off (s.reg .rbx) 16)} blocks, counts {usizeOf s (off e 272)}, memUsed {usizeOf s (off e 288)}, mu {L.shape.mu}, taus {L.taus.toList}; its inputs: argFoot, {A.foot.length + 1} regions; {s.poolText R}"

end

/-- **The parts of `BuildPre` that `sel` takes**, at the stop `id` as `view` shows it: the text of a failure names the parts. -/
def buildPartsPremise (key id : String) (sel : String → Bool) (view : Stop → Stop := fun s ↦ s) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let s := view s
      match layoutOf s s.layoutPtr with
      | none => (.fails s!"no Layout at {s.layoutPtr.toNat}", "")
      | some L =>
        let A := buildAreas s L; let g := buildText c.rcd s L A
        if decide (2 ≤ s.threadCount) && !s.startedB then (.notChecked "a worker has not started: its record is not known", g)
        else match (buildParts c.rcd s (buildStack s) L A).filter fun p ↦ sel p.1 && !p.2 () with
          | [] => (.holds, g)
          | bad => (.fails (", ".intercalate (bad.map (·.1))) , g) }

/-- **The premise `BuildPre`** at the stop `id`. -/
def buildPremise (key id : String) (view : Stop → Stop := fun s ↦ s) : Premise := buildPartsPremise key id (fun _ ↦ true) view

end

end ProverX64V3Clmul.Runtime.RealRun
