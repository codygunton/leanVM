module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit

/-!
# Wave 3, C7.03 to C7.07 on a record: the build's segments on main's states

The rows of `drafts/targets/C7.03.lean` to `C7.07.lean` as re-targeted to main's definitions (`drafts/targets/RETARGET-C7.md`), one definition each,
with the premises of their statements by key (`run.py premises CONSTANT`; the drafts compile by `run.py draft`).

Each statement has `BuildPre` at the build's start (directive 118 of `prove_execution`, stop `build`) and the state at a cut of a later segment on the
same thread: `c339` (`AtB … (PF …)`), `c1038` (`AtB … (PE …)`), `c1552` (`AtT … (PSk …)`) or the fill call's cut `cPd t` at 2076 (`AtT … (PS4 … (RowS …))`,
the arrival `t + 1`). What a run shows of the cut: the place. The ghosts `g` and the segment's facts are not recorded, so the cut's other clauses are not
checked. The rows of the fills check the conclusion's place at the callee's entry too (`+ [conclusion]`: the return address is 2113).

The variables, and how each is read from the record:

- `rt`, `S`, `Sf`, `T`, `pool`, `wp`, `cell`, `tb`, `sc`: the model's runtime, stacks and pool: chosen (the pool's words are read where a check says;
  `tb` is the thread's `sc.tbs 0`).
- `k`: where the code is placed on the record's host (`placeOf`).
- `σ`: `Stop.σ` at `build`, chosen from the stop's traced blocks.
- `a`, `g`, `Q`: ghosts, not read: no check names their words.
- `m₀`: the state at `build`; `st`: the state at the cut's stop.
- `t`: the table of the arrival at 2076 (the loop's counter): 0 XOR, 1 MUL, 2 SET, 3 DEREF, 4 JUMP, 5 KECCAK.

What the theorems claim besides (not premises; the states are not checked): a segment's end state or a stop (`D2.EndAt`, `JoinedAt` with the
`KECCAK` inputs' words), or the fill's call with `WarmCall` (`TableFill.Entry`, the return to 2113 with `FillReturn`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

namespace W3C7R

/-- `BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀` at the stop `stop`, by its keys (`BuildPre.*`). -/
def buildPreK (stop : String) : List Premise := [
  atStop stop "BuildPre.df" dfB fun _ ↦ "df is set",
  atStop stop "BuildPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 0)) fun s ↦ s!"rsp = {s.reg .rsp}",
  .notChecked "BuildPre.FragmentFrame" "needs fragmentFrameB: FragmentFrame σ pool wp cell T sc S frameBytes (the frame, the taken blocks, the reads) m₀ (the tls_index regions)",
  rtPrePremise "BuildPre.RtPre" stop 2048,
  poolReadyPremise "BuildPre.PoolReady" stop,
  .notChecked "BuildPre.liveIn" "needs liveInB: proveBuildLoc.liveIn m₀ (the build's live registers and slots)",
  onIndex "BuildPre.Mapped" stop inTaskTlsIndexLabel fun h s ↦ letI : Host := h;
    mappedAtB s (addrOf inTaskTlsIndexLabel) 16,
  onIndex "BuildPre.WordAt" stop inTaskTlsIndexLabel fun h s ↦ letI : Host := h;
    wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0,
  atHost stop "BuildPre.WordAt#2" (fun h s ↦ letI : Host := h; wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)
    (fun _ s ↦ s!"tb = {s.tbs 0}") "tb := sc.tbs 0",
  .notChecked "BuildPre.At" "needs buildArgsAtB: a.At proveBuildLoc m₀ m₀.dmem (the execution, the program, the steps, the layout)",
  .notChecked "BuildPre.forall" "a contract over all states: the arguments are read from their bytes alone",
  .notChecked "BuildPre.forall#2" "needs notOwnedB, offStackRangeB, gotApartB per input byte (a.inputs: the arguments' regions, not read)",
  .notChecked "BuildPre.forall#3" "needs liveBlocksB on a.taken ++ traceBlocks (a's blocks, not read)",
  .notChecked "BuildPre.RegionsRo" "needs regionsRoB on the build's regions (a's blocks, not read)",
  .notChecked "BuildPre.RegionsApart" "needs regionsApartB on the build's regions (a's blocks, not read)",
  .notChecked "BuildPre.ScratchPre" "needs scratchPreB on the build's regions (a's blocks, not read)",
  .notChecked "BuildPre.TablesAt" "needs tablesAtB with the build's tables (buildTables … keccakFTables)",
  .notChecked "BuildPre.RcAt" "needs rcAtB at the build's start",
  .notChecked "BuildPre.WordAt#3" "needs wordAtB at the host's gPowersConst (gPowersConstWord)",
  .notChecked "BuildPre.eq_hMod#2" "needs the host's gPowersConst: aligned to 16",
  .notChecked "BuildPre.VtablesAt" "needs vtablesAtB buildJobVtables",
  .notChecked "BuildPre.TableVtablesAt" "needs tableVtablesAtB",
  atHost stop "BuildPre.VtablesAt#2" (fun h s ↦ letI : Host := h; vtablesAtB s ProverAsm.Statement.Build.X64.tableFillVtables) fun _ _ ↦ "tableFillVtables",
  .notChecked "BuildPre.GPowInitVtableAt" "needs gPowInitVtableAtB",
  .notChecked "BuildPre.GPowTablesAt" "needs gPowTablesAtB (TABLES and its buffers)",
  .notChecked "BuildPre.OffStack" "needs offStackB at the host's gPowTablesLabel",
  .notChecked "BuildPre.RegionsApart#2" "needs regionsApartB: TABLES apart from the frame and the build's regions",
  .notChecked "BuildPre.PanicFree" "needs panicFreeB on the build's read-only data and the scratches",
  .notChecked "BuildPre.RodataSafe" "needs rodataSafeB on the build's read-only data",
  .notChecked "BuildPre.length" "needs layoutAtB: a.layout.placements.length = nColumnsRs (a's layout, not read)",
  .notChecked "BuildPre.forall#4" "needs layoutAtB: columns 91 to 115 unplaced (a's layout, not read)",
  .notChecked "BuildPre.forall#5" "needs offStackB on gPowBlocks",
  .notChecked "BuildPre.RegionsApart#3" "needs regionsApartB: gPowBlocks apart from the frame, the build's regions and TABLES",
  .notChecked "BuildPre.GotApart" "needs gotApartB at the host's gPowTablesLabel",
  .notChecked "BuildPre.ShiftsFit" "needs layoutAtB: ShiftsFit a.layout (a's layout, not read)",
  .notChecked "BuildPre.TableVars" "needs layoutAtB: TableVars a.layout (a's layout, not read)",
  .notChecked "BuildPre.CarveOk" "needs layoutAtB: CarveOk a.layout (a's layout, not read)",
  .notChecked "BuildPre.BytecodeWindowFits" "needs buildArgsAtB: BytecodeWindowFits a (a not read)",
  .notChecked "BuildPre.CountsBelowSpan" "needs buildArgsAtB: CountsBelowSpan a (a not read)",
  .notChecked "BuildPre.BytecodeCountsBelow" "needs buildArgsAtB: BytecodeCountsBelow a (a not read)",
  .notChecked "BuildPre.FillRodataPlaced" "a fact of the placed image: needs tablesAtB on the fills' tables",
  .notChecked "BuildPre.RowsFitTaus" "needs buildArgsAtB: RowsFitTaus a (a not read)",
  .notChecked "BuildPre.BlocksOffPool" "needs blocksOffPoolB on gPowBlocks",
  .notChecked "BuildPre.BlocksOffPool#2" "needs blocksOffPoolB on the trace's blocks (a not read)",
  .notChecked "BuildPre.Mapped#2" "needs mappedAtB at the layout's placements' buffer (vecBlock)",
  .notChecked "BuildPre.NoWrap" "needs noWrapB at the layout's placements' buffer (vecBlock)",
  .notChecked "BuildPre.forall#6" "needs the inputs' regions (a not read): the placements' buffer is inputs off the frame",
  .notChecked "BuildPre.le" "needs layoutAtB: keccakMinStepsLog ≤ taus[KECCAK] (a's layout, not read)",
  .notChecked "BuildPre.TablesBuilt" "needs tablesBuiltB (TABLES' Once complete)",
  .notChecked "BuildPre.LayoutOff" "needs layoutOffB (a's layout, not read)",
  keyed (holeP stop "") "BuildPre.HoleUnmapped"]

/-- A cut `At2 k m₀ 8 Out H A P g st rel` under the key `K` at the stop `stop`, the arrival at directive `d`: the place by the stop, the rest needs
the cut's ghosts `g`, which the record does not have. -/
def cutK (K stop : String) (d : Nat) : List Premise := [
  atHost stop s!"{K}.pc" (fun h s ↦ letI : Host := h; match @placeOf h proveCode with
      | some k => decide (s.pc = (Host.addrOf (k + d)).toBitVec.toNat) | none => false)
    (fun _ s ↦ s!"pc = {s.pc}") s!"k := placeOf prove_execution, i := {d}",
  .notChecked s!"{K}.fixed" "needs the cut's ghosts g (the start's RSP and arguments), not recorded",
  .notChecked s!"{K}.wf" "needs the cut's ghosts g: its regions well formed",
  .notChecked s!"{K}.m" "needs the cut's ghosts g: the registers and words of the cut",
  .notChecked s!"{K}.kept" "a relation of two states (m₀ at build, st at the cut): data memory kept but the runtime's",
  .notChecked s!"{K}.frame" "a relation of two states: memory changed only in the cut's dirty ranges or the outer memory",
  .notChecked s!"{K}.outer" "needs the cut's ghosts g: its regions",
  .notChecked s!"{K}.born" "needs the cut's ghosts g: its born regions",
  .notChecked s!"{K}.p" "needs the cut's ghosts g and the segment's model (buffers, windows, the runtime along the fragment)"]

/-- The stops of a fill row for the tables `ts`: the build's start, then for each `t` the cut `cPd t` (2076, the arrival `t + 1`) and the callee's
entry. -/
def fillStopsR (ts : List Nat) : List StopReq :=
  atD "build" proveCode 118 :: ts.flatMap fun t ↦ [
    afterDn s!"pd{t}" proveCode 2076 "build" (t + 1),
    { id := s!"entry{t}", sym := some (fillSym t), after := some s!"pd{t}", sameThread := true }]

/-- A fill row (C7.05 to C7.07): `t` the first of `ts` for the keys, the others' places as `+` checks; the conclusion's return address at each entry. -/
def fillRowR (id thm : String) (ts : List Nat) (tkeys : List Premise) : Row where
  id := id
  thm := thm
  work := [id]
  stops := fillStopsR ts
  premises := [placedPremise "Placed" proveCode, codeAt (symOf proveCode) "build",
    .notChecked "le" "the model's stacks: chosen (Sf + 8 ≤ S)"] ++ tkeys ++ buildPreK "build" ++
    cutK "AtT" s!"pd{ts.headD 0}" 2076 ++
    (ts.drop 1).map (fun t ↦ atHost s!"pd{t}" s!"+ t = {t}: the cut cPd {t} at 2076" (fun h s ↦ letI : Host := h; match @placeOf h proveCode with
      | some k => decide (s.pc = (Host.addrOf (k + 2076)).toBitVec.toNat) | none => false) fun _ s ↦ s!"pc = {s.pc}") ++
    ts.map fun t ↦ retIsAt s!"entry{t}" s!"+ [conclusion] t = {t}, WarmCall" proveCode 2113

end W3C7R

open W3C7R

/-- **C7.03, carve and pad** (`CarveAndPad`): `BuildPre` at 118, the cut `c1038` (`AtB … (PE …)`), the first arrival after it. -/
def w3C703 : Row := Row.gid {
  id := "C7.03"
  thm := "DeploymentDraft.C7_03.CarveAndPad"
  work := ["C7.03"]
  stops := [atD "build" proveCode 118, afterD "pad" proveCode 1038 "build"]
  premises := [placedPremise "Placed" proveCode, codeAt (symOf proveCode) "build",
    .notChecked "le" "the model's stack: chosen (8 ≤ S)"] ++ buildPreK "build" ++ cutK "AtB" "pad" 1038 }

/-- **C7.03, the allocated windows** (`AllocatedWindows`): `BuildPre` at 118, the cut `c339` (`AtB … (PF …)`). -/
def w3C703Windows : Row := Row.gid {
  id := "C7.03:windows"
  thm := "DeploymentDraft.C7_03.AllocatedWindows"
  work := ["C7.03"]
  stops := [atD "build" proveCode 118, afterD "split" proveCode 339 "build"]
  premises := [placedPremise "Placed" proveCode, codeAt (symOf proveCode) "build"] ++ buildPreK "build" ++ cutK "AtB" "split" 339 }

/-- **C7.04, the state's prefix** (`StatePrefixReturn`): `BuildPre` at 118, the cut `c1552` (`AtT … (PSk …)`, D2's end). -/
def w3C704 : Row := Row.gid {
  id := "C7.04"
  thm := "DeploymentDraft.C7_04.StatePrefixReturn"
  work := ["C7.04"]
  stops := [atD "build" proveCode 118, afterD "carved" proveCode 1552 "build"]
  premises := [placedPremise "Placed" proveCode, codeAt (symOf proveCode) "build"] ++ buildPreK "build" ++ cutK "AtT" "carved" 1552 }

/-- **C7.05, the ARITH fills** (`ArithFillAtBuildCall`), `t = 0` (XOR) by key, `t = 1` (MUL) by place. -/
def w3C705 : Row := Row.gid (fillRowR "C7.05" "DeploymentDraft.C7_05.ArithFillAtBuildCall" [0, 1]
  [.notChecked "lt" "t is the table of the arrival at 2076: the rows take t = 0 and t = 1 (t < 2)"])

/-- **C7.06, SET, DEREF, JUMP** (`SetDerefJumpAtBuildCall`), `t = 2` by key, `t = 3, 4` by place. -/
def w3C706 : Row := Row.gid (fillRowR "C7.06" "DeploymentDraft.C7_06.SetDerefJumpAtBuildCall" [2, 3, 4]
  [.notChecked "le#2 & le#3" "t is the table of the arrival at 2076: the rows take t = 2, 3, 4 (2 ≤ t ≤ 4)"])

/-- **C7.07, KECCAK** (`KeccakFillAtBuildCall`), `t = 5`. -/
def w3C707 : Row := Row.gid (fillRowR "C7.07" "DeploymentDraft.C7_07.KeccakFillAtBuildCall" [5] [])

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
