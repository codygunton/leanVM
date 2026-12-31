module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# Wave 3, C7 on a record: the layout, the build and the views (`drafts/targets/C7.01.lean` to `C7.09.lean`)

No Target file of C7 is on main, so each row is checked against its draft text (`DeploymentDraft.C7_0x`, and `StackSizeAgrees` of
`C11.beyond.lean`). Rows (the `thm` field names the text):

| row | text | stops |
|---|---|---|
| `C7.01` | `LayoutBody` | `layout_of`'s entry |
| `C7.01:accepted` | `AcceptedWitnessExists` | `prove_execution` 69 (the layout's call), 118 (the build's start) |
| `C7.01:stackLog` | `StackSizeAgrees` (`C11.beyond.lean`) | none: every premise is of the model, no state |
| `C7.02` | `FirstPowers` | 118 |
| `C7.02:inputs` | `BuildInputs` | 69, 118 |
| `C7.03` | `CarveAndPad` | 118 |
| `C7.03:windows` | `AllocatedWindows` | 118, 339 |
| `C7.04` | `StatePrefixReturn` | 118, 1552 |
| `C7.05` | `ArithFillAtBuildCall` | 118, the call at 2112 (arrivals 1, 2) |
| `C7.06` | `SetDerefJumpAtBuildCall` | 118, the call at 2112 (arrivals 3 to 5) |
| `C7.07` | `KeccakFillAtBuildCall` | 118, the call at 2112 (arrival 6) |
| `C7.09` | `ViewHandoff` | 3748 |

`ViewsAt` (C7.09) is a definition, not a statement: no row. C7.08 is not in this wave's list.

**Stops.** All but C7.01's body are fragments of `prove_execution` (`CpuProveExecution`). `build` is directive 118: the build's start
`m₀`, `BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀` (`buildPre`: every conjunct). The fills' loop calls the table's `fill`
once for each table `[XOR, MUL, SET, DEREF, JUMP, KECCAK]` at directive 2112; the `t`-th table is the arrival `t + 1` after `build`
(the model's choice: the loop's order is `tableVtables`'). The ids are the recorder's (`Row.gid`: `SYM@K`, `:N`, `=`, `<AFTER`).

**Ghosts** (decoded or chosen). `k`: the directive where the code is placed on the record's host. `tb`: `fs_base` of the arriving thread.
`σ`: `Stop.σ` (from the traced blocks). `T pool wp cell sc`: `TOPOLOGY`'s and `POOL`'s words, the threads' `fs_base` and `SCRATCH`'s lines
(`poolReady`, to come). `a : BuildArgs`: read through `proveBuildLoc` at the build's state. `rt S Sf budget`: the model's runtime and stacks,
chosen (marked `model`). `t`: the table of the arrival. `g`, `M`: the S4 cut's and the executed model's ghosts.

**CONTRACTS per row** (premises over all states or states of two stops that no run decides, listed as `contract`):
- C7.01 `LayoutBody`: none in the premises (`LayoutOfSpec rt budget` is the conclusion; its precondition is `LayoutOfPre`, every conjunct).
- C7.01:accepted, C7.02:inputs: `LayoutOfFragOk rt S σ proveLayoutOfLoc m m'`, a relation of the states at 69 and 118 (`needs`).
- C7.03 to C7.07: the clauses of `BuildPre` that quantify over all memories agreeing on the inputs (stability); `Link4 a M`, `X4 a M g st.data`,
  `At2 ... (cPd t) (PPd ...)` (the S4 cuts' relations).
- C7.09: none.

**Checks missing** (`needs`): `buildArgsAtB`, `execAtB`, `progAtB`, `blocksAtB`, `fragmentFrameB`, `poolReadyB`, `tlsIndexB`, `regionsRoB`, `scratchPreB`,
`gPowTablesAtB`, `vtablesAtB`, `carveOkB`, `shiftsFitB`, `tableVarsB`, `bytecodeWindowFitsB`, `countsBelowSpanB`, `rowsFitTausB`, `blocksOffPoolB`,
`coldAtB`, `link4B`, `x4B`, `at2B`, `tableFillPreB`, `layoutOfFragOkB`, `layoutOfAtB`, `ksAtB`, `layoutAtB`, `vecKAtB`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64

@[expose] public section

/-- A list of premises that all need a check: `(the conjunct, the check)`. -/
def needsAll (pre : String) (xs : List (String × String)) : List Premise :=
  xs.map fun (t, c) ↦ needs s!"{pre}: {t}" c

/-- The `n` bytes above RSP from `off` are mapped. -/
def frameRangeAt (stop pre : String) (off n : Nat) : Premise :=
  onStop stop s!"{pre}: Mapped m.dmem (frameAt m {off}) {n}" ["rsp"] fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 off) n

/-- The recorder's ids for a row's local stop ids (`FORMAT.md`): `SYM@K`, then `:N` (an arrival other than the first), `=` (the same
thread as `AFTER`), then `<AFTER`; the premises' stops are renamed. -/
def Row.gid (r : Row) : Row :=
  let step := fun (acc : List StopReq × List (String × String)) (q : StopReq) ↦
    let base := match q.sym, q.directive with
      | some s, some d => s!"{s}@{d}"
      | some s, none => s
      | none, _ => q.id
    let after := q.after.map fun a ↦ (acc.2.lookup a).getD a
    let g := base ++ (if q.nth != 1 then s!":{q.nth}" else "") ++ (if q.after.isSome && q.sameThread then "=" else "") ++
      (match after with | some a => "<" ++ a | none => "")
    ({ q with id := g, after } :: acc.1, (q.id, g) :: acc.2)
  let (rev, ids) := r.stops.foldl step ([], [])
  { r with stops := rev.reverse, premises := r.premises.map (Premise.rename fun x ↦ (ids.lookup x).getD x) }

/-- The `n`-th arrival at directive `d` of `F` after the stop `prev`, on its thread. -/
def afterDn (id : String) (F : List Directive) (d : Nat) (prev : String) (n : Nat) : StopReq :=
  { afterD id F d prev with nth := n }

/-- The index of the label `l` in `F` (the directive that the recorder counts). -/
def labelIdx (F : List Directive) (l : String) : Nat := (F.findIdx? (· == .label l)).getD F.length

/-- `prove_execution`'s code. -/
abbrev proveCode : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- The `fill` function of the table `t` of `[XOR, MUL, SET, DEREF, JUMP, KECCAK]`. -/
def fillSym (t : Nat) : String :=
  match ProverAsm.Statement.Build.X64.tableVtables[t]? with
  | some v => v.fill
  | none => ""

/-- `HoleUnmapped m.dmem`: no byte of `2^62 .. 2^63` is mapped (`holeB`, State.lean). -/
def holeP (stop pre : String) : Premise :=
  onStop stop s!"{pre}: HoleUnmapped m.dmem" [] holeB

/-- `BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m` at the stop `stop`, conjunct by conjunct (`Contract/Layout/Build.lean`). -/
def buildPre (stop pre : String) : List Premise := [
  dfAt stop pre,
  rspModAt stop pre 16 0,
  needs s!"{pre}: FragmentFrame σ pool wp cell T sc S loc.frameBytes (the frame, the taken blocks, the reads) m (the tls_index regions)" "fragmentFrameB",
  rtPreAt stop pre,
  poolReady stop pre,
  needs s!"{pre}: loc.liveIn m (the live registers and slots of the build's start)" "liveInB (proveBuildLoc.liveIn)",
  needs s!"{pre}: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16" "tlsIndexB",
  needs s!"{pre}: WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8) 8 0" "tlsIndexB",
  needs s!"{pre}: WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0" "wordAtB at fs_base + dtpoff(IN_TASK)",
  needs s!"{pre}: a.At loc m m.dmem (the execution, the program, the steps, the layout)" "buildArgsAtB (execAtB, progAtB, blocksAtB, layout words)",
  contract s!"{pre}: ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At loc m d (the arguments are read from their bytes alone)",
  needs s!"{pre}: ∀ p, a.inputs p → ¬ σ.own p, off the stack, apart from the frame's non-layout bytes, ¬ PoolLate, ¬ scratch, GotApart, off ro, ≠ IN_TASK"
    "notOwnedB, offStackRangeB, gotApartB per input byte (a.inputs: the argument's regions)",
  needs s!"{pre}: ∀ b ∈ a.taken ++ tbs, b ∈ σ.live" "liveBlocksB (stop.live)",
  needs s!"{pre}: RegionsRo σ m S rw rot" "regionsRoB",
  needs s!"{pre}: RegionsApart [(rsp, loc.frameBytes)] rs" "regionsApartB (Check.lean) on the decoded regions",
  needs s!"{pre}: ScratchPre T sc (rs ++ [(gPowTablesLabel, 56)] ++ gPowBlocks m.dmem)" "scratchPreB",
  needs s!"{pre}: TablesAt m S (ts ++ keccakFTables), RcAt m.dmem" "tablesAtB (Kinds.lean) with the host's ts; rcAtB",
  needs s!"{pre}: WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord, aligned to 16" "wordAtB at the host's gPowersConst",
  needs s!"{pre}: VtablesAt m.dmem buildJobVtables, TableVtablesAt m.dmem, VtablesAt m.dmem tableFillVtables, GPowInitVtableAt m.dmem" "vtablesAtB",
  needs s!"{pre}: GPowTablesAt σ m.dmem, OffStack m S (addrOf gPowTablesLabel) 56" "gPowTablesAtB, offStackB",
  needs s!"{pre}: RegionsApart [(gPowTablesLabel, 56)] ((rsp, frameBytes) :: rs)" "regionsApartB",
  needs s!"{pre}: PanicFree S (rd ++ sc.regions T) m" "panicFreeB",
  needs s!"{pre}: RodataSafe σ pool wp T m.dmem ro" "rodataSafeB",
  needs s!"{pre}: a.layout.placements.length = nColumnsRs, columns 91..115 unplaced" "buildArgsAtB (the layout's words)",
  needs s!"{pre}: ∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2; RegionsApart (gPowBlocks) (frame :: rs ++ gPowTables)" "offStackB, regionsApartB",
  needs s!"{pre}: GotApart (addrOf gPowTablesLabel) 56" "gotApartB at the host's label",
  needs s!"{pre}: ShiftsFit a.layout, TableVars a.layout, CarveOk a.layout" "shiftsFitB, tableVarsB, carveOkB (the layout's placements)",
  needs s!"{pre}: BytecodeWindowFits a, CountsBelowSpan a, BytecodeCountsBelow a, RowsFitTaus a" "bytecodeWindowFitsB, countsBelowSpanB, rowsFitTausB",
  needs s!"{pre}: FillRodataPlaced" "tablesAtB on the fill's tables",
  needs s!"{pre}: BlocksOffPool σ pool wp T sc.tbs m.dmem (gPowBlocks m.dmem), BlocksOffPool … tbs" "blocksOffPoolB",
  needs s!"{pre}: Mapped m.dmem pb.1 pb.2, NoWrap pb.1 pb.2, pb's bytes are inputs and off the frame (pb: the layout's placements' vector)" "mappedAtB, noWrapB at the layout's placements' buffer (vecBlock)"]

/-- `LayoutOfPre rt S σ logBc logMem rows m` at `stop` (`Contract/Bus/Callees.lean`): every conjunct. -/
def layoutOfPre (stop pre : String) : List Premise := [
  rtPreAt stop pre,
  mappedAt stop pre "rdi" 208,
  regLt stop s!"{pre}: logBc = rsi ≤ 31" "rsi" 32,
  regLt stop s!"{pre}: logMem = rdx ≤ 32" "rdx" 33,
  onStop stop s!"{pre}: Words6At m.dmem rcx rows (rows read as the 6 words), each ≤ 2^30" ["rcx"] fun s ↦
    mappedAtB s (reg64 s "rcx") 48 && (List.range 6).all fun i ↦
      decide (wordVal s (reg64 s "rcx" + BitVec.ofNat 64 (8 * i)) 8 ≤ 2 ^ 30),
  needs s!"{pre}: Regions σ m S [(rdi, 208), (rcx, 48)]" "regionsB (Regions.lean)",
  dfAt stop pre,
  rspModAt stop pre 16 8]

/-- **C7.01, the constructor** (`LayoutBody`): `layout_of`'s entry. -/
def c701Body : Row where
  id := "C7.01"
  thm := "DeploymentDraft.C7_01.LayoutBody"
  stops := [entryStop ProverX64V3Clmul.Witness.LayoutLayoutOf.code]
  premises :=
    placedAt "Placed Witness.LayoutLayoutOf.code k" ProverX64V3Clmul.Witness.LayoutLayoutOf.code
      (symOf ProverX64V3Clmul.Witness.LayoutLayoutOf.code) "entry" ++
    layoutOfPre "entry" "LayoutOfPre" ++ [
    model "budget: the stack bound of LayoutOfSpec rt budget (S of LayoutOfPre)" "the model's stack: chosen"]

/-- The layout fragment's two stops: the call at 69 and the build's start at 118. -/
def layoutFragStops : List StopReq := [
  atD "layout" proveCode 69,
  afterD "build" proveCode 118 "layout"]

/-- The premise that every row on `prove_execution` has: the code placed, and its bytes in the memory at the stop (the stop is in the pinned code). -/
def provePlaced (stop : String) : List Premise :=
  placedAt "Placed Prove.CpuProveExecution.code k" proveCode (symOf proveCode) stop

/-- **C7.01, the accepted branch** (`AcceptedWitnessExists`): `m` at the layout's call (69), `m'` at the build's start (118). -/
def c701Accepted : Row where
  id := "C7.01:accepted"
  thm := "DeploymentDraft.C7_01.AcceptedWitnessExists"
  stops := layoutFragStops
  premises := provePlaced "layout" ++ [
    contract "LayoutOfFragOk rt S σ proveLayoutOfLoc m m' (m at 69, m' at 118: a relation of two stops; the frame, the registers, the slots, the lengths' powers of two, the fresh blocks)",
    needs "a.layout = proveLayoutOfLoc.layoutRs m" "layoutOfAtB (the layout's words at the result, against the model's layoutOf)",
    needs "a.At proveBuildLoc m' m'.dmem" "buildArgsAtB at build",
    needs "a.blocks.size = a.trace.keccak.size" "buildArgsAtB (the steps' and the trace's lengths)",
    needs "∀ i < a.mem.len, (a.mem.cell i).count < a.run.span" "buildArgsAtB (the memory's counts)",
    needs "∀ i < a.bytecodeCount.size, a.bytecodeCount[i]! < a.run.span" "buildArgsAtB (the bytecode's counts)"]

/-- **C7.01:stackLog** (`StackSizeAgrees`, `drafts/targets/C11.beyond.lean`): a statement of the model alone. Its hypotheses are a valid input, the
program of `start`, the serial walk's end and the execution of `Exec.execute`: no recorded state. -/
def c701StackLog : Row where
  id := "C7.01:stackLog"
  thm := "ProverFv.Drafts.C11Beyond.StackSizeAgrees"
  stops := []
  premises := [
    model "ValidInput x" "the model: an input of the end theorem; no machine state",
    model "StartProgram x program" "the model: the shim's program of the input",
    model "SerialRun x program m y es" "the model: the serial walk's end",
    model "x.execution = .ok t" "the model: the execution of Exec.execute",
    model "Free v (the callees of the model's run)" "the model: chosen"]

/-- **C7.02, the build's inputs** (`BuildInputs`): the layout fragment's two stops. -/
def c702Inputs : Row where
  id := "C7.02:inputs"
  thm := "DeploymentDraft.C7_02.BuildInputs"
  stops := layoutFragStops
  premises := provePlaced "layout" ++ [
    contract "LayoutOfFragOk rt S σ proveLayoutOfLoc m m' (m at 69, m' at 118)",
    needs "ExecAt m.dmem (execAt m) a" "execAtB (the execution: memory image, unconstrained reads, the trace, cycles, mem_used)",
    needs "ProgAt m.dmem (reg m .rsi) a.prog" "progAtB",
    needs "BlocksAt m.dmem (reg m .rcx) a.blocksBuf a.blocks" "blocksAtB",
    mappedAt "layout" "UsizeAt m.dmem (reg m .rcx) a.blocksCap (the 8 bytes mapped; the word is the ghost blocksCap)" "rcx" 8,
    needs "a.layout = proveLayoutOfLoc.layoutRs m" "layoutOfAtB"]

/-- The `ColdAt I rt σ tb off line m` conjuncts: the first call's state (`ColdStatics.lean`). -/
def coldAt (stop pre : String) : List Premise := [
  needs s!"{pre}: ColdAt.run: RtAt rt σ m.dmem" "rtAtB (the runtime's invariant: a contract of the model)",
  needs s!"{pre}: ColdAt.once: PoolUninit m.dmem" "poolUninitB (POOL's words: no pool yet)",
  needs s!"{pre}: ColdAt.std: StdUsable tb m.dmem" "stdUsableB",
  needs s!"{pre}: ColdAt.worker: WordAt (tb + dtpoff(WORKER_ID)) 8 0" "wordAtB at fs_base + dtpoff(WORKER_ID)",
  needs s!"{pre}: ColdAt.threads: ∀ i > 0, σ.tls i = 0 (one thread)" "the record's thread list (Stop.threads)",
  needs s!"{pre}: ColdAt.scratch: TlsScratch σ 1 (fun _ => tb) off (fun _ => line) m.dmem" "tlsScratchB (SCRATCH's line words)",
  needs s!"{pre}: ColdAt.panic: NoPanic m.dmem" "noPanicB (the panic counter is 0)",
  needs s!"{pre}: ColdAt.random: RandomStatics m.dmem" "randomStaticsB",
  needs s!"{pre}: ColdAt.file: FileAt I m.dmem" "fileAtB (the linked file's header)",
  needs s!"{pre}: ColdAt.loader: LoaderAt I off m" "loaderAtB",
  needs s!"{pre}: ColdAt.image: ∀ r ∈ imageRegions I tb, Mapped, not owned, not live" "regionsB on the image's regions",
  holeP stop pre]

/-- **C7.02, `g_powers`** (`FirstPowers`): the build's start (118). The precondition's last conjunct is a disjunction, `BuildPre ∨ ColdAt`: the
first arrival of a record is the first dispatch, from cold, so its `ColdAt` conjuncts are listed and the `BuildPre` disjunct is `needs`. -/
def c702Powers : Row where
  id := "C7.02"
  thm := "DeploymentDraft.C7_02.FirstPowers"
  stops := [atD "build" proveCode 118]
  premises := provePlaced "build" ++ [
    needs "a.At proveBuildLoc m m.dmem" "buildArgsAtB",
    needs "proveBuildLoc.liveIn m" "liveInB (proveBuildLoc.liveIn)",
    dfAt "build" "FirstPowers",
    rspModAt "build" "FirstPowers" 16 0,
    rtPreAt "build" "FirstPowers",
    needs "FragmentFrame σ pool wp cell T sc S proveBuildLoc.frameBytes (proveBuildLoc.frame m) m" "fragmentFrameB",
    model "BuildPre … m ∨ ColdAt I rt σ tb sc.off line m" "the record decides the disjunct: ColdAt at the first call (listed), BuildPre after a pool"] ++
    coldAt "build" "ColdAt (the first call)" ++ [
    needs "BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m (the other disjunct, later calls): see C7.03" "buildPreB"]

/-- **C7.03, carve and pad** (`CarveAndPad`): `BuildPre` at 118; `SegD2 …` at the cut of 1552 is the conclusion. -/
def c703Carve : Row where
  id := "C7.03"
  thm := "DeploymentDraft.C7_03.CarveAndPad"
  stops := [atD "build" proveCode 118]
  premises := provePlaced "build" ++ [
    model "8 ≤ S" "the model's stack: chosen"] ++
    buildPre "build" "BuildPre"

/-- **C7.03, the allocated windows** (`AllocatedWindows`): `BuildPre` at 118 and the state at 339. -/
def c703Windows : Row where
  id := "C7.03:windows"
  thm := "DeploymentDraft.C7_03.AllocatedWindows"
  stops := [atD "build" proveCode 118, afterD "powers" proveCode 339 "build"]
  premises := provePlaced "build" ++
    buildPre "build" "BuildPre" ++ [
    needs "rspOf m = rspOf m₀ (m at 339, m₀ at 118)" "rspEqB between build and powers",
    contract "∃ σ' lines, DispatchRt rt σ σ' pool wp cell T sc [] lines m₀ m (the pool's contract over the powers' dispatch)",
    needs "KsAt m.dmem (reg m .r13) (gPowers a.run.span).toList (at 339)" "ksAtB (Layouts.lean) with gPowers from the model"]

/-- **C7.04, the state's prefix** (`StatePrefixReturn`): `BuildPre` at 118 and the state at the S3 cut, taken as 1552 (the draft's `c3` is not
on main: [INFERENCE] the start of S3, after the carve). -/
def c704State : Row where
  id := "C7.04"
  thm := "DeploymentDraft.C7_04.StatePrefixReturn"
  stops := [atD "build" proveCode 118, afterD "carved" proveCode 1552 "build"]
  premises := provePlaced "build" ++
    buildPre "build" "BuildPre" ++ [
    contract "At2 k m₀ 8 (OutB …) (fun _ _ => False) c3 (P3W (RunD …) …) g st (the state st at the S3 cut: its registers, frame words and regions, with the ghost g)"]

/-- The stops of the table-fill calls of the tables `ts`: the build's start, then for each `t` the call at 2112 (the arrival `t + 1`) and the
callee's entry. -/
def fillStops (ts : List Nat) : List StopReq :=
  atD "build" proveCode 118 :: ts.flatMap fun t ↦ [
    afterDn s!"site{t}" proveCode 2112 "build" (t + 1),
    { id := s!"entry{t}", sym := some (fillSym t), after := some s!"site{t}", sameThread := true }]

/-- `TableFillPre rt Sf σ' T pool wp cell tb scr kind fill e` at the callee's entry `stop`, conjunct by conjunct. The text has it as the
fragment's CONCLUSION (it is the `pre e` of the post), so each premise is a check of the conclusion on the record. -/
def tableFillPre (stop pre : String) : List Premise :=
  callHead stop pre 8 ++ [
  needs s!"{pre}: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16, WordAt (… + 8) 8 0" "tlsIndexB",
  needs s!"{pre}: WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0" "wordAtB at fs_base + dtpoff(IN_TASK)",
  needs s!"{pre}: SelfAt m.dmem rdi kind (the receiver's kind byte)" "selfAtB (the table's receiver)",
  needs s!"{pre}: rcx = kind.nCommittedColumns, a.windows.length = nCommittedColumns, each window's length is 0 or a.height" "windowsAtB (the windows' words)",
  needs s!"{pre}: FillCtxAt m.dmem rsi kind a, WindowsAt m.dmem rdx a.windows" "fillCtxAtB, windowsAtB",
  contract s!"{pre}: ∀ d, (∀ p, a.reads p → d.get? p = m.dmem.get? p) → FillCtxAt d … ∧ WindowsAt d … (stable)",
  needs s!"{pre}: ∀ p, a.reads p → ¬ σ.own p, off the stack, off the workspace, off the dispatch's reads, off the scratch, GotApart, ≠ IN_TASK, off g_pow's, off the g_pow blocks"
    "notOwnedB, offStackRangeB, gotApartB per read byte (a.reads: the windows' and the context's regions)",
  needs s!"{pre}: the rest of TableFillPre (read-only data, vtables, panic-freedom, regions, scratches)" "rodataPreB, vtablesAtB, panicFreeB, regionsB, scratchPreB, sharedApartB"]

/-- A table-fill row for the tables `ts`: the hypotheses of the text on the state at the call (`site`), and the conclusion's `TableFillPre` at the
callee's entry. `tdesc` is the text's constraint on `t`. -/
def fillRow (id thm tdesc : String) (ts : List Nat) : Row where
  id := id
  thm := thm
  stops := fillStops ts
  premises := provePlaced "build" ++ [
    model "Sf + 8 ≤ S" "the model's stacks: chosen",
    model tdesc "t is the table of the arrival: the call at 2112 is the loop's one call, t its counter (a frame word or a register); the arrival t + 1 after the build"] ++
    buildPre "build" "BuildPre" ++
    needsAll "(the state at the call)" [
      ("Link4 a M", "link4B (the executed model's memory)"),
      ("X4 a M g st.data", "x4B (the S4 cut's ghosts)"),
      ("At2 k m₀ 8 (OutF …) (fun _ _ => False) (cPd t) (PPd (RunG …) …) g st (the loop's state at the call)", "at2B (the cut's registers, frame words, regions)")] ++
    ts.flatMap fun t ↦
      tableFillPre s!"entry{t}" s!"[conclusion] t = {t}, TableFillPre (the fill's entry)" ++ [
      retIsAt s!"entry{t}" s!"[conclusion] t = {t}" proveCode 2113]

/-- **C7.05, the ARITH fills** (`ArithFillAtBuildCall`). -/
def c705Arith : Row := fillRow "C7.05" "DeploymentDraft.C7_05.ArithFillAtBuildCall" "t < 2 (0 = XOR, 1 = MUL)" [0, 1]
/-- **C7.06, SET, DEREF, JUMP** (`SetDerefJumpAtBuildCall`). -/
def c706SetDerefJump : Row := fillRow "C7.06" "DeploymentDraft.C7_06.SetDerefJumpAtBuildCall" "2 ≤ t ≤ 4" [2, 3, 4]
/-- **C7.07, KECCAK** (`KeccakFillAtBuildCall`). -/
def c707Keccak : Row := fillRow "C7.07" "DeploymentDraft.C7_07.KeccakFillAtBuildCall" "t = 5 (KECCAK)" [5]

/-- **C7.09, the views' handoff** (`ViewHandoff`): the state at 3748, before `prove_balance`'s call; the state at its entry is the conclusion. -/
def c709Views : Row where
  id := "C7.09"
  thm := "DeploymentDraft.C7_09.ViewHandoff"
  stops := [atD "site" proveCode 3748]
  premises := provePlaced "site" ++ [
    model "a.layout = layoutOf L.logBytecode L.logMemory a.layout.rows" "the model: the layout is the verifier's (layoutOf_eq)",
    model "buildLayout L.bytecode L.logMemory a.layout.rows.toList = some L" "the model",
    needs "proveOodLoc.stack m = q, KsAt m.dmem q w.q.toList (the stacked witness)" "ksAtB (Layouts.lean) with the stack's pointer and length",
    needs "LayoutAt m.dmem (frameAt m 1896) a.layout" "layoutAtB (the layout's words at rsp + 1896)",
    needs "∀ j < w.words.size, ∃ p, VecAt m.dmem (virtOut + 24 j) p (size) ∧ KsAt m.dmem p (words j)" "vecKAtB per virtual word",
    needs "∀ j < w.inputs.size, ∃ p, VecAt m.dmem (virtIn + 24 j) p (size) ∧ KsAt m.dmem p (inputs j)" "vecKAtB per virtual input"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
