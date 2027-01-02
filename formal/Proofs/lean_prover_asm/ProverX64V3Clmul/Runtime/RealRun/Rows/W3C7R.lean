module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit
public import ProverX64V3Clmul.Runtime.RealRun.CallImage
public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import Bridge.ProverAsm.StatementX64.FunctionsMore

/-!
# C7.02:at339 and C7.03 to C7.07 on a record: the build's segments on main's states

The rows of the drafts `C7.02.lean` (`FirstPowersAt339`) and `C7.03.lean` to `C7.07.lean` with `C7Fill.lean`, one definition each, with the premises of their statements by key (`run.py premises CONSTANT`; the drafts
compile by `run.py draft`, with `Bundles.lean`).

Each statement has `BuildPre` at the build's start (directive 118 of `prove_execution`, stop `build`), the build's code and library (`BuildCalls`,
`Bundles.lean`) with `rt.budget + 128448 ≤ S`, and, but C7.03 and C7.02:at339, the state at a cut of a later segment on the same thread: `c339`
(`AtB … (PF …)`), `c1038` (`AtB … (PE …)`), `c1552` (`AtT … (PSk …)`) or the fill call's cut `cPd t` at 2076 (`AtT … (PS4 … (RowS …))`, the arrival
`t + 1`). What a run shows of the cut: the place. The ghosts `g` and the segment's facts are not recorded, so the cut's other clauses are not checked.
The rows of the fills check the conclusion's place at the callee's entry too (`+ [conclusion]`: the return address is 2113).

The variables, and how each is read from the record:

- `rt`: the model's runtime: `rt.budget` = 2048 where a bound names it (`libStack`, P.09's `callBudget`), `rt.Inv` free.
- `S`: all of the thread's stack below RSP at `build` (`buildStack`); `Sf`, `Sw`: the fill's and the workers' stacks: free.
- `T`, `pool`, `wp`, `sc`: the pool at `build` (`Pool.lean`); `cell`: `sc.tbs 0 + addrOf workerIdDtpoffLabel`; `tb`: the thread's `sc.tbs 0`.
- `k`: where the code is placed on the record's host (`placeOf`).
- `σ`: `Stop.σ` at `build`, chosen from the stop's traced blocks.
- `a`: the build's arguments at `build` (`buildArgsOf`), its layout decoded at `2432(%rsp)` (`layoutOf`); `g`, `Q`: ghosts, not read.
- `m₀`: the state at `build`; `st`: the state at the cut's stop.
- `t`: the table of the arrival at 2076 (the loop's counter): 0 XOR, 1 MUL, 2 SET, 3 DEREF, 4 JUMP, 5 KECCAK.

What the theorems claim besides (not premises; the states are not checked): the cut `c339` or `FailStop` (C7.02:at339), a segment's end state or
`FailStop` (`D2.EndAt`, `JoinedAt` with the `KECCAK` inputs' words), or the fill's call and return with no stop (`FillCallAt`: `TableFill.Entry` with
the build's own arguments, the return to 2113 with `FillPostAt`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement.Commit (off)

@[expose] public section

namespace W3C7R

/-- The C library's stack `rt.budget` where a bound names it: chosen, as `libStack` of the other rows. -/
def budget : Nat := 2048

/-- `BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀` at the stop `stop`, every part checked (`buildPremise`, `BuildState.lean`), and the
runtime's invariant, which `BuildPre` takes and no run fixes (`buildPre_of`). -/
def buildPreK (stop : String) : List Premise := [
  buildPremise "BuildPre" stop,
  .notChecked "+ rt.Inv σ m₀.dmem" "free: rt.Inv, the runtime's invariant (a model choice, buildPre_of)"]

/-- `n ≤ S`, `S` the thread's stack below RSP at `stop` (`buildStack`). -/
def stackK (key stop : String) (n : Nat) (what : String) : Premise :=
  atStop stop key (fun s ↦ decide (n ≤ buildStack s)) (fun s ↦ s!"{what} = {n} > S = {buildStack s}") s!"S := buildStack, rt.budget = {budget}"

/-- Checks that stand beside the premises: each name begins with `+`. They are of an entry state whose clauses the statement has under one name of its own. -/
def beside (ps : List Premise) : List Premise := ps.map fun p ↦ { p with name := "+ " ++ p.name }

/-- `ListPlaced` and `MorePlaced` at the stop `stop`, under the keys `l` and `m`. -/
def listsPlacedK (l m stop : String) : List Premise := [
  atHost stop l (fun h _ ↦ letI : Host := h; ProverAsm.Statement.X64.proverFunctions.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h; s!"not placed: {(ProverAsm.Statement.X64.proverFunctions.filter fun F ↦ !placedB F.2).map (·.1)}") "the functions of proverFunctions",
  atHost stop m (fun h _ ↦ letI : Host := h; ProverAsm.Statement.X64.proverFunctionsMain.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h; s!"not placed: {(ProverAsm.Statement.X64.proverFunctionsMain.filter fun F ↦ !placedB F.2).map (·.1)}") "the functions of proverFunctionsMain"]

/-- The premises of a text on one execution from the entry of `prove_execution` (`AtProveExecution`), the stop `stop`: only the code's places are checked. -/
def fromExecutionK (stop : String) : List Premise := [
  .notChecked "RunCode.entry" "no check yet: these functions are at their places",
  .notChecked "RunCode.cpuProve" "no check yet: these functions are at their places",
  .notChecked "RunCode.executeWith" "no check yet: these functions are at their places",
  .notChecked "RunCode.build" "no check yet: these functions are at their places",
  .notChecked "RunCode.alloc" "no check yet: these functions are at their places",
  .notChecked "RunCode.fills" "no check yet: these functions are at their places",
  .notChecked "RunCode.layout" "no check yet: these functions are at their places",
  .notChecked "RunCode.commit" "no check yet: these functions are at their places",
  .notChecked "RunCode.dropTrace" "no check yet: these functions are at their places",
  .notChecked "RunCode.dropLayout" "no check yet: these functions are at their places",
  .notChecked "RunCode.dropCoords" "no check yet: these functions are at their places"] ++ listsPlacedK "ListPlaced" "MorePlaced" stop ++ [
  .notChecked "ProveLink.toBuildRunLink" "no check yet: the place of an object of the file",
  .notChecked "ProveLink.claim" "no check yet: the place of an object of the file",
  .notChecked "ProveLink.gPow" "no check yet: the place of an object of the file",
  .notChecked "LayoutSecs.ok" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.prefixIn" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.headIn" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.writeIn" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.prefixAt" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.headAt" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.writeAt" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.prefixPos" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.headPos" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.headLen" "no check yet: three sections of the file are at their labels",
  .notChecked "LayoutSecs.writeLen" "no check yet: three sections of the file are at their labels",
  .notChecked "ProveLibraryDf.df" "a contract over all states (LibDf: the direction flag at a return)",
  .notChecked "ProveLibraryDf.contracts.Contracts.RuntimeFits" "free: rt.budget, the C library's stack (RuntimeFits)",
  eqCellK "ProveLibraryDf.contracts.Contracts.eq_cell",
  .notChecked "ProveLibraryDf.build" "no check yet: the stack of the whole call",
  .notChecked "ProveLibraryDf.layout" "no check yet: the stack of the whole call",
  .notChecked "ProveLibraryDf.once" "free: So, the stack of the setup",
  .notChecked "ProveLibraryDf.worker" "free: Sw, a worker's stack",
  .notChecked "le" "free: Sw, a worker's stack",
  .notChecked "HoleOff" "free: rt.Inv, the runtime's invariant: where it holds, the hole is unmapped",
  .notChecked "InputModel.once" "a statement on the model",
  .notChecked "InputModel.valid" "no check yet: the input is valid",
  .notChecked "InputModel.run" "a statement on the model",
  .notChecked "AtProveExecution.prove" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.ran" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.entry" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.call" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.tables" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.sizes" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.pool" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "AtProveExecution.given" "no check yet: the state at the entry of prove_execution, with the executor's values",
  .notChecked "Trace" "a statement on the model",
  .notChecked "fsBase" "free: the thread pointer of the host, which the theorem takes as the thread's FS base: no record refutes it",
  .notChecked "eq_r" "free: r and i, an execution that is at the entry at the place i"] ++ contractsOf "ProveLibraryDf.contracts"

/-- `BuildStack rt S` (`Bundles.lean`: the stack at 118 that main's segment theorems ask), by its parts, at `rt.budget = budget`. -/
def buildStackK (stop : String) : List Premise := [
  stackK "BuildStack.drain" stop (budget + 48 + ProverAsm.Runtime.drainFrame + 8) "rt.budget + 48 + drainFrame + 8",
  stackK "BuildStack.lanes" stop (max budget (max 744 ProverAsm.Statement.Keccak.linearStack) + 1400 + 8) "max rt.budget (max 744 linearStack) + 1408",
  stackK "BuildStack.sort" stop (13696 + 8) "13704",
  stackK "BuildStack.site" stop (max budget (ProverAsm.Statement.Keccak.linearStack - 1328) + 2728 + 768)
    "max rt.budget (linearStack - 1328) + 3496"]

/-- `BuildCalls rt Sw tb cell sc.off` (`Bundles.lean`) under the key `K`, at the stop `stop`: the prover's code placed (`ListPlaced`, `MorePlaced`: `proverFunctions`, `proverFunctionsMain`),
`bcmp` and the setups clearing the flag (`LibDf`, a contract), the build's read-only data apart (`BuildRunLink`), `cell` the thread's `WORKER_ID`,
`__cxa_thread_atexit_impl` linked (its label not `0`); the library's contracts are over all states; `RuntimeFits` and the workers' stack are on the
model's stacks, which no run fixes. -/
def buildCallsK (K stop : String) : List Premise := contractsOf s!"{K}.contracts" ++ [
  .notChecked s!"{K}.contracts.Contracts.RuntimeFits" "free: rt.budget, the C library's stack (RuntimeFits rt rt.budget)",
  eqCellK s!"{K}.contracts.Contracts.eq_cell",
  atHost stop s!"{K}.code" (fun h _ ↦ letI : Host := h; ProverAsm.Statement.X64.proverFunctions.all (fun F ↦ placedB F.2) && ProverAsm.Statement.X64.proverFunctionsMain.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h; s!"not placed: {((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).filter fun F ↦ !placedB F.2).map (·.1)}")
    s!"{ProverAsm.Statement.X64.proverFunctions.length} + {ProverAsm.Statement.X64.proverFunctionsMain.length} functions",
  .notChecked s!"{K}.df" "a contract of the C library over all states (LibDf: bcmp and the two setups return with the direction flag clear)",
  .notChecked s!"{K}.worker" "free: rt.budget and Sw, the model's stacks (rt.budget + 51888 ≤ Sw)",
  atHost stop s!"{K}.link" (fun h _ ↦ letI : Host := h; linksB) (fun _ _ ↦ "linksB"),
  .notChecked s!"{K}.drain" "a contract over all states",
  .notChecked s!"{K}.rustAlloc" "a contract over all states",
  .notChecked s!"{K}.lone.mem.copy" "free: B, MemSpecs' bound on a copy's length (a number of the model)",
  .notChecked s!"{K}.lone.mem.move" "a contract over all states",
  .notChecked s!"{K}.lone.mem.fill" "a contract over all states",
  .notChecked s!"{K}.lone.mem.cmp" "a contract over all states",
  .notChecked s!"{K}.lone.plt" "a contract over all states",
  .notChecked s!"{K}.lone.tls" "a contract over all states",
  .notChecked s!"{K}.lone.cxa" "a contract over all states",
  .notChecked s!"{K}.lone.memalign" "a contract over all states",
  .notChecked s!"{K}.lone.malloc" "a contract over all states",
  .notChecked s!"{K}.lone.calloc" "a contract over all states",
  .notChecked s!"{K}.lone.free" "a contract over all states",
  .notChecked s!"{K}.lone.realloc" "a contract over all states",
  atHost stop s!"{K}.cxa" (fun h _ ↦ letI : Host := h; decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0))
    (fun _ _ ↦ "__cxa_thread_atexit_impl's label is 0") "the label of the record's host"]

/-- `RtPre rt S σ m` at the stop `stop` by its parts, `S := buildStack`, `σ := Stop.σP`: all but the runtime's invariant `rt.Inv`, which is free. -/
def rtPreK (stop : String) : List Premise := [
  onPool "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" stop false
    (fun h R s ↦ letI : Host := h; rtPreB R s (buildStack s)) fun _ _ s ↦ [(s!"rtPreB, rsp {s.reg .rsp}, S {buildStack s}", false)],
  .notChecked "RtPre.Inv" "a free predicate"]

/-- The parts of **`ImageRead I σ S areas m`** at the stop, each with its values when it fails: `LinkOk I` (`linkParts`, `linkOk_of`), `FileAt I`
(`fileParts`, with `LoaderAt`: `fileLoader_of`), each object of `I.fixed` mapped, and each none of the chosen runtime's (`notOwnedB`), off the `S`
bytes below RSP (`offStackRangeB`: not `scratchRet m S`) and off `areas`. -/
def imageReadParts [Host] (R : Rec) (s : Stop) (I : ObjImage) (S : Nat) (areas : List (BitVec 64 × Nat)) : List (String × String × Bool) :=
  let bad := fun (ps : List (String × (Unit → Bool))) ↦ ", ".intercalate ((ps.filter (!·.2 ())).map (·.1))
  let unmapped := I.fixed.filter fun r ↦ !mappedAtB s r.1 r.2
  let near := I.fixed.filter fun r ↦ !(notOwnedB R s r.1 r.2 && offStackRangeB s S r.1 r.2 && regionsApartB [r] areas)
  [("link", bad (linkParts I), (linkParts I).all (·.2 ())), ("file", bad (fileParts s I), (fileParts s I).all (·.2 ())),
   ("map", s!"not mapped: {unmapped.map fun r ↦ (r.1.toNat, r.2)}", unmapped.isEmpty),
   ("off", s!"the runtime's, on the stack or in the areas: {near.map fun r ↦ (r.1.toNat, r.2)}", near.isEmpty)]

/-- `ImageRead I σ S areas m` under the key `K` at the stop `stop`, one premise for each part (`K.link`, `K.file`, `K.map`, `K.off`). -/
def imageReadK (K stop : String) (I : ObjImage) (S : Stop → Nat) (areas : Stop → List (BitVec 64 × Nat)) (what : String) : List Premise :=
  ["link", "file", "map", "off"].map fun part ↦
    { name := s!"{K}.{part}", stops := [stop], check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦ letI : Host := h
        match (imageReadParts c.rcd s I (S s) (areas s)).find? (·.1 == part) with
        | some (_, v, b) => (verdictOf b v, s!"σ := the chosen σ, S := {S s}; {what}")
        | none => (.fails s!"no part {part}", "") }

/-- `ImageRead I σ S areas m` as one key `key` at the stop `stop`, all four parts. -/
def imageReadAll (key stop : String) (I : ObjImage) (S : Stop → Nat) (areas : Stop → List (BitVec 64 × Nat)) (what : String) : Premise :=
  { name := key, stops := [stop], check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦ letI : Host := h
      let ps := imageReadParts c.rcd s I (S s) (areas s)
      (verdictOf (ps.all (·.2.2)) ("; ".intercalate ((ps.filter (!·.2.2)).map fun p ↦ s!"{p.1}: {p.2.1}")), s!"σ := the chosen σ, S := {S s}; {what}") }

/-- `buildCallsK` as the premises tool keys `BuildCalls` now: the library on a lone claim's thread (`LoneLib`) is one contract, `K.lone`. -/
def buildCallsLoneK (K stop : String) : List Premise :=
  (buildCallsK K stop).filter (!·.name.startsWith s!"{K}.lone.") ++
    [.notChecked s!"{K}.lone" "a contract over all states (LoneLib: the C library on a lone claim's thread)"]

/-- A check on the layout `a.layout` at the stop `stop`, as `BuildPre`'s check decodes it (`layoutOf` at `2432(%rsp)`). -/
def onLayout (key stop : String) (f : Stop → ProverAsm.Model.Layout.LayoutRs → Bool) (vals : Stop → ProverAsm.Model.Layout.LayoutRs → String) : Premise :=
  { name := key, stops := [stop], check := fun c ↦ c.at stop fun s ↦
      match layoutOf s s.layoutPtr with
      | none => (.fails s!"no Layout at {s.layoutPtr.toNat}", "")
      | some L => (verdictOf (f s L) (vals s L), "a.layout := layoutOf at 2432(%rsp)") }

/-- The `KECCAK` table's log-height in the layout. -/
def keccakTau (L : ProverAsm.Model.Layout.LayoutRs) : Nat := L.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0

/-- `StopFacts a` (`Build/Stops.lean`) at the stop `stop`, by its parts: those on the layout, the span and the blocks' count are checked; the
memory's length, the trace's `KECCAK` rows and `OpsFit` need the memory image and the trace, which no check builds (`BuildArgs.lean`). -/
def stopFactsK (stop : String) : List Premise := [
  atStop stop "StopFacts.span" (fun s ↦ decide (spanOf s < 2 ^ 60)) (fun s ↦ s!"span = {spanOf s}") "a.run.span := spanOf",
  .notChecked "StopFacts.memLen" "needs the memory's length a.mem.len (memOf), which no check builds: a power of two",
  .notChecked "StopFacts.rows" "needs the trace's KECCAK rows (traceOf), which no check builds: as many as the blocks",
  onLayout "StopFacts.len" stop (fun _ L ↦ decide (L.shape.nLanes * 2 ^ (L.shape.mu - 6) < 2 ^ 60))
    fun _ L ↦ s!"nLanes = {L.shape.nLanes}, mu = {L.shape.mu}",
  onLayout "StopFacts.height" stop
    (fun s L ↦ decide (keccakTau L = ProverAsm.Model.Witness.Columns.nStepsLog (usizeOf s (off (s.reg .rbx) 16))))
    fun s L ↦ s!"taus[KECCAK] = {keccakTau L}, blocks = {usizeOf s (off (s.reg .rbx) 16)}",
  onLayout "StopFacts.heightLt" stop (fun _ L ↦ decide (keccakTau L < 60)) fun _ L ↦ s!"taus[KECCAK] = {keccakTau L}",
  onLayout "StopFacts.window" stop
    (fun _ L ↦ match L.placements.getD LeanVM.Protocol.Verifier.qkeccak none with
      | some p => decide (p.variableCount = keccakTau L + 6)
      | none => false)
    fun _ L ↦ s!"taus[KECCAK] = {keccakTau L}, the KECCAK column's placement: {(L.placements.getD LeanVM.Protocol.Verifier.qkeccak none).map (·.variableCount)}",
  .notChecked "StopFacts.memory" "needs the memory's length a.mem.len (memOf), which no check builds: 2 ^ variableCount of columns 0 to 3",
  .notChecked "StopFacts.ops" "needs the trace (traceOf) and the program (progOf), which no check builds: OpsFit a.trace a.prog"]

/-- The code placed, and its bytes at `build`. -/
def placedK : List Premise := [placedPremise "Placed" proveCode, codeAt (symOf proveCode) "build"]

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

/-- `gPowBlocks m.dmem` (`Build/X64.lean`): `TABLES`' two buffers when it is built (its `Once` word `0`). -/
def gPowBlocksOf [Host] (s : Stop) : List (BitVec 64 × Nat) :=
  let a := addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel
  if wordVal s (a + 48#64) 4 = 0 then (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordVal s (off a (24 * k + 8)) 8), 8 * wordVal s (off a (24 * k)) 8)
  else []

/-- **`PoolPlaced (s.σP R) T pool wp cell sc m.dmem`** (`Contract/Prove/BuildReady.lean`) by its parts, the pool's ghosts of `Pool.lean`: `Shared`
is `DispatchReads` (`poolRanges`, `dispatchRanges`, `GLOBAL_PANIC_COUNT`) or `WorkerMem` (`workerRanges`); `TlsByte` a worker's `SCRATCH` cell or
its words (`wordRanges`). -/
def poolPlacedParts [Host] (R : Rec) (s : Stop) : List (String × Bool) :=
  let T := s.threadCount; let scr := s.scratches.regions T
  let shared := poolRanges s ++ dispatchRanges s ++ [panicRange] ++ workerRanges R s
  let ids := (List.range T).map fun w ↦ (s.tbs w + addrOf workerIdDtpoffLabel, 8)
  [("scratch", regionsApartB shared scr),
   ("starts", decide (T < 2) || regionsApartB (startRanges R s) ids && (ids.drop 1).all fun r ↦ noWrapB r.1 r.2),
   ("tables", (List.range T).all fun i ↦
     regionsApartB ((scratchCell (s.tbs i) scratchOff, scratchCellBytes) :: wordRanges s i) [(addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel, 56)]),
   ("buffers", regionsApartB (gPowBlocksOf s) (shared ++ scr))]

/-- The premise `PoolPlaced.part` at the stop `stop`. -/
def poolPlacedK (stop : String) : List Premise :=
  ["scratch", "starts", "tables", "buffers"].map fun part ↦
    onPool s!"PoolPlaced.{part}" stop false (fun h R s ↦ letI : Host := h; ((poolPlacedParts R s).lookup part).getD false)
      fun h _ s ↦ letI : Host := h; [(s!"{part}: TABLES' blocks {gPowBlocksOf s}", false)]

/-- The stops of a fill row for the tables `ts`: the build's start, then for each `t` the cut `cPd t` (2076, the arrival `t + 1`) and the callee's
entry. -/
def fillStopsR (ts : List Nat) : List StopReq :=
  atD "build" proveCode 118 :: ts.flatMap fun t ↦ [
    afterDn s!"pd{t}" proveCode 2076 "build" (t + 1),
    { id := s!"entry{t}", sym := some (fillSym t), after := some s!"pd{t}", sameThread := true }]

/-- A fill row (C7.05 to C7.07, `FillCallFrom`): `t` the first of `ts` for the keys, the others' places as `+` checks; the conclusion's return
address at each entry. `tkeys`: the text's constraint on `t`; `sf`: the key of `Sf + 8 ≤ S`. -/ 
def fillRowR (id thm : String) (ts : List Nat) (tkeys : List Premise) (sf : String) : Row where
  id := id
  thm := thm
  draft := true
  work := [id]
  stops := fillStopsR ts
  premises := tkeys ++ placedK ++ [
    .notChecked sf "free: Sf, the fill's stack (Sf + 8 ≤ S)",
    .notChecked "FillStack.le" "free: Sf and rt.budget, the model's stacks (rt.budget + 72464 ≤ Sf)",
    .notChecked "FillStack.exists" "free: Sf, Sw and rt.budget, the model's stacks (a drain stack Sd ≤ Sw for each kind's jobs)"] ++
    buildCallsLoneK "BuildCalls" "build" ++ buildStackK "build" ++ stopFactsK "build" ++ [
    onLayout "TausFit" "build" (fun _ L ↦ (List.range 6).all fun t ↦ decide (L.taus.toList.getD t 0 < 64)) fun _ L ↦ s!"taus = {L.taus.toList}",
    { name := "tbs", stops := [], check := fun _ ↦ (.holds, "tb := sc.tbs 0, as BuildPre's check takes it") }] ++
    poolPlacedK "build" ++ buildPreK "build" ++ cutK "AtT" s!"pd{ts.headD 0}" 2076 ++
    (ts.drop 1).map (fun t ↦ atHost s!"pd{t}" s!"+ t = {t}: the cut cPd {t} at 2076" (fun h s ↦ letI : Host := h; match @placeOf h proveCode with
      | some k => decide (s.pc = (Host.addrOf (k + 2076)).toBitVec.toNat) | none => false) fun _ s ↦ s!"pc = {s.pc}") ++
    ts.map fun t ↦ retIsAt s!"entry{t}" s!"+ [conclusion] t = {t}, FillCallAt" proveCode 2113

end W3C7R

open W3C7R

/-- **C7.02, to the windows' start** (`FirstPowersAt339`): `BuildPre` at 118; the cut `c339` or `FailStop` is the conclusion. -/
def w3C702At339 : Row := Row.gid {
  id := "C7.02:at339"
  thm := "DeploymentDraft.C7_02.FirstPowersAt339"
  draft := true
  work := ["C7.02"]
  stops := [atD "build" proveCode 118]
  premises := placedK ++ buildCallsLoneK "BuildCalls" "build" ++ buildStackK "build" ++ stopFactsK "build" ++ buildPreK "build" }

/-- **C7.03, carve and pad** (`CarveAndPad`): `BuildPre` at 118, the cut `c1038` (`AtB … (PE …)`), the first arrival after it. -/
def w3C703 : Row := Row.gid {
  id := "C7.03"
  thm := "DeploymentDraft.C7_03.CarveAndPad"
  draft := true
  work := ["C7.03"]
  stops := [atD "build" proveCode 118, afterD "pad" proveCode 1038 "build"]
  premises := placedK ++ buildCallsLoneK "BuildCalls" "build" ++ buildStackK "build" ++ buildPreK "build" ++ cutK "AtB" "pad" 1038 }

/-- **C7.03, the allocated windows** (`AllocatedWindows`): `BuildPre` at 118, the cut `c339` (`AtB … (PF …)`). -/
def w3C703Windows : Row := Row.gid {
  id := "C7.03:windows"
  thm := "DeploymentDraft.C7_03.AllocatedWindows"
  draft := true
  work := ["C7.03"]
  stops := [atD "build" proveCode 118, afterD "split" proveCode 339 "build"]
  premises := placedK ++ buildCallsLoneK "BuildCalls" "build" ++ buildStackK "build" ++ stopFactsK "build" ++ buildPreK "build" ++
    cutK "AtB" "split" 339 ++ [
    { name := "+ AtB.p: RSP at 339 is the build's (m₀ at 118)", stops := ["build", "split"], check := fun c ↦ c.at "build" fun s ↦ c.at "split" fun s' ↦
        (verdictOf (s'.reg .rsp == s.reg .rsp) s!"rsp {s'.reg .rsp} and {s.reg .rsp}", "") },
    { name := "+ AtB.p: g_powers' buffer at R13 holds the powers (KsAt m.dmem (reg m .r13) (gPowers a.run.span).toList)", stops := ["build", "split"],
      check := fun c ↦ c.at "build" fun s ↦ c.at "split" fun s' ↦
        (verdictOf (noWrapB (s'.reg .r13) (8 * spanOf s) && fits s'.dataRegions && powersB s' LeanVM.Parameters.g (spanOf s) 1 (s'.reg .r13))
          s!"r13 {s'.reg .r13}", s!"a.run.span = {spanOf s}") }] }

/-- **C7.04, the state's prefix** (`StatePrefixReturn`): `BuildPre` at 118, the cut `c1552` (`AtT … (PSk …)`, D2's end). -/
def w3C704 : Row := Row.gid {
  id := "C7.04"
  thm := "DeploymentDraft.C7_04.StatePrefixReturn"
  draft := true
  work := ["C7.04"]
  stops := [atD "build" proveCode 118, afterD "carved" proveCode 1552 "build"]
  premises := placedK ++ buildCallsLoneK "BuildCalls" "build" ++ buildStackK "build" ++ stopFactsK "build" ++ buildPreK "build" ++
    cutK "AtT" "carved" 1552 }

/-- **C7.05, the ARITH fills** (`ArithFillAtBuildCall`), `t = 0` (XOR) by key, `t = 1` (MUL) by place. -/
def w3C705 : Row := Row.gid (fillRowR "C7.05" "DeploymentDraft.C7_05.ArithFillAtBuildCall" [0, 1]
  [{ name := "lt", stops := [], check := fun _ ↦ (.holds, "t = 0 (and t = 1 below): the table of the arrival at 2076") }] "le")

/-- **C7.06, SET, DEREF, JUMP** (`SetDerefJumpAtBuildCall`), `t = 2` by key, `t = 3, 4` by place. -/
def w3C706 : Row := Row.gid (fillRowR "C7.06" "DeploymentDraft.C7_06.SetDerefJumpAtBuildCall" [2, 3, 4]
  [{ name := "le & le#2", stops := [], check := fun _ ↦ (.holds, "t = 2 (and t = 3, 4 below): the table of the arrival at 2076") }] "le#3")

/-- **C7.07, KECCAK** (`KeccakFillAtBuildCall`), `t = 5`. -/
def w3C707 : Row := Row.gid (fillRowR "C7.07" "DeploymentDraft.C7_07.KeccakFillAtBuildCall" [5] [] "le")

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
