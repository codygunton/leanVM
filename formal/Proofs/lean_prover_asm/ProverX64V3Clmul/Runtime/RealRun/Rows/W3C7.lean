module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R

/-!
# C7 on a record: the layout and the build

The rows of the drafts `C7.01.lean`, `C7.02.lean` (C7.02 itself: its Target, `Layout/X64/Build/FirstPowersTarget.lean`), `C7.09.lean`, one definition each, with the premises of their statements by key (`run.py premises CONSTANT`). C7.02:at339 and C7.03 to C7.07 are in `W3C7R.lean`, C7.01:stackLog (it imports `ProverEnd.Complete`) in `W3Blocked.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-!
# C7.01

`DeploymentDraft.C7_01.LayoutBody`. If the call of `layout_of` has what it needs (`LayoutCall`: its code and its 81 callees placed, the library's
contracts with `Sr` bytes, the three linked sections, the stacks), `layout_of` meets `LayoutOfAllocSpec rt budget`: the row checks `LayoutCall` and
the contract's precondition `LayoutOfFormatPre` at the first arrival at the function's entry.

The variables, and how each is read from the record:

- `rt`: the model's runtime, `rt.Inv` free; `Sr`: the library's stack, `W3C7R.budget` = 2048 (as `rt.budget` of the other rows).
- `budget`: all of the thread's stack below RSP at `entry` (`buildStack`).
- `l`, `secs`, `p`, `q`, `v`: `callSizes`, `callSecs`, `prefixSec`, `headSec`, `writeSec` (`CallImage.lean`): three sections at the three labels.
- `σ`: the chosen `σ` at `entry`; `logBc := rsi`, `logMem := rdx`, `rows :=` the six words at `rcx`; `m`: the state at `entry`.

What the theorem claims besides (not premises; the states are not checked):

- the contract alone: the return with `LayoutOfPost`, or a failed allocation's entry (`AllocAbort`)
-/

section C701

open ProverAsm.Contract.Prove.EntryImage (layoutImage)

/-- The areas of `layout_of`'s `ImageRead`s: the result at RDI and the rows at RCX. -/
def layoutOfAreas (s : Stop) : List (BitVec 64 × Nat) := [(s.reg .rdi, 208), (s.reg .rcx, 48)]

/-- `LayoutOfPre rt S σ logBc logMem rows m` at `layout_of`'s entry by its parts, but `rt.Inv`: `S := buildStack`, `logBc := rsi`, `logMem := rdx`,
`rows :=` the six words at RCX. -/
def layoutOfPreParts [Kraken.Labels] (R : Rec) (s : Stop) : List (String × Bool) :=
  let S := buildStack s
  [("RtPre", rtPreB R s S), ("Mapped rdi 208", mappedAtB s (s.reg .rdi) 208), ("Words6At rcx", mappedAtB s (s.reg .rcx) 48),
   ("Regions", regionsB R s S (layoutOfAreas s)), ("logBc ≤ 31", decide (regNat s "rsi" ≤ 31)), ("logMem ≤ 32", decide (regNat s "rdx" ≤ 32)),
   ("rows ≤ 2 ^ 30", (List.range 6).all fun i ↦ decide (wordVal s (s.reg .rcx + BitVec.ofNat 64 (8 * i)) 8 ≤ 2 ^ 30)), ("df", dfB s),
   ("rsp % 16 = 8", decide ((s.reg .rsp).toNat % 16 = 8))]

/-- **`LayoutOfImagePre`**: `LayoutOfPre` by its parts and `ImageRead layoutImage σ S (layoutOfAreas)`, but `rt.Inv`. -/
def layoutOfImagePreP : Premise :=
  { name := "LayoutOfFormatPre.LayoutOfImagePre", stops := ["entry"], check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ letI : Host := h
      let ps := layoutOfPreParts c.rcd s ++ (W3C7R.imageReadParts c.rcd s layoutImage (buildStack s) (layoutOfAreas s)).map fun p ↦
        (s!"ImageRead layoutImage {p.1}: {p.2.1}", p.2.2)
      (verdictOf (ps.all (·.2)) ("; ".intercalate ((ps.filter (!·.2)).map (·.1))),
        s!"partly: rt.Inv σ m.dmem (free) not checked; budget := buildStack = {buildStack s}; logBc := rsi = {regNat s "rsi"}, logMem := rdx = {regNat s "rdx"}, rows := the 6 words at rcx") }

def w3C701 : Row := Row.gid {
  id := "C7.01"
  thm := "DeploymentDraft.C7_01.LayoutBody"
  draft := true
  work := ["C7.01"]
  stops := [entryStop layoutOfCode]
  premises := [
    codeAt (symOf layoutOfCode) "entry",
    atHost "entry" "LayoutCall.code" (fun h _ ↦ letI : Host := h;
        ProverAsm.Statement.X64.proverFunctions.all (fun F ↦ placedB F.2) && ProverAsm.Statement.X64.proverFunctionsMain.all fun F ↦ placedB F.2)
      (fun h _ ↦ letI : Host := h;
        s!"not placed: {((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).filter fun F ↦ !placedB F.2).map (·.1)}")
      "ListPlaced and MorePlaced, which give LayoutCode (layoutCode, MorePlaced.layout)",
    .notChecked "LayoutCall.lib" "a contract over all states (LayoutLib: malloc, calloc, realloc, free, memset, memcpy, memmove with Sr bytes)",
    atHost "entry" "LayoutCall.linked" (fun h _ ↦ letI : Host := h; layoutSecsB) (fun _ _ ↦ "layoutSecsB")
      "l, secs, p, q, v := callSizes, callSecs, prefixSec, headSec, writeSec: three sections at the three labels (CallImage.lean)",
    atStop "entry" "LayoutCall.libStack" (fun _ ↦ decide (176 ≤ W3C7R.budget)) (fun _ ↦ s!"Sr = {W3C7R.budget}") s!"Sr := {W3C7R.budget}",
    W3C7R.stackK "LayoutCall.tablesStack" "entry" (2 * W3C7R.budget + 5616) "2 * Sr + 5616",
    W3C7R.stackK "LayoutCall.sortStack" "entry" (W3C7R.budget + 23040) "Sr + 23040",
    W3C7R.stackK "LayoutCall.fixedStack" "entry" 24320 "24320",
    layoutOfImagePreP,
    W3C7R.imageReadAll "LayoutOfFormatPre.ImageRead" "entry" formatObjs buildStack layoutOfAreas "formatImage = formatObjs; areas := (rdi, 208), (rcx, 48)"] }

end C701

/-!
# C7.01:accepted

`DeploymentDraft.C7_01.AcceptedWitnessExists`. If the layout fragment ends well (state `m` at directive 69 of `prove_execution`, `m'` at 118), the build's arguments exist. Its premises are on the two states.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : BuildArgs`: the arguments at the second stop (`buildArgsOf`), but its layout: the model's layout of the run at the first stop (`layoutRsOf`), which must be the one in memory at the second.
- `m : MachineData`: the state at the stop (the one that the checks read).
- `m' : MachineData`: the state at the second stop.

What the theorem claims besides (not premises; the states are not checked):

- ∃ w, build 1 a.fill a.run a.stackLayout = some w
-/

def w3C701Accepted : Row := Row.gid {
  id := "C7.01:accepted"
  thm := "DeploymentDraft.C7_01.AcceptedWitnessExists"
  draft := true
  work := ["C7.01"]
  stops := [atD "layout" proveCode 69,
    afterD "build" proveCode 118 "layout"]
  premises := [
    codeAt (symOf proveCode) "layout",
    .notChecked "LayoutOfFragOk" "needs a relation of two states: LayoutOfFragOk rt S σ proveLayoutOfLoc m m'",
    { name := "layout & At.LayoutAt", stops := ["layout", "build"], check := fun c ↦ c.at "layout" fun s ↦ c.at "build" fun s' ↦
        let L := layoutRsOf s
        (verdictOf (fits s.dataRegions && layoutAtB s' s'.layoutPtr L) s!"the layout at {s'.layoutPtr.toNat} is not the model's", s!"a.layout := the model's layout of the run, mu {L.shape.mu}, taus {L.taus.toList}") },
    buildPartsPremise "At.ExecAt & At.ProgAt & At.BlocksAt & At.UsizeAt" "build" ["ExecAt", "ProgAt", "BlocksAt"].contains,
    atStop "build" "size" (fun s ↦ decide (usizeOf s (off (s.reg .rbx) 16) = usizeOf s (off (off s.execPtr 56) 184)))
      (fun s ↦ s!"{usizeOf s (off (s.reg .rbx) 16)} blocks, {usizeOf s (off (off s.execPtr 56) 184)} rows"),
    buildPartsPremise "forall & forall#2" "build" ["CountsBelowSpan", "BytecodeCountsBelow"].contains] }

/-!
# C7.02:inputs

`DeploymentDraft.C7_02.BuildInputs`. The layout fragment (`m` at 69, `m'` at 118) delivers the execution, program and blocks that `BuildArgs.At` takes. The premises are on `m`, the state at 69.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : BuildArgs`: the execution, the program at RSI and the blocks at RCX as they are in memory (`BuildArgs.lean`), the layout the model's (`layoutRsOf`).
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `m : MachineData`: the state at the stop (the one that the checks read).
- `m' : MachineData`: the state at the second stop.

What the theorem claims besides (not premises; the states are not checked):

- a.At proveBuildLoc m' m'.dmem
-/

def w3C702Inputs : Row := Row.gid {
  id := "C7.02:inputs"
  thm := "DeploymentDraft.C7_02.BuildInputs"
  draft := true
  work := ["C7.02"]
  stops := [atD "layout" proveCode 69,
    afterD "build" proveCode 118 "layout"]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "layout",
    .notChecked "LayoutOfFragOk" "needs a relation of two states: LayoutOfFragOk rt S σ proveLayoutOfLoc m m'",
    atStop "layout" "ExecAt" (fun s ↦ execAtB s s.execPtr) (fun s ↦ s!"the execution at {s.execPtr.toNat}") "the execution as it is in memory",
    atStop "layout" "ProgAt" (fun s ↦ progAtB s (s.reg .rsi)) (fun s ↦ s!"the program at {(s.reg .rsi).toNat}") "the instructions as they are in memory",
    atStop "layout" "BlocksAt & UsizeAt" (fun s ↦ blocksAtB s (s.reg .rcx)) (fun s ↦ s!"the blocks at {(s.reg .rcx).toNat}") "the blocks as they are in memory",
    atStop "layout" "layout" (fun s ↦ fits s.dataRegions) (fun _ ↦ "a region wraps around") "a.layout := layoutRsOf, the model's layout of the words at the stop"] }

/-!
# C7.02

`Deployment.C7.Target.FirstPowers` (`Layout/X64/Build/FirstPowersTarget.lean`, the text of `drafts/targets/C7.02.lean`). From the build's start (directive 118 of `prove_execution`) to the powers' table at 339. The premises are on the state at 118.

The variables, and how each is read from the record:

- `I : Image`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `T : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `line : BitVec 64 × ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : BuildArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = addrOf (k + 339) ∧ At339 I rt T pool wp cell tb sc line σ a n (fun m m' => a.At proveBuildLoc m m'.dmem) m st.data ∨ FailStop st ∨ ColdAt I rt σ tb sc.off line m ∧ ColdEndStop rt Si tb sc.off …

Proved (`FirstPowers_holds`): the ready route from main's `first_powers_ready`, the cold route with `TOPOLOGY` set from main's `first_powers_cold_at`; the frame part of `a.At`, `LayoutAt m'.dmem (frameAt m 2432) a.layout`, from D1's cuts, which keep the layout's 208 bytes (`dirtyF`, `c339F`, `layout339`). These two routes are all: every run has `TOPOLOGY` set at 118 (`Handoff.Entry.dispatch`, through `Handoff.entry_at118`), and the check `+ TOPOLOGY is set at 118` shows it on each record.
-/

def w3C702 : Row := Row.gid {
  id := "C7.02"
  thm := "Deployment.C7.Target.FirstPowers"
  work := ["C7.02"]
  stops := [atD "build" proveCode 118]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "build",
    atHost "build" "+ TOPOLOGY is set at 118" (fun h s ↦ letI : Host := h; topologyAtB s)
      (fun h s ↦ letI : Host := h; s!"TOPOLOGY's Once word {wordVal s (addrOf topologyLabel + 16#64) 4}, threads {s.threadCount}")
      "TopologyAt threadCount (topologyAt_of): the Once word at TOPOLOGY + 16 is 0 and perf + eff ≥ 1; by theorem Handoff.Entry.dispatch (Handoff/Defs.lean), through Handoff.entry_at118 (Handoff/FromEntry.lean), on every path",
    buildPartsPremise "StartAt118.At & StartAt118.liveIn" "build" ["ExecAt", "ProgAt", "BlocksAt", "LayoutAt", "liveIn"].contains,
    keyed (dfAt "build" "") "StartAt118.df",
    keyed (rspModAt "build" "" 16 0) "StartAt118.eq_hMod",
    buildPartsPremise "StartAt118.RtPre" "build" (· == "RtPre"),
    onPool "StartAt118.FragmentFrame" "build" true (fun h R s ↦ letI : Host := h; fragmentFrameB R s (buildStack s) 2888 (frameParts s) []) fun h R s ↦ letI : Host := h
      [("SharedApart", sharedApartB R s (buildStack s) ((s.reg .rsp - 8#64, 2896) :: frameParts s) []), ("the scratches off the stack", offStackB s (buildStack s) (s.scratches.regions s.threadCount))],
    buildPremise "StartAt118.Or" "build",
    .notChecked "le" "free: Si, the stack of POOL's setup, chosen rt.budget + 8 (main's entry)",
    W3C7R.stackK "le#2" "build" (W3C7R.budget + 8 + 8) "Si + 8, Si := rt.budget + 8"] ++
    W3C7R.buildCallsLoneK "BuildCalls" "build" ++ W3C7R.buildStackK "build" ++ W3C7R.stopFactsK "build" }

/-!
# C7.09

`DeploymentDraft.C7_09.ViewHandoff`. From directive 3748 of `prove_execution` to `prove_balance`'s entry: the views of the layout's columns. The premises are on the state at 3748.

The variables, and how each is read from the record:

- `a : BuildArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `w : StackWitness`: a ghost: read from the record where a premise names its words, else chosen.
- `q : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `virtOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `virtIn : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `L : Layout`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `rt`: the model's runtime: `rt.budget` = 2048 where a bound names it (`W3C7R.budget`), `rt.Inv` free; `Sw`: the workers' stack, free.
- `S`: all of the thread's stack below RSP at `site` (`buildStack`).
- `σ`: `Stop.σ` at `site`; `tb`: the thread's `tbs 0`; `cell`: `tbs 0 + addrOf workerIdDtpoffLabel`; `offS`: `SCRATCH`'s `@DTPOFF`.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! proveBalanceLabel ∧ (fun x m' => ∃ b, b.L = L ∧ ViewsAt a w q virtOut virtIn b m'.dmem ∧ b.InputsAt m' m'.dmem) m st.data ∨ AtStop st) { data := m, pc := addrOf (k + 3748) }
-/

def w3C709 : Row := Row.gid {
  id := "C7.09"
  thm := "DeploymentDraft.C7_09.ViewHandoff"
  draft := true
  work := ["C7.09"]
  stops := [atD "site" proveCode 3748]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "site"] ++ (W3C7R.buildCallsK "BuildCalls" "site").filter (!·.name.startsWith "BuildCalls.lone.") ++ [
    .notChecked "BuildCalls.lone" "a contract over all states (LoneLib: the C library on a lone claim's thread)",
    W3C7R.stackK "ViewStack.tables" "site" (2 * max W3C7R.budget 176 + 4704 + 8) "2 * max rt.budget 176 + 4712",
    W3C7R.stackK "ViewStack.callees" "site" (W3C7R.budget + 240 + 8) "rt.budget + 248"] ++ W3C7R.rtPreK "site" ++ [
    keyed (dfAt "site" "") "df"] ++
    W3C7R.imageReadK "ImageRead" "site" ProverAsm.Contract.Prove.EntryImage.layoutImage buildStack (fun s ↦ [(s.reg .rsp, 2888)]) "areas := the frame (rspOf m, 2888)" ++
    W3C7R.imageReadK "ImageRead#2" "site" formatObjs buildStack (fun s ↦ [(s.reg .rsp, 2888)]) "formatImage = formatObjs; areas := the frame (rspOf m, 2888)" ++ [
    .notChecked "layout" "needs the ghosts' values (read by their At-checks): a.layout = layoutOf logBytecode logMemory a.layout.rows",
    .notChecked "buildLayout" "needs the ghosts' values (read by their At-checks): buildLayout bytecode logMemory a.layout.rows.toList = some L",
    .notChecked "stack" "needs a check of this clause: stack m = q",
    .notChecked "KsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap q (8 * w.q.toList.length)",
    .notChecked "KsAt.BytesAt" "needs ksAtB: BytesAt m.dmem q (flatMap toBytes w.q.toList)",
    .notChecked "LayoutAt.LBlocksVecAt" "needs layoutAtB: LBlocksVecAt m.dmem (frameAt m 1896) a.layout.push",
    .notChecked "LayoutAt.LBlocksVecAt#2" "needs layoutAtB: LBlocksVecAt m.dmem (off (frameAt m 1896) 24) a.layout.pull",
    .notChecked "LayoutAt.LBlocksVecAt#3" "needs layoutAtB: LBlocksVecAt m.dmem (off (frameAt m 1896) 48) a.layout.count",
    .notChecked "LayoutAt.exists" "needs layoutAtB: ∃ p, VecAt m.dmem (off (frameAt m 1896) 72) p a.layout.placements.length ∧ ∀ (i : ℕ) (h : i < a.layout.plac…",
    .notChecked "LayoutAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off (frameAt m 1896) 96) a.layout.shape.mu",
    .notChecked "LayoutAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (frameAt m 1896) 104) a.layout.shape.nLanes",
    .notChecked "LayoutAt.Words6At" "needs layoutAtB: Words6At m.dmem (off (frameAt m 1896) 112) a.layout.taus",
    .notChecked "LayoutAt.Words6At#2" "needs layoutAtB: Words6At m.dmem (off (frameAt m 1896) 160) a.layout.rows",
    .notChecked "forall" "needs ksAtB: ∀ j < w.words.size, ∃ p, VecAt m.dmem (off virtOut (24 * j)) p (w.words.getD j #[]).size ∧ KsAt m.dmem p (w…",
    .notChecked "forall#2" "needs ksAtB: ∀ j < w.inputs.size, ∃ p, VecAt m.dmem (off virtIn (24 * j)) p (w.inputs.getD j #[]).size ∧ KsAt m.dmem p (…"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
