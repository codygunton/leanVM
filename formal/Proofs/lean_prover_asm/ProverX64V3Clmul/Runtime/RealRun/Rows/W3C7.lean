module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit

/-!
# Wave 3, C7 on a record: the layout and the build

The rows of `drafts/targets/C7.01.lean`, `C7.02.lean`, `C7.09.lean`, one definition each, with the premises of their statements by key (`run.py premises CONSTANT`). C7.03 to C7.07 (their drafts import modules that are not on main), C7.01:stackLog (it imports `ProverEnd.Complete`) are in `W3Blocked.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

/-!
# C7.01

`DeploymentDraft.C7_01.LayoutBody`. `layout_of`, placed anywhere, meets `LayoutOfSpec rt budget`: the row checks its precondition `LayoutOfPre` at the first arrival at the function's entry.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `budget : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `logBc : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `logMem : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `rows : Vector ℕ 6`: a ghost: read from the record where a premise names its words, else chosen.

What the theorem claims besides (not premises; the states are not checked):

- the contract alone
-/

def w3C701 : Row := Row.gid {
  id := "C7.01"
  thm := "DeploymentDraft.C7_01.LayoutBody"
  work := ["C7.01"]
  stops := [entryStop layoutOfCode]
  premises := [
    placedPremise "Placed" layoutOfCode,
    codeAt (symOf layoutOfCode) "entry",
    keyed (rtPreAt "entry" "") "pre.LayoutOfPre.RtPre",
    keyed (mappedAt "entry" "" "rdi" 208) "pre.LayoutOfPre.Mapped",
    .notChecked "pre.LayoutOfPre.toNat" "the ghost logBc is read from register rsi: it has no value to compare with",
    .notChecked "pre.LayoutOfPre.toNat#2" "the ghost logMem is read from register rdx: it has no value to compare with",
    .notChecked "pre.LayoutOfPre.Words6At" "needs layoutAtB: Words6At m.dmem (reg m rcx) rows",
    .notChecked "pre.LayoutOfPre.Regions" "needs regionsB: Regions σ m budget [(reg m rdi, 208), (reg m rcx, 48)]",
    atStop "entry" "pre.LayoutOfPre.le" (fun s ↦ decide (regNat s "rsi" ≤ 31)) (fun s ↦ s!"rsi = {regNat s "rsi"}") "logBc := rsi",
    atStop "entry" "pre.LayoutOfPre.le#2" (fun s ↦ decide (regNat s "rdx" ≤ 32)) (fun s ↦ s!"rdx = {regNat s "rdx"}") "logMem := rdx",
    atStop "entry" "pre.LayoutOfPre.forall" (fun s ↦ mappedAtB s (reg64 s "rcx") 48 && (List.range 6).all fun i ↦ decide (wordVal s (reg64 s "rcx" + BitVec.ofNat 64 (8 * i)) 8 ≤ 2 ^ 30)) (fun s ↦ s!"rcx = {regNat s "rcx"}") "rows := the 6 words at rcx",
    keyed (dfAt "entry" "") "pre.LayoutOfPre.df",
    keyed (rspModAt "entry" "" 16 8) "pre.LayoutOfPre.eq_hMod"] }

/-!
# C7.01:accepted

`DeploymentDraft.C7_01.AcceptedWitnessExists`. If the layout fragment ends well (state `m` at directive 69 of `prove_execution`, `m'` at 118), the build's arguments exist. Its premises are on the two states.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : BuildArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).
- `m' : MachineData`: the state at the second stop.

What the theorem claims besides (not premises; the states are not checked):

- ∃ w, build 1 a.fill a.run a.stackLayout = some w
-/

def w3C701Accepted : Row := Row.gid {
  id := "C7.01:accepted"
  thm := "DeploymentDraft.C7_01.AcceptedWitnessExists"
  work := ["C7.01"]
  stops := [atD "layout" proveCode 69,
    afterD "build" proveCode 118 "layout"]
  premises := [
    codeAt (symOf proveCode) "layout",
    .notChecked "LayoutOfFragOk" "needs a relation of two states: LayoutOfFragOk rt S σ proveLayoutOfLoc m m'",
    .notChecked "layout" "needs a check of this clause: a.layout = layoutRs m",
    .notChecked "At.ExecAt" "needs buildArgsAtB: ExecAt m'.dmem (exec m') a",
    .notChecked "At.ProgAt" "needs buildArgsAtB: ProgAt m'.dmem (program m') a.prog",
    .notChecked "At.BlocksAt" "needs buildArgsAtB: BlocksAt m'.dmem (blocks m') a.blocksBuf a.blocks",
    .notChecked "At.UsizeAt" "needs usizeAtB: UsizeAt m'.dmem (blocks m') a.blocksCap",
    .notChecked "At.LayoutAt" "needs layoutAtB: LayoutAt m'.dmem (layout m') a.layout",
    .notChecked "size" "needs the ghosts' values (read by their At-checks): a.blocks.size = a.trace.keccak.size",
    .notChecked "forall" "needs the ghosts' values (read by their At-checks): ∀ i < a.mem.len, (a.mem.cell i).count < a.run.span",
    .notChecked "forall#2" "needs the ghosts' values (read by their At-checks): ∀ i < a.bytecodeCount.size, a.bytecodeCount[i]! < a.run.span"] }

/-!
# C7.02:inputs

`DeploymentDraft.C7_02.BuildInputs`. The layout fragment (`m` at 69, `m'` at 118) delivers the execution, program and blocks that `BuildArgs.At` takes. The premises are on `m`, the state at 69.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : BuildArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `m : MachineData`: the state at the stop (the one that the checks read).
- `m' : MachineData`: the state at the second stop.

What the theorem claims besides (not premises; the states are not checked):

- a.At proveBuildLoc m' m'.dmem
-/

def w3C702Inputs : Row := Row.gid {
  id := "C7.02:inputs"
  thm := "DeploymentDraft.C7_02.BuildInputs"
  work := ["C7.02"]
  stops := [atD "layout" proveCode 69,
    afterD "build" proveCode 118 "layout"]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "layout",
    .notChecked "LayoutOfFragOk" "needs a relation of two states: LayoutOfFragOk rt S σ proveLayoutOfLoc m m'",
    .notChecked "ExecAt.CellsAt" "needs a check of this clause: CellsAt m.dmem (execAt m) a.mem a.pages a.pagesBuf",
    .notChecked "ExecAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (execAt m) a.pagesCap",
    .notChecked "ExecAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (execAt m) 32) a.urCap",
    .notChecked "ExecAt.UsizeAt#3" "needs usizeAtB: UsizeAt m.dmem (off (execAt m) 40) a.urBuf.toNat",
    .notChecked "ExecAt.UsizeAt#4" "needs usizeAtB: UsizeAt m.dmem (off (execAt m) 48) 0",
    .notChecked "ExecAt.TraceAt" "needs a check of this clause: TraceAt m.dmem (off (execAt m) 56) a.trace a.bytecodeCount a.counts",
    .notChecked "ExecAt.UsizeAt#5" "needs usizeAtB: UsizeAt m.dmem (off (execAt m) 280) a.cycles",
    .notChecked "ExecAt.UsizeAt#6" "needs usizeAtB: UsizeAt m.dmem (off (execAt m) 288) a.memUsed",
    .notChecked "ProgAt" "needs buildArgsAtB: ProgAt m.dmem (reg m rsi) a.prog",
    .notChecked "BlocksAt.VecAt" "needs vecAtB: VecAt m.dmem (reg m rcx) a.blocksBuf a.blocks.size",
    .notChecked "BlocksAt.forall" "needs wordAtB (exists: with the ghost word): ∀ (x : ℕ) (h : x < a.blocks.size) (l : ℕ) (hl : l < 25), WordAt m.dmem (off a.blocksBuf (200 * x + 8 * l)) …",
    .notChecked "UsizeAt.lt" "needs the ghosts' values (read by their At-checks): a.blocksCap < 2 ^ 64",
    .notChecked "UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (reg m rcx) (wordBytes a.blocksCap.toUInt64)",
    .notChecked "layout" "needs a check of this clause: a.layout = layoutRs m"] }

/-!
# C7.02

`DeploymentDraft.C7_02.FirstPowers`. From the build's start (directive 118 of `prove_execution`) to the powers' table at 339. The premises are on the state at 118.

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

- Eventually (step1 exe) (fun st => st.pc = addrOf (k + 339) ∧ (fun m m' => rspOf m' = rspOf m ∧ KsAt m'.dmem (reg m' r13) (gPowers a.run.span).toList ∧ a.At proveBuildLoc m m'.dmem ∧ ∃ σ' lines, (DispatchRt rt σ σ' pool wp c …
-/

def w3C702 : Row := Row.gid {
  id := "C7.02"
  thm := "DeploymentDraft.C7_02.FirstPowers"
  work := ["C7.02"]
  stops := [atD "build" proveCode 118]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "build",
    .notChecked "At.ExecAt" "needs buildArgsAtB: ExecAt m.dmem (exec m) a",
    .notChecked "At.ProgAt" "needs buildArgsAtB: ProgAt m.dmem (program m) a.prog",
    .notChecked "At.BlocksAt" "needs buildArgsAtB: BlocksAt m.dmem (blocks m) a.blocksBuf a.blocks",
    .notChecked "At.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (blocks m) a.blocksCap",
    .notChecked "At.LayoutAt" "needs layoutAtB: LayoutAt m.dmem (layout m) a.layout",
    .notChecked "liveIn" "needs liveInB: liveIn m",
    keyed (dfAt "build" "") "df",
    keyed (rspModAt "build" "" 16 0) "eq_hMod",
    keyed (rtPreAt "build" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "FragmentFrame.le" "needs a check of this clause: 8 ≤ (rspOf m).toNat",
    .notChecked "FragmentFrame.NoWrap" "needs ksAtB: NoWrap (rspOf m) frameBytes",
    .notChecked "FragmentFrame.Mapped" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem (rspOf m) frameBytes",
    .notChecked "FragmentFrame.forall" "needs a check of this clause: ∀ i < frameBytes + 8, ¬σ.own (off (rspOf m - 8#64) i) ∧ ¬InRegions (sc.regions T) (off (rspOf m - 8#64) i)",
    .notChecked "FragmentFrame.SharedApart" "needs sharedApartB: SharedApart σ S pool wp T cell sc ((rspOf m - 8#64, frameBytes + 8) :: frame m) m",
    .notChecked "FragmentFrame.GotApart" "needs regionsB: GotApart (rspOf m - 8#64) (frameBytes + 8)",
    .notChecked "FragmentFrame.forall#2" "needs a check of this clause: ∀ (p : BitVec 64), scratchRet m S p → ¬InRegions (sc.regions T) p",
    .notChecked "FragmentFrame.StackOffLive" "needs a check of this clause: StackOffLive σ (rspOf m - 8#64) (frameBytes + 8)",
    .notChecked "Or" "needs a relation of two states: BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m ∨ ColdAt I rt σ tb sc.off line m"] }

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
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! proveBalanceLabel ∧ (fun x m' => ∃ b, b.L = L ∧ ViewsAt a w q virtOut virtIn b m'.dmem ∧ b.InputsAt m' m'.dmem) m st.data ∨ AtStop st) { data := m, pc := addrOf (k + 3748) }
-/

def w3C709 : Row := Row.gid {
  id := "C7.09"
  thm := "DeploymentDraft.C7_09.ViewHandoff"
  work := ["C7.09"]
  stops := [atD "site" proveCode 3748]
  premises := [
    placedPremise "Placed" proveCode,
    codeAt (symOf proveCode) "site",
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
