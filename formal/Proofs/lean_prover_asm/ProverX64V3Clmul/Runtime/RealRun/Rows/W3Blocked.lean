module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit

/-!
# Wave 3 rows whose statements cannot be compiled here (C7.01:stackLog, C7.03 to C7.07, C8.06, C8.07)

`run.py premises` needs the compiled statement. These drafts do not compile on this tree, so their rows have no keys: the premise names are the texts'
hypotheses, `run.py complete` refuses them ("no source declares it" or "its module is not compiled"), and they have not passed.

- C7.03 to C7.07 (`ArithFillAtBuildCall` …): the drafts import `ProverAsm.Layout.X64.Build.D2Run`, `Link4` and `S4`, which are on `a-u9b`, not on main.
- C8.06, C8.07 (`DecompositionLoop` …): they import `ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop` and `Share`, which are on `a-balC2`, not on main.
- C7.01:stackLog (`StackSizeAgrees`, `C11.beyond.lean`): it imports `ProverEnd.Complete` (package `prover_end`), not built with this package.

Each row has the stops of its text, its `placedAt` premises, `needs <check>` for each state premise and `contract` for each relation of states. They are in the list of rows so
that the missing ones show; the three groups above are what a later change (a merge of the branch, a build of the module) can key.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

/-- **C7.01:stackLog** (`StackSizeAgrees`, `drafts/targets/C11.beyond.lean`): a statement of the model alone. -/
def w3C701StackLog : Row := Row.gid {
  id := "C7.01:stackLog"
  thm := "ProverFv.Drafts.C11Beyond.StackSizeAgrees"
  work := ["C7.01"]
  stops := []
  premises := [
    model "ValidInput x" "a statement on the model: an input of the end theorem",
    model "StartProgram x program" "a statement on the model: the shim's program of the input",
    model "SerialRun x program m y es" "a statement on the model: the serial walk's end",
    model "x.execution = .ok t" "a statement on the model: the execution of Exec.execute",
    model "Free v (the callees of the model's run)" "a statement on the model: chosen"] }

/-- **C7.03, carve and pad** (`CarveAndPad`): `BuildPre` at 118; `SegD2 …` at the cut of 1552 is the conclusion. -/
def w3C703 : Row := Row.gid {
  id := "C7.03"
  thm := "DeploymentDraft.C7_03.CarveAndPad"
  work := ["C7.03"]
  stops := [atD "build" proveCode 118]
  premises := provePlaced "build" ++ [
    atStop "build" "8 ≤ S" (fun s ↦ decide (8 ≤ buildStack s)) (fun s ↦ s!"S = {buildStack s}") "S := buildStack"] ++
    buildPre "build" "BuildPre" }

/-- **C7.03, the allocated windows** (`AllocatedWindows`): `BuildPre` at 118 and the state at 339. -/
def w3C703Windows : Row := Row.gid {
  id := "C7.03:windows"
  thm := "DeploymentDraft.C7_03.AllocatedWindows"
  work := ["C7.03"]
  stops := [atD "build" proveCode 118, afterD "powers" proveCode 339 "build"]
  premises := provePlaced "build" ++
    buildPre "build" "BuildPre" ++ [
    { name := "rspOf m = rspOf m₀ (m at 339, m₀ at 118)", stops := ["build", "powers"], check := fun c ↦ c.at "build" fun s ↦ c.at "powers" fun s' ↦
        (verdictOf (s'.reg .rsp == s.reg .rsp) s!"rsp {s'.reg .rsp} and {s.reg .rsp}", "") },
    contract "∃ σ' lines, DispatchRt rt σ σ' pool wp cell T sc [] lines m₀ m (the pool's contract over the powers' dispatch)",
    { name := "KsAt m.dmem (reg m .r13) (gPowers a.run.span).toList (at 339)", stops := ["build", "powers"], check := fun c ↦ c.at "build" fun s ↦ c.at "powers" fun s' ↦
        (verdictOf (noWrapB (s'.reg .r13) (8 * spanOf s) && fits s'.dataRegions && powersB s' LeanVM.Parameters.g (spanOf s) 1 (s'.reg .r13)) s!"r13 {s'.reg .r13}", s!"a.run.span = {spanOf s}") }] }

/-- **C7.04, the state's prefix** (`StatePrefixReturn`): `BuildPre` at 118 and the state at the S3 cut, taken as 1552 ([INFERENCE]: the draft's `c3` is not on main). -/
def w3C704 : Row := Row.gid {
  id := "C7.04"
  thm := "DeploymentDraft.C7_04.StatePrefixReturn"
  work := ["C7.04"]
  stops := [atD "build" proveCode 118, afterD "carved" proveCode 1552 "build"]
  premises := provePlaced "build" ++
    buildPre "build" "BuildPre" ++ [
    contract "At2 k m₀ 8 (OutB …) (fun _ _ => False) c3 (P3W (RunD …) …) g st (the state st at the S3 cut: its registers, frame words and regions, with the ghost g)"] }

/-- **C7.05, the ARITH fills** (`ArithFillAtBuildCall`). -/
def w3C705 : Row := Row.gid (fillRow "C7.05" "DeploymentDraft.C7_05.ArithFillAtBuildCall" "t < 2 (0 = XOR, 1 = MUL)" [0, 1])
/-- **C7.06, SET, DEREF, JUMP** (`SetDerefJumpAtBuildCall`). -/
def w3C706 : Row := Row.gid (fillRow "C7.06" "DeploymentDraft.C7_06.SetDerefJumpAtBuildCall" "2 ≤ t ≤ 4" [2, 3, 4])
/-- **C7.07, KECCAK** (`KeccakFillAtBuildCall`). -/
def w3C707 : Row := Row.gid (fillRow "C7.07" "DeploymentDraft.C7_07.KeccakFillAtBuildCall" "t = 5 (KECCAK)" [5])

/-- **C8.06, the sides loop** (`DecompositionLoop`): `prove_balance`'s entry `m₀`, and the loop's head (4805, the first arrival: side 0). -/
def w3C806 : Row := Row.gid {
  id := "C8.06"
  thm := "DeploymentDraft.C8_06.DecompositionLoop"
  work := ["C8.06"]
  stops := [entryStop leafCode, afterD "head" leafCode 4805 "entry"]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "rt S T pool wp sc σ a (m₀ is the entry's state)" "the model's: chosen; a read at the entry",
    contract "At2 k m₀ fsz (Out σ S pool wp T sc a m₀) (Hp σ m₀) (cD 0) (PDec rt S σ m₀ a 0) g st (st at the head, side 0: the cut's registers, frame words and regions, the invariant PDec)"] }

/-- **C8.06:mle, the call of the evaluator at 5273** (`DecompositionMleCall`): the first arrival (side 0, job 0). -/
def w3C806Mle : Row := Row.gid {
  id := "C8.06:mle"
  thm := "DeploymentDraft.C8_06.DecompositionMleCall"
  work := ["C8.06"]
  stops := [entryStop leafCode, afterD "call" leafCode 5273 "entry"]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "s < 3, j: the side and the job of the arrival (the first arrival: s = 0, j = 0)" "the model: chosen; the later arrivals are nth > 1",
    model "rt S Sm T pool wp cell sc σ a" "the model's: chosen",
    contract "At2 k m₀ fsz (Out σ S pool wp T sc a m₀) (Hp σ m₀) (cJc s) (PJc rt S σ m₀ a s j) g st (st at the call: the cut's registers, frame words, regions, the invariant PJc)"] }

/-- **C8.07, the suffix** (`BytecodeShareReturn`): the entry `m₀` and the loop's head at the fourth arrival (side 3). -/
def w3C807 : Row := Row.gid {
  id := "C8.07"
  thm := "DeploymentDraft.C8_07.BytecodeShareReturn"
  work := ["C8.07"]
  stops := [entryStop leafCode, afterDn "head3" leafCode 4805 "entry" 4]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "rt S T pool wp sc σ a" "the model's: chosen",
    contract "At2 k m₀ fsz (Out σ S pool wp T sc a m₀) (Hp σ m₀) (cD 3) (PDec rt S σ m₀ a 3) g st (st at the head, side 3: the loop's completion)"] }

/-- **C8.07:slot, the public-slot MLE** (`PublicSlotMleCall`): the entry `m₀` (for the bytecode's stack argument) and the cut at 5456. -/
def w3C807Slot : Row := Row.gid {
  id := "C8.07:slot"
  thm := "DeploymentDraft.C8_07.PublicSlotMleCall"
  work := ["C8.07"]
  stops := [entryStop leafCode, afterD "cut" leafCode 5456 "entry"]
  premises :=
    placedAt "Placed Bus.LeafProveBalance.code k" leafCode (symOf leafCode) "entry" ++ [
    model "rt S T pool wp cell sc a ζ" "the model's: chosen; ζ is read at the cut (rbx, length at least r15)",
    regLt "cut" "slot = rdi" "rdi" 16,
    needs "(reg m .r15).toNat ≤ ζ.length" "esAtB at rbx gives ζ; its length is the frame's",
    needs "EsAt m.dmem (reg m .rbx) ζ" "esAtB",
    needs "KsAt m.dmem (off bc (8 * slot * n)) (publicCols a.L.bytecode.toArray slot).toList (bc = stackArg m₀ 4, n = bytecode.length >>> busBits)" "ksAtB at the bytecode's slot"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
