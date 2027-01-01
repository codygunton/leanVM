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

/-- `BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀` at the stop `stop`, every part checked (`buildPremise`, `BuildState.lean`), and the
runtime's invariant, which `BuildPre` takes and no run fixes (`buildPre_of`). -/
def buildPreK (stop : String) : List Premise := [
  buildPremise "BuildPre" stop,
  .notChecked "+ rt.Inv σ m₀.dmem" "free: rt.Inv, the runtime's invariant (a model choice, buildPre_of)"]

/-- `8 ≤ S`, `S` the thread's stack below RSP at `stop` (`buildStack`). -/
def stackK (key stop : String) : Premise :=
  atStop stop key (fun s ↦ decide (8 ≤ buildStack s)) (fun s ↦ s!"S = {buildStack s}") "S := buildStack"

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
    stackK "le" "build"] ++ buildPreK "build" ++ cutK "AtB" "pad" 1038 }

/-- **C7.03, the allocated windows** (`AllocatedWindows`): `BuildPre` at 118, the cut `c339` (`AtB … (PF …)`). -/
def w3C703Windows : Row := Row.gid {
  id := "C7.03:windows"
  thm := "DeploymentDraft.C7_03.AllocatedWindows"
  work := ["C7.03"]
  stops := [atD "build" proveCode 118, afterD "split" proveCode 339 "build"]
  premises := [placedPremise "Placed" proveCode, codeAt (symOf proveCode) "build"] ++ buildPreK "build" ++ cutK "AtB" "split" 339 ++ [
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
