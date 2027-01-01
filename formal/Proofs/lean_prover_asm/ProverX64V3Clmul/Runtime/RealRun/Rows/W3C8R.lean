module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R

/-!
# Wave 3, C8.06 and C8.07 on a record: `prove_balance`'s sides loop and the bytecode's share

The rows of `drafts/targets/C8.06.lean` and `C8.07.lean` as re-targeted to main's split entry (`BalanceInputs`, `BalancePool`,
`Contract/Bus/BalanceEntry.lean`) with the ported `Decompose` modules (`PDec`, `cD`, `cJc`, `zSp`) and `C8Dec.lean` (`DecFits`), one definition
each, with the premises of their statements by key (`run.py premises CONSTANT`; the drafts compile by `run.py draft`, with `Bundles.lean`).

Each statement has `prove_balance`'s entry `m₀` (stop `entry`), the prover's code and the runtime's contracts (`BusCalls`), and the state at a cut
of the function: the sides loop's head `cD 0` at 4805, its fall-through `cDone` at 5321, a job's call `cJc s` at 5273, or a `Public` slot `zSp` at 5456. What a
run shows of the cut: the place. The ghosts `g` and the cut's facts (`PDec`, `PJc`, `PZp`) are not recorded, so the cut's other clauses are not
checked.

The variables, and how each is read from the record:

- `rt`: the model's runtime: `rt.budget` free; `S`: all of the thread's stack below RSP at `entry` (`buildStack`); `S0`: the library's stack,
  2048 where a bound names it (`W3C7R.budget`); `Sw`, `Sm`: the workers' and the evaluator's stacks: free.
- `T`, `pool`, `wp`, `sc`: the pool at `entry` (`Pool.lean`); `cell`: `sc.tbs 0 + addrOf workerIdDtpoffLabel`.
- `k`: where the code is placed on the record's host (`placeOf`).
- `σ`: `Stop.σ` at `entry`; `a`: a ghost, not read (no check builds `BalanceArgs`); `g`: the cut's ghosts, not recorded.
- `m₀`: the state at `entry`; `st`: the state at the cut's stop; `s`, `j`: the side and the job of the arrival (the first: `s = 0`, `j = 0`).

What the theorems claim besides (not premises; the states are not checked): the head for side 3 with five claims, or `AllocStopIf (DecFits T a)`;
the return with the model's transcript and `BusProof`, or `AllocStopIf (DecFits T a)`; `mle_eval_par`'s entry with the return address 5274 or 5464
and `MleEvalParPre`, with no stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

namespace W3C8R

/-- `BusCalls rt S0 Sw (sc.tbs 0) cell sc.off` (`Bundles.lean`: `CodeAndRuntime`) at the stop `stop`: the prover's code placed (`ListPlaced`,
`MorePlaced`), `cell` the thread's `WORKER_ID`; the library's contracts are over all states; `RuntimeFits rt S0` is on the model's stack. -/
def busCallsK (stop : String) : List Premise := contractsOf "BusCalls.contracts" ++ [
  .notChecked "BusCalls.contracts.Contracts.RuntimeFits" "free: rt and S0, the C library's stack (RuntimeFits rt S0)",
  atHost stop "BusCalls.contracts.Contracts.eq_cell" (fun h s ↦ letI : Host := h; mappedAtB s (s.tbs 0 + addrOf workerIdDtpoffLabel) 8)
    (fun h s ↦ letI : Host := h; s!"cell = {(s.tbs 0 + addrOf workerIdDtpoffLabel).toNat} is not mapped") "cell := the thread's WORKER_ID, by the program's DTPOFF",
  atHost stop "BusCalls.code" (fun h _ ↦ letI : Host := h;
      ProverAsm.Statement.X64.proverFunctions.all (fun F ↦ placedB F.2) && ProverAsm.Statement.X64.proverFunctionsMain.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h;
      s!"not placed: {((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).filter fun F ↦ !placedB F.2).map (·.1)}")
    "the lists of P.10"]

/-- `BalanceInputs rt S σ a m₀` and `BalancePool S σ T pool wp cell sc a m₀` at `entry`: the entry's registers and frame as C8.02's row checks
`BalanceEntry`; what needs `a`'s values (no check builds `BalanceArgs`), the `ProverState` or the regions is open. -/
def entryK : List Premise := [
  keyed (dfAt "entry" "") "+ BalanceEntry.df",
  keyed (rspModAt "entry" "" 16 8) "+ BalanceEntry.align",
  onPool "+ BalanceEntry.rt" "entry" false (fun h R s ↦ letI : Host := h; rtPreB R s (buildStack s))
    fun _ _ s ↦ [(s!"rtPreB, rsp {s.reg .rsp}, S {buildStack s}", false)],
  keyed (mappedAt "entry" "" "rdi" 120) "+ BalanceEntry.result",
  keyed (rspTopAt "entry" 72) "+ BalanceEntry.top",
  keyed (frameRangeAt "entry" "" 8 64) "+ BalanceEntry.args",
  .notChecked "BalanceInputs.toBalanceEntry" "needs proverStateAtB (ps: PsPre σ (ofNat 64 (stackArg m₀ 8)) a.ps m₀.dmem) and regionsB (regions: Regions σ m₀ S (preRs m₀ a ++ [(rcAddr, rcSize)])); df, align, rt, result, top, args: the + BalanceEntry lines",
  .notChecked "BalanceInputs.inputsAt" "needs balanceInputsAtB: a.InputsAt m₀ m₀.dmem",
  .notChecked "BalanceInputs.stable" "needs balanceInputsAtB: a.InputsAt from the inputs' bytes alone",
  .notChecked "BalanceInputs.bounded" "needs a's layout (not read): LayoutBounded a.L",
  .notChecked "BalanceInputs.len" "needs a's layout (not read): a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits",
  .notChecked "BalanceInputs.columns" "needs a's columns (not read): 5 ≤ a.cols.length",
  .notChecked "BalanceInputs.built" "needs a's layout (not read): LayoutBuilt a.L a.cols.length",
  .notChecked "BalanceInputs.tables" "needs tablesAtB: TablesAt m₀ S balanceRodata",
  .notChecked "BalanceInputs.regionsRo" "needs regionsRoB: RegionsRo σ m₀ S (preRs m₀ a ++ balanceBlocks m₀ a) (tableRegions balanceRodata)",
  .notChecked "BalanceInputs.pools" "needs the host's labels of balancePools: each 8-aligned",
  atStop "entry" "BalanceInputs.spansWrap" (fun s ↦ noWrapB (BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 56) 8)) 96)
    (fun s ↦ s!"stackArg 7 = {wordVal s (s.reg .rsp + BitVec.ofNat 64 56) 8}") "stackArg m₀ 7: the word at RSP + 56",
  .notChecked "BalanceInputs.apart" "needs a's inputs (not read): off the entry's regions, the runtime's, the stack; mapped",
  poolReadyPremise "BalancePool.ready" "entry",
  .notChecked "BalancePool.shared" "needs sharedApartB on preRs m₀ a (a's ProverState regions, not read)",
  .notChecked "BalancePool.scratch" "needs scratchPreB on preRs m₀ a (a's ProverState regions, not read)",
  .notChecked "BalancePool.offStack" "needs offStackB on the workers' scratches at the entry's S"]

/-- A cut `At2 k m₀ fsz Out H A P g st` of `prove_balance` under the key `K` at the stop `stop`, at directive `d`: the place by the stop, the rest
needs the cut's ghosts `g`, which the record does not have. -/
def cutK (K stop : String) (d : Nat) : List Premise := [
  atHost stop s!"{K}.pc" (fun h s ↦ letI : Host := h; match @placeOf h leafCode with
      | some k => decide (s.pc = (Host.addrOf (k + d)).toBitVec.toNat) | none => false)
    (fun _ s ↦ s!"pc = {s.pc}") s!"k := placeOf prove_balance, i := {d}",
  .notChecked s!"{K}.fixed" "needs the cut's ghosts g (the entry's RSP and stack arguments), not recorded",
  .notChecked s!"{K}.wf" "needs the cut's ghosts g: its regions well formed",
  .notChecked s!"{K}.m" "needs the cut's ghosts g: the registers and words of the cut",
  .notChecked s!"{K}.kept" "a relation of two states (m₀ at entry, st at the cut): data memory kept",
  .notChecked s!"{K}.frame" "a relation of two states: memory changed only in the cut's dirty ranges, the heap part or the outer memory",
  .notChecked s!"{K}.outer" "needs the cut's ghosts g: its regions",
  .notChecked s!"{K}.born" "needs the cut's ghosts g: its born regions",
  .notChecked s!"{K}.p" "needs the cut's ghosts g and the model's run (w, β, ζ, the claims, the forms, the transcript)"]

/-- What the four rows share: the entry, the code placed and its bytes at `entry`, `BusCalls`. -/
def commonK : List Premise :=
  entryK ++ busCallsK "entry" ++ [placedPremise "Placed" leafCode, codeAt (symOf leafCode) "entry",
    W3C7R.stackK "le" "entry" (W3C7R.budget + 2464) "S0 + fsz (S0 = rt.budget = 2048, fsz = 2464: Balance/Cuts.lean)"]

end W3C8R

open W3C8R

/-- **C8.06, the sides loop** (`DecompositionLoop`): the entry `m₀` and the loop's head (4805, the first arrival: side 0). -/
def w3C806 : Row := Row.gid {
  id := "C8.06"
  thm := "DeploymentDraft.C8_06.DecompositionLoop"
  work := ["C8.06"]
  stops := [entryStop leafCode, afterD "head" leafCode 4805 "entry"]
  premises := commonK ++ cutK "At2" "head" 4805 }

/-- **C8.06:mle, the call of the evaluator at 5273** (`DecompositionMleCall`): the first arrival (side 0, job 0). -/
def w3C806Mle : Row := Row.gid {
  id := "C8.06:mle"
  thm := "DeploymentDraft.C8_06.DecompositionMleCall"
  work := ["C8.06"]
  stops := [entryStop leafCode, afterD "call" leafCode 5273 "entry"]
  premises := commonK ++ [
    .notChecked "le#2" "free: Sm, the evaluator's stack (Sm + fsz + 8 ≤ S)",
    { name := "lt", stops := [], check := fun _ ↦ (.holds, "s = 0: the first arrival at 5273 is side 0's first job") }] ++ cutK "At2" "call" 5273 }

/-- **C8.07, the suffix** (`BytecodeShareReturn`): the entry `m₀` and the loop's fall-through at 5321 (`C8Dec.cDone`, the three sides done). -/
def w3C807 : Row := Row.gid {
  id := "C8.07"
  thm := "DeploymentDraft.C8_07.BytecodeShareReturn"
  work := ["C8.07"]
  stops := [entryStop leafCode, afterD "done" leafCode 5321 "entry"]
  premises := commonK ++ cutK "At2" "done" 5321 }

/-- **C8.07:slot, the public-slot MLE** (`PublicSlotMleCall`): the entry `m₀` and Share's cut at 5456 (`zSp`). -/
def w3C807Slot : Row := Row.gid {
  id := "C8.07:slot"
  thm := "DeploymentDraft.C8_07.PublicSlotMleCall"
  work := ["C8.07"]
  stops := [entryStop leafCode, afterD "cut" leafCode 5456 "entry"]
  premises := commonK ++ [.notChecked "le#2" "free: Sm, the evaluator's stack (Sm + fsz + 8 ≤ S)"] ++ cutK "At2" "cut" 5456 ++ [
    regLt "cut" "+ At2.p: the slot (RDI, ghost 162) is one of the 16 bytecode columns" "rdi" 16] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
