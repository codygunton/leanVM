module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3BalKit
public import ProverX64V3Clmul.Runtime.RealRun.Blocks

/-!
# C8.06 and C8.07 on a record: `prove_balance`'s sides loop and the bytecode's share

The rows of the drafts `C8.06.lean` and `C8.07.lean`, on the entry of `prove_balance` (`BalanceInputs`, `BalancePool`,
`Contract/Bus/BalanceEntry.lean`), the `Decompose` modules (`PDec`, `cD`, `cJc`, `zSp`) and `C8Dec.lean` (`DecFits`), one definition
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
- `σ`: `Stop.σ` at `entry`; `a`: `balanceArgsOf` (`W3BalKit.lean`): the layout, the columns and the inputs' bytes read at `entry`, `a.ps`
  read at the eighth stack word (`psOf`); `g`: the cut's ghosts, not recorded.
- `m₀`: the state at `entry`; `st`: the state at the cut's stop; `s`, `j`: the side and the job of the arrival (the first: `s = 0`, `j = 0`).

What the theorems claim besides (not premises; the states are not checked): the head for side 3 with five claims, or `AllocStopIf (DecFits T a)`;
the return with the model's transcript and `BusProof`, or `AllocStopIf (DecFits T a)`; `mle_eval_par`'s entry with the return address 5274 or 5464
and `MleEvalParPre`, with no stop.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Commit.X64

@[expose] public section

namespace W3C8R

/-- `BusCalls rt S0 Sw (sc.tbs 0) cell sc.off` (`Bundles.lean`: `CodeAndRuntime`) at the stop `stop`: the prover's code placed (`ListPlaced`,
`MorePlaced`), `cell` the thread's `WORKER_ID`; the library's contracts are over all states; `RuntimeFits rt S0` is on the model's stack. -/
def busCallsK (stop : String) : List Premise := contractsOf "BusCalls.contracts" ++ [
  .notChecked "BusCalls.contracts.Contracts.RuntimeFits" "free: rt and S0, the C library's stack (RuntimeFits rt S0)",
  eqCellK "BusCalls.contracts.Contracts.eq_cell",
  atHost stop "BusCalls.code" (fun h _ ↦ letI : Host := h;
      ProverAsm.Statement.X64.proverFunctions.all (fun F ↦ placedB F.2) && ProverAsm.Statement.X64.proverFunctionsMain.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h;
      s!"not placed: {((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).filter fun F ↦ !placedB F.2).map (·.1)}")
    "the lists of P.10"]

/-- `BusCalls rt S0 Sw (sc.tbs 0) cell sc.off` as the module has it (`Contract/Bus/Rows/Balance.lean`). -/
def busCallsLandedK (stop : String) : List Premise := contractsOf "BusCalls.contracts" ++ [
  .notChecked "BusCalls.contracts.Contracts.RuntimeFits" "free: rt and S0, the C library's stack (RuntimeFits rt S0)",
  eqCellK "BusCalls.contracts.Contracts.eq_cell"] ++ W3C7R.listsPlacedK "BusCalls.list" "BusCalls.more" stop ++ [
  .notChecked "BusCalls.df" "a contract over all states (LibDf: the direction flag at a return)",
  .notChecked "BusCalls.worker" "free: Sw, a worker's stack"]

/-- The premises on the entry of `prove_balance`, at `entry`. The parts of `BalanceCall` stand beside them. -/
def balanceCallK : List Premise := [
  W3C7R.stackK "le" "entry" (W3C7R.budget + 73728) "busStack S0, S0 = rt.budget",
  .notChecked "budget" "free: rt.budget",
  .notChecked "off" "free: offS, chosen sc.off",
  .notChecked "BalanceCall.pre" "not checked as one: the checks with + have parts of it",
  .notChecked "BalanceCall.inputs" "not checked as one: the checks with + have parts of it",
  .notChecked "BalanceCall.tbs" "free: tb, chosen sc.tbs 0",
  .notChecked "BalanceCall.honest" "no check yet",
  .notChecked "BalanceCall.vtables" "no check yet",
  .notChecked "BalanceCall.threads" "no check yet",
  .notChecked "BalanceCall.proof" "no check yet",
  .notChecked "BalanceCall.inputsOff" "no check yet",
  .notChecked "BalanceCall.inputsGot" "no check yet",
  .notChecked "BalanceCall.vtablesOff" "no check yet",
  .notChecked "BalanceCall.bytecode" "no check yet",
  atHost "entry" "BalanceCall.inputsRo" (fun h s ↦ letI : Host := h; sepB [(argP s 4, 8 * argW s 5)]
      (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ threadRoRanges))
    (fun _ s ↦ s!"the bytecode's slice: {argW s 5} words at {argW s 4}") "of the inputs only the bytecode; a.L.bytecode.length := stackArg 5",
  .notChecked "BalanceCall.hole" "no check yet",
  .notChecked "BalanceCall.rcOff" "no check yet"]

/-- The `ProverState` at `prove_balance`'s entry: the eighth stack word. -/
def balancePs (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 64) 8)

/-- `preRs m₀ a`, `a.ps` read at `balancePs` (`psOf`): the stack arguments, the result, the `ProverState` and its blocks. -/
def balancePreRs (s : Stop) : List (BitVec 64 × Nat) :=
  (s.reg .rsp + 8#64, 64) :: (s.reg .rdi, 120) :: (balancePs s, ProverAsm.Statement.TranscriptTier.psSize) :: psBlocks s (balancePs s)

/-- `preRs m₀ a ++ [(rcAddr, rcSize)]`. -/
def balanceRegions [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  balancePreRs s ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]

/-- **`BalanceEntry rt S (s.σ R) a m₀`** by its parts, but `rt.Inv`, `S := buildStack`, `a.ps` read at `balancePs` (`psOf`). -/
def balanceEntryParts [Kraken.Labels] (R : Rec) (s : Stop) : List (String × Bool) :=
  let ps := balancePs s
  [("df", dfB s), ("align", decide ((s.reg .rsp).toNat % 16 = 8)), ("rt", rtPreB R s (buildStack s)), ("result", mappedAtB s (s.reg .rdi) 120),
   ("top", decide ((s.reg .rsp).toNat + 72 ≤ 2 ^ 64)), ("args", mappedAtB s (s.reg .rsp + 8#64) 64),
   ("ps: ProverStateAt", proverStateAtB R s ps), ("ps: no grind's challenge", (fsOf s ps).ground.isNone), ("ps: RcAt", rcAtB s),
   ("regions", regionsB R s (buildStack s) (balanceRegions s))]

/-- A premise on `a := balanceArgsOf` at `entry`, by its parts. -/
def balParts (key : String) (parts : Stop → List (String × Bool)) (ghosts : String) : Premise :=
  { name := key, stops := ["entry"], check := fun c ↦ c.at "entry" fun s ↦
      (verdictOf ((parts s).all (·.2)) (", ".intercalate ((parts s).filter (!·.2) |>.map (·.1))), ghosts ++ "; " ++ balText s) }

/-- `BalanceInputs rt S σ a m₀` and `BalancePool S σ T pool wp cell sc a m₀` at `entry`, `a := balanceArgsOf`: `BalanceEntry` with the
`ProverState` read at the eighth stack word, the inputs and the layout as `W3BalKit.lean` reads them, the tables, the pools' alignment, the
scratches off the stack. -/
def entryK : List Premise := [
  (onPool "BalanceInputs.toBalanceEntry" "entry" false (fun h R s ↦ letI : Host := h; (balanceEntryParts R s).all (·.2))
    fun h R s ↦ letI : Host := h; (balanceEntryParts R s).map fun p ↦ (s!"{p.1} (ps {(balancePs s).toNat}, S {buildStack s})", p.2)).partly
      "rt.Inv σ m₀.dmem of BalanceEntry's RtPre (free)",
  balParts "BalanceInputs.inputsAt" balInputsParts "a := balanceArgsOf: L, cols, colBufs read at entry (balLayout, balCols)",
  balParts "BalanceInputs.stable" balInputsParts
    "a.inputs := the bytes InputsAt reads (balInputs), so InputsAt on any d that agrees there is this check's; not proved by a lemma",
  balParts "BalanceInputs.bounded" balBoundedParts "L := balLayout",
  atStop "entry" "BalanceInputs.len" (fun s ↦ let n := argW s 5; decide (2 ^ LeanVM.Protocol.Verifier.busBits ≤ n) && n == 2 ^ Nat.log2 n)
    (fun s ↦ s!"bytecode length {argW s 5}, logBytecode {balLogBc s}") "logBytecode := log2 (stackArg 5) - busBits; bytecode := the words at stackArg 4",
  atStop "entry" "BalanceInputs.columns" (fun s ↦ decide (5 ≤ argW s 3)) (fun s ↦ s!"columns {argW s 3}") "cols := balCols, of length stackArg 3",
  balParts "BalanceInputs.built" (fun s ↦ [("each block's table among the columns", balBuiltB s)])
    "heights, rows := the first block of each table (balLayout_built: the first clause by them)",
  atHost "entry" "BalanceInputs.tables" (fun h s ↦ letI : Host := h; tablesAtB s (buildStack s) ProverAsm.Statement.Bus.balanceRodata)
    (fun _ s ↦ s!"S {buildStack s}") "S := buildStack",
  { name := "BalanceInputs.regionsRo", stops := ["entry"], check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ letI : Host := h
      let S := buildStack s; let rs := balancePreRs s ++ balBlockRanges s
      let ts := ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata
      let bad := (rs.filter fun r ↦ !regionsB c.rcd s S [r]).map fun r ↦ (r.1.toNat, r.2)
      let badT := (ts.filter fun t ↦ !(regionsB c.rcd s S [t] && rs.all fun r ↦ apartB t.1 t.2 r.1 r.2)).map fun t ↦ (t.1.toNat, t.2)
      (verdictOf (regionsRoAtB c.rcd s S rs ts)
        s!"regions {rs.map fun r ↦ (r.1.toNat, r.2)}; alone failing {bad}; pairwise {regionsB c.rcd s S rs}; tables failing {badT}",
        s!"S := buildStack {S}; balanceBlocks of balLayout's sides") },
  atHost "entry" "BalanceInputs.pools" (fun h _ ↦ letI : Host := h; let ps := ProverAsm.Contract.Bus.Balance.balancePools; ps.all fun s ↦ ps.all fun t ↦ s.1 == t.1 || apartB (addrOf s.1) s.2.length (addrOf t.1) t.2.length)
    (fun h _ ↦ letI : Host := h; s!"{ProverAsm.Contract.Bus.Balance.balancePools.map fun t ↦ (t.1, (addrOf t.1).toNat)}"),
  atStop "entry" "BalanceInputs.spansWrap" (fun s ↦ noWrapB (BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 56) 8)) 96)
    (fun s ↦ s!"stackArg 7 = {wordVal s (s.reg .rsp + BitVec.ofNat 64 56) 8}") "stackArg m₀ 7: the word at RSP + 56",
  atStop "entry" "BalanceInputs.ownersWrap" (fun s ↦ noWrapB (BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 48) 8)) 72)
    (fun s ↦ s!"stackArg 6 = {wordVal s (s.reg .rsp + BitVec.ofNat 64 48) 8}") "stackArg m₀ 6: the word at RSP + 48",
  { name := "BalanceInputs.apart", stops := ["entry"], check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ letI : Host := h
      let ps := balApartParts c.rcd s (buildStack s) (balancePreRs s)
      (verdictOf (ps.all (·.2)) (", ".intercalate ((ps.filter (!·.2)).map (·.1)) ++ "; " ++ balApartText c.rcd s (buildStack s) (balancePreRs s)),
        "a.inputs := balInputs; S := buildStack") },
  poolReadyPremise "BalancePool.ready" "entry",
  onPool "BalancePool.shared" "entry" true (fun h R s ↦ letI : Host := h; fits s.dataRegions && sharedApartB R s (buildStack s) (balancePreRs s) [])
    (fun h R s ↦ letI : Host := h; [("StartReady", startReadyB R s)] ++ eachArea (fun r ↦ sharedApartB R s (buildStack s) [r] []) (balancePreRs s)),
  onPool "BalancePool.scratch" "entry" false (fun h _ s ↦ letI : Host := h; scratchPreB s (balancePreRs s))
    fun h _ s ↦ letI : Host := h; eachArea (fun r ↦ scratchPreB s [r]) (balancePreRs s),
  onPool "BalancePool.offStack" "entry" false (fun h _ s ↦ letI : Host := h; offStackB s (buildStack s) (s.scratches.regions s.threadCount))
    fun h _ s ↦ letI : Host := h; eachArea (fun r ↦ offStackB s (buildStack s) [r]) (s.scratches.regions s.threadCount)]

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

/-- The rows on landed texts: the entry, the code placed and its bytes at `entry`, `BusCalls`. The checks of the entry's parts and of a cut stand beside the premises. -/
def landedK (ps : List Premise) : List Premise :=
  busCallsLandedK "entry" ++ balanceCallK ++ [placedPremise "Placed" leafCode, codeAt (symOf leafCode) "entry"] ++ W3C7R.beside (entryK ++ ps)

/-- What the two rows on drafts share: the entry, the code placed and its bytes at `entry`, `BusCalls`. -/
def commonK : List Premise :=
  entryK ++ busCallsK "entry" ++ [placedPremise "Placed" leafCode, codeAt (symOf leafCode) "entry",
    W3C7R.stackK "le" "entry" (W3C7R.budget + 2464) "S0 + fsz (S0 = rt.budget = 2048, fsz = 2464: Balance/Cuts.lean)"]

end W3C8R

open W3C8R

/-- **C8.06, the sides loop** (`DecompositionLoop`): the entry `m₀` and the loop's head (4805, the first arrival: side 0). -/
def w3C806 : Row := Row.gid {
  id := "C8.06"
  thm := "ProverAsm.Contract.Bus.Rows.DecompositionLoop"
  work := ["C8.06"]
  stops := [entryStop leafCode, afterD "head" leafCode 4805 "entry"]
  premises := landedK (cutK "At2" "head" 4805) }

/-- **C8.06:mle, the call of the evaluator at 5273** (`DecompositionMleCall`): the first arrival (side 0, job 0). -/
def w3C806Mle : Row := Row.gid {
  id := "C8.06:mle"
  thm := "DeploymentDraft.C8_06.DecompositionMleCall"
  draft := true
  work := ["C8.06"]
  stops := [entryStop leafCode, afterD "call" leafCode 5273 "entry"]
  premises := commonK ++ [
    .notChecked "le#2" "free: Sm, the evaluator's stack (Sm + fsz + 8 ≤ S)",
    { name := "lt", stops := [], check := fun _ ↦ (.holds, "s = 0: the first arrival at 5273 is side 0's first job") }] ++ cutK "At2" "call" 5273 }

/-- **C8.07, the suffix** (`BytecodeShareReturn`): the entry `m₀` and the loop's fall-through at 5321 (`C8Dec.cDone`, the three sides done). -/
def w3C807 : Row := Row.gid {
  id := "C8.07"
  thm := "ProverAsm.Contract.Bus.Rows.BytecodeShareReturn"
  work := ["C8.07"]
  stops := [entryStop leafCode, afterD "done" leafCode 5321 "entry"]
  premises := landedK (cutK "At2" "done" 5321) }

/-- **C8.07:slot, the public-slot MLE** (`PublicSlotMleCall`): the entry `m₀` and Share's cut at 5456 (`zSp`). -/
def w3C807Slot : Row := Row.gid {
  id := "C8.07:slot"
  thm := "DeploymentDraft.C8_07.PublicSlotMleCall"
  draft := true
  work := ["C8.07"]
  stops := [entryStop leafCode, afterD "cut" leafCode 5456 "entry"]
  premises := commonK ++ [.notChecked "le#2" "free: Sm, the evaluator's stack (Sm + fsz + 8 ≤ S)"] ++ cutK "At2" "cut" 5456 ++ [
    regLt "cut" "+ At2.p: the slot (RDI, ghost 162) is one of the 16 bytecode columns" "rdi" 16] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
