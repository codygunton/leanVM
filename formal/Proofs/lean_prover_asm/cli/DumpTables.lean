import Lean
import Bridge.ProverAsm.Statement.Keccak.Contracts
import Bridge.ProverAsm.Statement.Commit.X64
import Bridge.ProverAsm.Statement.Whir.X64
import Bridge.ProverAsm.Statement.Bus.Layout
import Bridge.ProverAsm.Statement.Build.X64
import ProverX64V3Clmul.Shim.Contracts
import ProverX64V3Clmul.Shim.Start.Callees
import ProverAsm.Runtime.FinishSite

/-!
# `dump-tables`

`lake exe dump-tables` prints every read-only table list the statement states, one line per table: the list's name, the
label, `tableAlign` of the label, the byte count and the bytes in hex, tab-separated. `Bridge/rustc_prover/ingest/
rodata-closure.py --tables` compares them with the pinned assembly's data under each Kraken.label! (`rodata.sh`). The lists are
those `rodata-contracts.json` names; one the config names and this file does not fails the check.

It also prints the relative jump tables (`.long target - table`) the proofs state as hypotheses, one line each:
`@jt`, the hypothesis, the table's label, the number of targets and the targets in order, space-separated:

* every `RelJtAt d jt targets` with closed `jt` and `targets` in the type or value of a declaration of the scanned
  modules (`relJtSites%`, read from the elaborated declarations);
* `HintsJtAt` (`hintsJtLabel`, `hintsJtTargets`), `ProgramNew.JumpTablesOk` (each of `ProgramNew.jumpTables`) and
  `JTEntryAt` (`fixupsJT`, `fixupsArm` up to its first empty label);
* `DecodeOp.TableAt` and `JumpTableAt`, which state their targets as directive indices of the function's code
  (`armAt`, `jumpTargets`): each target is the label of that directive of the ingested `code`, else `?directive<i>`,
  which the check rejects.

Then a line `@jtlabel`, the label and a declaration naming it, for every string literal `.LJTI…` in the type or value
of a declaration of the scanned modules (`jtLabels%`). The check fails on such a label that no `@jt` line states.
The scanned modules are the statement's (`Bridge.ProverAsm`) and the proofs' (`ProverX64V3Clmul`, `ProverAsm`) that
this file imports, not the ingested code. A theorem's proof is not scanned.
-/

open ProverAsm.Statement

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

def dump (name : String) (ts : List (Label × List UInt8)) : IO Unit :=
  for t in ts do
    IO.println s!"{name}\t{t.1}\t{tableAlign t.1}\t{t.2.length}\t{String.join (t.2.map hexByte)}"

/-- A jump table a hypothesis `src` states: its label and its targets in order. -/
def dumpJt (src : String) (jt : String) (targets : List String) : IO Unit :=
  IO.println s!"@jt\t{src}\t{jt}\t{targets.length}\t{" ".intercalate targets}"

/-- The label of directive `i` of `code`, else `?directive<i>`. -/
def labelAt {I : Type _} {C : Type _} (code : List (Kraken.Directive I C)) (i : Nat) : String :=
  match code[i]? with
  | some (.label l) => l
  | _ => s!"?directive{i}"

section Scan
open Lean Meta Elab Term

/-- The modules the scans read: the statement's and the proofs', not the ingested code. -/
def scannedModule (m : Name) : Bool :=
  m.getRoot == `ProverX64V3Clmul || m.getRoot == `ProverAsm || (`Bridge.ProverAsm).isPrefixOf m

/-- The subterms of `e` that satisfy `p`, each distinct subterm visited once. -/
partial def subterms (p : Expr → Bool) (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun s ↦ (s.1.insert e, if p e then s.2.push e else s.2)
  match e with
  | .app f x => subterms p f; subterms p x
  | .lam _ t b _ | .forallE _ t b _ => subterms p t; subterms p b
  | .letE _ t v b _ => subterms p t; subterms p v; subterms p b
  | .mdata _ b | .proj _ _ b => subterms p b
  | _ => pure ()

/-- Each scanned declaration's name and the subterms of its type and, for a definition, its value that satisfy `p`. -/
def scan (p : Expr → Bool) : MetaM (Array (Name × Expr)) := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless scannedModule mods[i.toNat]! do continue
    let es := match ci with
      | .defnInfo d => #[ci.type, d.value]
      | _ => #[ci.type]
    for e in es do
      let ((), (_, hits)) := (subterms p e).run ({}, #[])
      for h in hits do out := out.push (n, h)
  return out.qsort fun a b ↦ a.1.toString < b.1.toString

/-- `[(declaration, jt, targets), …]`: the distinct closed `jt` and `targets` of a `RelJtAt _ _ jt targets` in the
scanned declarations. -/
elab "relJtSites%" : term => do
  let sites ← scan (·.isAppOfArity ``ProverX64V3Clmul.Shim.RelJtAt 4)
  let mut seen : Std.HashSet (Expr × Expr) := {}
  let mut items := #[]
  for (n, e) in sites do
    let args := e.getAppArgs
    let jt := args[2]!
    let ts := args[3]!
    -- a lemma about any table (its `jt` or `targets` a bound variable) states none
    let closed (x : Expr) := !x.hasLooseBVars && !x.hasFVar && !x.hasMVar
    unless closed jt && closed ts do continue
    if seen.contains (jt, ts) then continue
    seen := seen.insert (jt, ts)
    items := items.push (← mkAppM ``Prod.mk #[mkStrLit n.toString, ← mkAppM ``Prod.mk #[jt, ts]])
  let ty ← mkAppM ``Prod #[mkConst ``String, ← mkAppM ``Prod #[mkConst ``String, ← mkAppM ``List #[mkConst ``String]]]
  mkListLit ty items.toList

/-- `[(label, declaration), …]`: each string literal `.LJTI…` of the scanned declarations, with the first declaration
naming it. -/
elab "jtLabels%" : term => do
  let hits ← scan (fun | .lit (.strVal s) => s.startsWith ".LJTI" | _ => false)
  let mut seen : Std.HashSet String := {}
  let mut items := #[]
  for (n, e) in hits do
    let .lit (.strVal s) := e | continue
    if seen.contains s then continue
    seen := seen.insert s
    items := items.push (← mkAppM ``Prod.mk #[mkStrLit s, mkStrLit n.toString])
  mkListLit (← mkAppM ``Prod #[mkConst ``String, mkConst ``String]) items.toList

end Scan

def relJtSites : List (String × String × List String) := relJtSites%

def jtLabels : List (String × String) := jtLabels%

def main : IO UInt32 := do
  dump "keccakFTables" Keccak.keccakFTables
  dump "firstNonceTables" Keccak.firstNonceTables
  dump "hashManyTables" Keccak.hashManyTables
  dump "linearTables" Keccak.linearTables
  dump "twiddleTables" Commit.X64.twiddleTables
  dump "standardTables" Commit.X64.standardTables
  dump "runLayersTables" Commit.X64.runLayersTables
  dump "transformTables" Commit.X64.transformTables
  dump "commitTables" Commit.X64.commitTables
  dump "oodTables" Commit.X64.oodTables
  dump "foldRowsTables" Whir.X64.foldRowsTables
  dump "recTables" Whir.X64.recTables
  dump "openTables" Whir.X64.openTables
  dump "calleeTables" Whir.X64.calleeTables
  dump "foldRowsTables" Whir.X64.foldRowsTables
  dump "gkrRodata" Bus.gkrRodata
  dump "eqRodata" Bus.eqRodata
  dump "productsRodata" Bus.productsRodata
  dump "tableRodata" Bus.tableRodata
  dump "balanceRodata" Bus.balanceRodata
  dump "productsIntoRodata" Bus.productsIntoRodata
  dump "buildTables" Build.X64.buildTables
  dump "blockLanesTables" Build.X64.blockLanesTables
  dump "runRodata" Build.X64.runRodata
  dump "clmulRodata" Bus.clmulRodata
  dump "layoutConsts" Bus.layoutConsts
  dump "squareRodata" Bus.squareRodata
  dump "stateDerivedRodata" Bus.stateDerivedRodata
  dump "tablesRodata" Bus.tablesRodata
  dump "flushesRodata" Bus.flushesRodata
  dump "flushesArithRodata" Bus.flushesArithRodata
  dump "unwrittenCellTables" Build.X64.unwrittenCellTables
  dump "tableFillTables" Build.X64.tableFillTables
  dump "keccakPaddingTables" Build.X64.keccakPaddingTables
  dump "keccakWindowsTables" Build.X64.keccakWindowsTables
  for (src, jt, ts) in relJtSites do dumpJt src jt ts
  dumpJt (toString ``ProverX64V3Clmul.Shim.HintsJtAt) ProverX64V3Clmul.Shim.hintsJtLabel
    ProverX64V3Clmul.Shim.hintsJtTargets
  for t in ProverX64V3Clmul.Shim.ProgramNew.jumpTables do
    dumpJt (toString ``ProverX64V3Clmul.Shim.ProgramNew.JumpTablesOk) t.1 t.2
  dumpJt (toString ``ProverAsm.Runtime.JTEntryAt) ProverAsm.Runtime.fixupsJT
    (((List.range 64).map ProverAsm.Runtime.fixupsArm).takeWhile (· != ""))
  dumpJt (toString ``ProverX64V3Clmul.Shim.DecodeOp.TableAt) ProverX64V3Clmul.Shim.DecodeOp.tableLabel
    (ProverX64V3Clmul.Shim.DecodeOp.armAt.map (labelAt ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code))
  dumpJt (toString ``ProverX64V3Clmul.Shim.JumpTableAt) ProverX64V3Clmul.Shim.jumpTableLabel
    (ProverX64V3Clmul.Shim.jumpTargets.map (labelAt ProverX64V3Clmul.Prove.LeanvmProverProve.code))
  for (l, src) in jtLabels do IO.println s!"@jtlabel\t{l}\t{src}"
  return 0
