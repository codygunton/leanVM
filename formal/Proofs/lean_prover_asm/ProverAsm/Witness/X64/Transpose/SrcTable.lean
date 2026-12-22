module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Transpose.Stage
public meta import Lean.Elab.Command

/-!
# `src_table`: a leaf's source table, checked one row at a time

`src_table name := S, base, r, lo, stride` computes (compiled code, an untrusted oracle) the
source table of the leaf `S`: row `z` the sources of the 64 bits of its frame word at
`base + 8 z`, each a word index from `lo` (words `stride` bytes apart, in region `r`) and a bit.
It adds the literal table `name`, the theorems `name.row_0` to `name.row_63`
(`RowOk S base r lo stride z (name.getD z []) = true`), each checked by the kernel alone, so that
each check evaluates one word's form, and `name.ok : TabOk S base r lo stride name`, their
conjunction.
-/

namespace ProverAsm.Witness.X64.Transpose

open Lean Elab Command Meta NativeRustcX64.Sym

/-- A row of a leaf's source table, as the oracle computes it. -/
public meta def srcRow (S : SState) (base lo stride z : Nat) : List (Nat × Nat) :=
  (wordSrcs S (base + 8 * z)).map fun
    | some (_, o', c') => ((o' - lo) / stride, c')
    | none => (0, 0)

/-- Adds the table `name` of the leaf `S` (the term `src`), its rows' theorems and `name.ok`. -/
public meta def addSrcTable (name : Name) (src : String) (S : SState) (base r lo stride : Nat) :
    CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let tab := (List.range 64).map (srcRow S base lo stride)
  for z in List.range 64 do
    unless RowOk S base r lo stride z (tab.getD z []) do
      throwError "src_table {declName}: a bit of word {z} has no single source"
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "src_table: cannot parse the term: {e}"
  liftTermElabM do
    let sE ← instantiateMVars (← Term.elabTermAndSynthesize stx (mkConst ``SState))
    let rowTy := toTypeExpr (List (Nat × Nat))
    addDecl (.defnDecl (mkDefinitionValEx declName [] (mkApp (mkConst ``List [0]) rowTy)
      (toExpr tab) .abbrev .safe []))
    compileDecls #[declName]
    let tabE := mkConst declName
    let okTy ← mkAppM ``TabOk #[sE, mkNatLit base, mkNatLit r, mkNatLit lo, mkNatLit stride, tabE]
    let some unfolded ← unfoldDefinition? okTy | throwError "src_table: TabOk does not unfold"
    let P := unfolded.appFn!.appArg!
    let t0 ← IO.monoMsNow
    let mut acc := mkApp (mkConst ``allBelow_zero) P
    let mut worst := 0
    for z in List.range 64 do
      let r0 ← IO.monoMsNow
      let rowName := declName ++ .mkSimple s!"row_{z}"
      let rowE ← mkAppM ``List.getD
        #[tabE, mkNatLit z, mkApp (mkConst ``List.nil [0]) (toTypeExpr (Nat × Nat))]
      let lhs ← mkAppM ``RowOk
        #[sE, mkNatLit base, mkNatLit r, mkNatLit lo, mkNatLit stride, mkNatLit z, rowE]
      let type ← mkEq lhs (mkConst ``Bool.true)
      let value ← mkEqRefl (mkConst ``Bool.true)
      addDecl (.thmDecl { name := rowName, levelParams := [], type, value })
      worst := max worst ((← IO.monoMsNow) - r0)
      acc := mkApp4 (mkConst ``allBelow_succ) P (mkNatLit z) acc (mkConst rowName)
    let t1 ← IO.monoMsNow
    addDecl (.thmDecl { name := declName ++ `ok, levelParams := [], type := okTy, value := acc })
    logInfo m!"src_table {declName}: 64 rows; kernel checks {t1 - t0} ms, the slowest row {worst} ms"

/-- `src_table name := S, base, r, lo, stride`: the source table of the leaf `S`, its 64 rows'
theorems and `name.ok`, checked by the kernel. -/
syntax (name := srcTable) "src_table " ident " := " term ", " num ", " num ", " num ", " num :
  command

macro_rules
  | `(src_table $n := $s, $b, $r, $lo, $st) =>
    -- The table's literal is deep for the compiler.
    `(set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in #eval show Lean.Elab.Command.CommandElabM Unit from
        ProverAsm.Witness.X64.Transpose.addSrcTable $(quote n.getId) $(quote s.raw.reprint.get!)
          ($s) $b $r $lo $st)

end ProverAsm.Witness.X64.Transpose
