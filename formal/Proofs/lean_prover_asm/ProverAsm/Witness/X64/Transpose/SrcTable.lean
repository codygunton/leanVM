module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Transpose.Stage
public meta import Lean.Elab.Command

/-!
# `src_table`: a leaf's source table, checked one row at a time

`src_table name := S, base, r, lo, stride` computes (compiled code, an untrusted oracle) the
source table of the leaf `S`: row `z` the sources of the 64 bits of its frame word at
`base + 8 z`, each a word index from `lo` (words `stride` bytes apart, in region `r`) and a bit.
It adds the literal table `name`; for each row `z`, the theorems `name.shape_z` (`RowShape`) and
`name.row_z_k` for `k < 8` (`ChunkOk`, bits `8 k` to `8 k + 7` of the word), each checked by the
kernel alone, so that each check evaluates eight bits of one word's form and its memory stays
small; and `name.ok : TabOk S base r lo stride name`, their conjunction.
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
    unless RowShape (tab.getD z []) && (List.range 8).all (fun k ↦
        ChunkOk S base r lo stride z k (tab.getD z [])) do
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
    let lit := mkNatLit
    let tru := mkConst ``Bool.true
    for z in List.range 64 do
      let rowE ← mkAppM ``List.getD
        #[tabE, lit z, mkApp (mkConst ``List.nil [0]) (toTypeExpr (Nat × Nat))]
      let pz := (mkApp P (lit z)).headBeta
      let shapeName := declName ++ .mkSimple s!"shape_{z}"
      let shapeTy ← mkEq (← mkAppM ``RowShape #[rowE]) tru
      let shapePf ← mkEqRefl tru
      addDecl (.thmDecl { name := shapeName, levelParams := [], type := shapeTy, value := shapePf })
      let Q := pz.appArg!.appFn!.appArg!
      let mut accK := mkApp (mkConst ``allBelow_zero) Q
      for k in List.range 8 do
        let r0 ← IO.monoMsNow
        let chunkName := declName ++ .mkSimple s!"row_{z}_{k}"
        let lhs ← mkAppM ``ChunkOk
          #[sE, lit base, lit r, lit lo, lit stride, lit z, lit k, rowE]
        let type ← mkEq lhs tru
        let value ← mkEqRefl tru
        addDecl (.thmDecl { name := chunkName, levelParams := [], type, value })
        worst := max worst ((← IO.monoMsNow) - r0)
        accK := mkApp4 (mkConst ``allBelow_succ) Q (lit k) accK (mkConst chunkName)
      let rowPf :=
        mkApp4 (mkConst ``And.intro) pz.appFn!.appArg! pz.appArg! (mkConst shapeName) accK
      acc := mkApp4 (mkConst ``allBelow_succ) P (lit z) acc rowPf
    let t1 ← IO.monoMsNow
    addDecl (.thmDecl { name := declName ++ `ok, levelParams := [], type := okTy, value := acc })
    logInfo m!"src_table {declName}: 64 rows; kernel checks {t1 - t0} ms, the slowest chunk {worst} ms"

/-- `src_table name := S, base, r, lo, stride`: the source table of the leaf `S`, its 64 rows'
theorems and `name.ok`, checked by the kernel. -/
syntax (name := srcTable) "src_table " ident " := " term ", " num ", " num ", " num ", " num :
  command

macro_rules
  | `(src_table $n := $s, $b, $r, $lo, $st) =>
    -- The table's literal is deep for the compiler.
    `(set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in
      #eval show Lean.Elab.Command.CommandElabM Unit from
        ProverAsm.Witness.X64.Transpose.addSrcTable $(quote n.getId) $(quote s.raw.reprint.get!)
          ($s) $b $r $lo $st)

/-- Adds `name.z : f z = true` for each `z < n`, each checked by the kernel alone, and
`name : AllBelow (fun z ↦ f z = true) n`, their conjunction. -/
public meta def addBelow (name : Name) (src : String) (n : Nat) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "decide_below: cannot parse the term: {e}"
  liftTermElabM do
    let f ← instantiateMVars (← Term.elabTermAndSynthesize stx
      (← mkArrow (mkConst ``Nat) (mkConst ``Bool)))
    let tru := mkConst ``Bool.true
    let P ← withLocalDeclD `z (mkConst ``Nat) fun z ↦ do mkLambdaFVars #[z] (← mkEq (mkApp f z) tru)
    let t0 ← IO.monoMsNow
    let mut acc := mkApp (mkConst ``allBelow_zero) P
    for z in List.range n do
      let zName := declName ++ .mkSimple s!"r{z}"
      let type ← mkEq (mkApp f (mkNatLit z)) tru
      let value ← mkEqRefl tru
      addDecl (.thmDecl { name := zName, levelParams := [], type, value })
      acc := mkApp4 (mkConst ``allBelow_succ) P (mkNatLit z) acc (mkConst zName)
    let t1 ← IO.monoMsNow
    let type := mkApp2 (mkConst ``AllBelow) P (mkNatLit n)
    addDecl (.thmDecl { name := declName, levelParams := [], type, value := acc })
    logInfo m!"decide_below {declName}: {n} checks; kernel checks {t1 - t0} ms"

/-- `decide_below name := f, n` (`f : Nat → Bool`): `name : AllBelow (fun z ↦ f z = true) n`, one
kernel check per `z`, so that each check's memory stays small. -/
syntax (name := decideBelow) "decide_below " ident " := " term ", " num : command

macro_rules
  | `(decide_below $n := $f, $k) =>
    `(set_option maxHeartbeats 0 in
      #eval show Lean.Elab.Command.CommandElabM Unit from
        ProverAsm.Witness.X64.Transpose.addBelow $(quote n.getId) $(quote f.raw.reprint.get!) $k)

end ProverAsm.Witness.X64.Transpose
