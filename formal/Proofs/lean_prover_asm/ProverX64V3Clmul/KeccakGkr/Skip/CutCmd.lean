module

public import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public meta import Lean.Elab.Command

/-!
# `cut_lit`

`cut_lit name := t` evaluates the template `t` (compiled code, an untrusted oracle) and adds the
definition `name`, its literal value. A theorem then states, by a checked computation, that `t` (or
the chain that gives it) is `name`, so that later checks read the literal instead of computing it
again.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open Lean Elab Command Meta

/-- Adds the definition `name : CutT`, the literal value `v`; its words in chunks of 256, each a
definition `name.w<j>`, so that no literal list is too deep to compile. -/
public meta def addCutLit (name : Name) (v : CutT) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  liftTermElabM do
    let chunks := (List.range ((v.words.length + 255) / 256)).map fun j ↦
      (v.words.drop (256 * j)).take 256
    let mut names : Array Name := #[]
    for (c, j) in chunks.zipIdx do
      let nm := declName ++ .mkSimple s!"w{j}"
      addDecl (.defnDecl (mkDefinitionValEx nm [] (mkApp (mkConst ``List [0]) (mkConst ``NativeRustcX64.Write))
        (toExpr c) .abbrev .safe []))
      compileDecls #[nm]
      names := names.push nm
    let words ← mkAppM ``List.flatten
      #[← mkListLit (mkApp (mkConst ``List [0]) (mkConst ``NativeRustcX64.Write)) (names.toList.map mkConst)]
    let value := mkApp3 (mkConst ``CutT.mk) (toExpr v.regs) words (toExpr v.vregs)
    addDecl (.defnDecl (mkDefinitionValEx declName [] (mkConst ``CutT) value .abbrev .safe []))
    compileDecls #[declName]
    logInfo m!"cut_lit {declName}: {v.regs.length} registers, {v.words.length} words, {v.vregs.length} vector registers"

/-- `cut_lit name := t`: the definition `name`, the value of the template `t` as a literal. -/
syntax (name := cutLit) "cut_lit " ident " := " term : command

macro_rules
  | `(cut_lit $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverX64V3Clmul.KeccakGkr.Skip.addCutLit $(quote n.getId) ($t))

end ProverX64V3Clmul.KeccakGkr.Skip
