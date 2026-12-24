module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import Lean.Elab.Command
public meta import ProverAsm.Witness.X64.Transpose.Stage

/-!
# Source tables of a transpose's stages, and their chunked checks

- `src_table name := t`: the definition `name : SrcTab`, the value of `t` (computed by compiled
  code, an untrusted oracle) as a literal. The command only produces data: it adds, by `addDecl`,
  one safe `def` of a literal number (no theorem, no axiom, no compiled override), which the kernel
  checks as any definition. Nothing trusts its value: every fact about the table is a theorem the
  kernel checks (the chunks' checks compare it with the leaf's sources).
- `src_chunks name := t`: the theorems `name_0`, ..., `name_7`, `t k = true` for each chunk `k`
  (`t` a partial application of `ChunkOk`), each its own kernel check (`decide +kernel`), and
  `name : ∀ k < 8, t k = true`.
-/

namespace ProverAsm.Witness.X64.Transpose

open Lean Elab Command

/-- Adds the definition `name : SrcTab := v`, `v` a literal. -/
public meta def addSrcTab (name : Name) (v : SrcTab) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  liftTermElabM do
    addDecl (.defnDecl (mkDefinitionValEx declName [] (mkConst ``SrcTab) (toExpr v) .abbrev .safe []))
    compileDecls #[declName]

/-- `src_table name := t`, `t : SrcTab`: the definition `name`, `t`'s value as a literal. -/
syntax (name := srcTable) "src_table " ident " := " term : command

macro_rules
  | `(src_table $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverAsm.Witness.X64.Transpose.addSrcTab $(quote n.getId) ($t))

/-- `src_chunks name := t`, `t : Nat → Bool`: `name_k : t k = true` for `k < 8`, each by
`decide +kernel`, and `name : ∀ k < 8, t k = true`. -/
syntax (name := srcChunks) "src_chunks " ident " := " term : command

macro_rules
  | `(src_chunks $n := $t) => do
    let ks := (List.range 8).toArray
    let ids := ks.map fun k ↦ mkIdentFrom n (n.getId.appendAfter s!"_{k}")
    let mut cmds : Array (TSyntax `command) := #[]
    for (k, id) in ks.zip ids do
      cmds := cmds.push (← `(public theorem $id : $t $(quote k) = true := by decide +kernel))
    cmds := cmds.push (← `(public theorem $n : ∀ k < 8, $t k = true :=
      ProverAsm.Witness.X64.Transpose.chunks8 (P := fun k ↦ $t k = true)
        $(ids[0]!) $(ids[1]!) $(ids[2]!) $(ids[3]!) $(ids[4]!) $(ids[5]!) $(ids[6]!) $(ids[7]!)))
    return mkNullNode cmds

end ProverAsm.Witness.X64.Transpose
