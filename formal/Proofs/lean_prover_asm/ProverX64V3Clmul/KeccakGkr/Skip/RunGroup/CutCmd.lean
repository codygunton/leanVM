module

public import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public meta import Lean.Elab.Command
public meta import Std.Data.HashMap
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Cut

/-!
# `cut_template`

`cut_template name := t`, `t : CutT` (a chain's end, `chainEndT ...`), evaluates `t` (compiled or
interpreted code, an untrusted oracle) and adds its value as a definition `name`, so that the checks
that read the template do not run the walks again. The template's words are definitions of `256`
words each, `name.w<j>`, and each value with four operations or more a definition `name.s<k>`, one
for equal values, so that no term is deep. Nothing is claimed of the value: a theorem that the walks
end at `name` checks it (`heavy_decide`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open Lean Elab Command Meta NativeRustcX64 NativeRustcX64.Sym

public meta section

/-- The definitions made so far, in order, and the name of each value's. -/
structure CutDefs where
  pre : Name
  defs : Array (Name × Expr) := #[]
  names : Std.HashMap Expr Name := {}

/-- A value's term and its number of operations, `0` for a definition's name. -/
abbrev CutE := StateM CutDefs (Expr × Nat)

/-- A term of `n` operations, or its definition's name if it has four or more. -/
def shareE (e : Expr) (n : Nat) : CutE := do
  if n < 4 then return (e, n)
  let g ← get
  if let some x := g.names[e]? then return (mkConst x, 0)
  let x := g.pre ++ .mkSimple s!"s{g.defs.size}"
  set { g with defs := g.defs.push (x, e), names := g.names.insert e x }
  return (mkConst x, 0)

mutual

/-- A value's term. -/
partial def cutSymE : Sym → CutE
  | .loadx r off idx n => do
    let (i, c) ← cutSymE idx
    shareE (mkApp4 (mkConst ``Sym.loadx) (toExpr r) (toExpr off) i (toExpr n)) (c + 1)
  | .bin op w a b => do
    let (a, c) ← cutSymE a
    let (b, d) ← cutSymE b
    shareE (mkApp4 (mkConst ``Sym.bin) (toExpr op) (toExpr w) a b) (c + d + 1)
  | .un op w a => do
    let (a, c) ← cutSymE a
    shareE (mkApp3 (mkConst ``Sym.un) (toExpr op) (toExpr w) a) (c + 1)
  | .tern op w a b c => do
    let (a, i) ← cutSymE a
    let (b, j) ← cutSymE b
    let (c, l) ← cutSymE c
    shareE (mkApp5 (mkConst ``Sym.tern) (toExpr op) (toExpr w) a b c) (i + j + l + 1)
  | .ite c a b => do
    let (c, i) ← cutSBoolE c
    let (a, j) ← cutSymE a
    let (b, l) ← cutSymE b
    shareE (mkApp3 (mkConst ``Sym.ite) c a b) (i + j + l + 1)
  | s => pure (toExpr s, 0)

/-- A boolean's term. -/
partial def cutSBoolE : SBool → CutE
  | .not b => do
    let (b, c) ← cutSBoolE b
    pure (mkApp (mkConst ``SBool.not) b, c)
  | .and a b => do
    let (a, c) ← cutSBoolE a
    let (b, d) ← cutSBoolE b
    pure (mkApp2 (mkConst ``SBool.and) a b, c + d)
  | .or a b => do
    let (a, c) ← cutSBoolE a
    let (b, d) ← cutSBoolE b
    pure (mkApp2 (mkConst ``SBool.or) a b, c + d)
  | .beq a b => do
    let (a, c) ← cutSBoolE a
    let (b, d) ← cutSBoolE b
    pure (mkApp2 (mkConst ``SBool.beq) a b, c + d)
  | .ite a b d => do
    let (a, i) ← cutSBoolE a
    let (b, j) ← cutSBoolE b
    let (d, l) ← cutSBoolE d
    pure (mkApp3 (mkConst ``SBool.ite) a b d, i + j + l)
  | .cmp op w a b => do
    let (a, c) ← cutSymE a
    let (b, d) ← cutSymE b
    pure (mkApp4 (mkConst ``SBool.cmp) (toExpr op) (toExpr w) a b, c + d)
  | .msb w a => do
    let (a, c) ← cutSymE a
    pure (mkApp2 (mkConst ``SBool.msb) (toExpr w) a, c)
  | b => pure (toExpr b, 0)

end

/-- A list literal. -/
def cutListE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc ↦ mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

/-- The template's term over `name.w<j>` and `name.s<k>`, their definitions added to the state. -/
def cutTE (n : Name) (T : CutT) : StateM CutDefs Expr := do
  let symT := mkConst ``Sym
  let wrT := mkConst ``Write
  let chunks := (List.range ((T.words.length + 255) / 256)).map fun j ↦ (T.words.drop (256 * j)).take 256
  let value (v : Sym) : StateM CutDefs Expr := do return (← cutSymE v).1
  let write (w : Write) : StateM CutDefs Expr := do
    return mkApp4 (mkConst ``Write.mk) (toExpr w.r) (toExpr w.off) (toExpr w.n) (← value w.v)
  let ws ← chunks.mapM fun c ↦ c.mapM write
  let symsT := mkApp (mkConst ``List [0]) symT
  let regs ← T.regs.mapM fun p ↦ do
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Reg64) symT (toExpr p.1) (← value p.2)
  let vregs ← T.vregs.mapM fun p ↦ do
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``RegMm) symsT (toExpr p.1)
      (cutListE symT (← p.2.mapM value))
  let names := (List.range chunks.length).map fun j ↦ n ++ .mkSimple s!"w{j}"
  modify fun g ↦ { g with defs := g.defs ++ ((names.zip ws).map fun (x, c) ↦ (x, cutListE wrT c)).toArray }
  let words := names.foldr (fun x acc ↦ mkApp3 (mkConst ``List.append [0]) wrT (mkConst x) acc)
    (cutListE wrT [])
  return mkApp3 (mkConst ``CutT.mk)
    (cutListE (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Reg64) symT) regs) words
    (cutListE (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``RegMm) symsT) vregs)

/-- Adds the definition `name` of the template `T`. -/
def addCutT (name : Name) (T : CutT) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ name
  if T.regs.isEmpty && T.words.isEmpty then throwError "cut_template {n}: the walks fail"
  let t0 ← IO.monoMsNow
  let (e, g) := (cutTE n T).run { pre := n }
  liftTermElabM do
    let ty (x : Name) : Expr := if (x.getString!.startsWith "w") then mkApp (mkConst ``List [0]) (mkConst ``Write)
      else mkConst ``Sym
    for (x, v) in g.defs do
      addDecl (.defnDecl (mkDefinitionValEx x [] (ty x) v .abbrev .safe []))
    addDecl (.defnDecl (mkDefinitionValEx n [] (mkConst ``CutT) e .abbrev .safe []))
    let t1 ← IO.monoMsNow
    compileDecls (g.defs.map (·.1))
    compileDecls #[n]
    let t2 ← IO.monoMsNow
    logInfo m!"cut_template {n}: {T.regs.length} registers, {T.words.length} words, {T.vregs.length} \
      vector registers; {g.defs.size} definitions, {t1 - t0} ms, compiled {t2 - t1} ms"

end

/-- `cut_template name := t`: the definition `name : CutT`, the value of `t` as a literal. -/
syntax (name := cutTemplate) "cut_template " ident " := " term : command

macro_rules
  | `(cut_template $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from
        ProverX64V3Clmul.KeccakGkr.Skip.addCutT $(quote n.getId) $t)

end ProverX64V3Clmul.KeccakGkr.Skip
