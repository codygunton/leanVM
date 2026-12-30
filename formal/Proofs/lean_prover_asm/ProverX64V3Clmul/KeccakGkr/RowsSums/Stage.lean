module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Terms
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Edge
public meta import Lean.Elab.Command
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Terms

/-!
# The edge between two cuts of an inlined product

The code between two cuts computes with limbs only, so the next cut's ghosts from `200` on are what the leaf's state has at their places (`mkσ`).
`stageOk` checks the edge with these ghosts and gives their terms (`stepTab`). `rows_tab` puts a computed table into a definition, as a literal, and `rows_sig` the ghosts of an edge; the
kernel checks it in the edge's theorem.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A ghost of `B` from `lo` on and the value at its place, unless they are the same. -/
def pick (lo j : Nat) (v : Sym) : Option (Nat × Sym) := if lo ≤ j then (if v = .var j then none else some (j, v)) else none

/-- **The ghosts of `B` from `lo` on, from the leaf's state `S`**: by their place in `B`'s registers, vector registers and words. -/
def mkσG (lo : Nat) (B : Cut2) (S : SState) : List (Nat × Sym) :=
  (B.regs.filterMap fun p ↦ match p.2 with
    | .var j => (S.reg p.1).bind (pick lo j)
    | _ => none) ++
  ((B.vregs.flatMap fun p ↦ match S.vreg p.1 with
    | some ls => p.2.zipIdx.filterMap fun q ↦ match q.1 with
      | .var j => pick lo j (vlaneAt ls q.2)
      | _ => none
    | none => []) ++
  (B.words.filterMap fun w ↦ match w.v with
    | .var j => (overlapS w.r w.off w.n S).bind fun u ↦ pick lo j u.v
    | _ => none))

/-- The next cut's ghosts between the cuts of an inlined product. -/
def mkσ : Cut2 → SState → List (Nat × Sym) := mkσG 200

/-- **An edge between two cuts with the same `p` regions**: its check with `mkσ`'s ghosts, and their terms, `eB`. -/
def stageOk (D : Nat → List Term) (nm : List (Nat × List Nat)) (gs : List Nat) (A B : Cut2) (p : Nat) (S : SState)
    (lim lim' : List (Nat × Nat × Nat)) (eA eB : Tab) : Bool :=
  (mkσ B S).all (fun q ↦ decide (200 ≤ q.1)) && edgeC (mkσ B S) A B p S lim lim' [] && decide (stepTab D nm (mkσ B S) gs eA = some eB)

/-- The terms at `B` after the walk from `A` to it. -/
def tabOf (code : List Directive) (cuts : List Nat) (D : Nat → List Term) (nm : List (Nat × List Nat)) (gs : List Nat) (A B : Cut2) (eA : Tab) :
    Option Tab := match run code (jumpTable code) cuts A.i A.S with
  | some [lf] => stepTab D nm (mkσ B lf.S) gs eA
  | _ => none

end

public meta section

open Lean Elab Command Meta

/-- Adds the definition `name : ty := v`, `v` a literal. -/
def addLit {α : Type} [ToExpr α] (name : Name) (v : Option α) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some t := v | throwError "rows_lit {declName}: no value"
  liftTermElabM do
    addDecl (.defnDecl (mkDefinitionValEx declName [] (toTypeExpr α) (toExpr t) .abbrev .safe []))
    compileDecls #[declName]

end

/-- `rows_tab name := t`, `t : Option Tab`: the definition `name`, the table `t` computes. -/
syntax (name := rowsTab) "rows_tab " ident " := " term : command

macro_rules
  | `(rows_tab $n := $t) => `(#eval show Lean.Elab.Command.CommandElabM Unit from
      ProverX64V3Clmul.KeccakGkr.RowsSums.addLit (α := ProverX64V3Clmul.KeccakGkr.RowsSums.Tab) $(Lean.quote n.getId) ($t))

/-- `rows_sig name := σ`: the definition `name`, the ghosts `σ` computes. -/
syntax (name := rowsSig) "rows_sig " ident " := " term : command

macro_rules
  | `(rows_sig $n := $t) => `(#eval show Lean.Elab.Command.CommandElabM Unit from
      ProverX64V3Clmul.KeccakGkr.RowsSums.addLit (α := List (Nat × NativeRustcX64.Sym)) $(Lean.quote n.getId) (some ($t)))

end ProverX64V3Clmul.KeccakGkr.RowsSums
