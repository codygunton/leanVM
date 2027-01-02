module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Elf.Heavy
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Std.Data.HashMap

/-!
# `heavy_decide`, the heavy-check tactic

The prover's proofs close their heavy decidable goals (a symbolic run of a block, a concrete table) with one tactic,
`heavy_decide`, which has two modes, chosen by the option `proverAsm.kernelChecks` (`Elf.Heavy`, which also sets the
mode of the symbolic executor's commands `sym_walk`, `sym_part` and `sym_block`):

- development (`false`): native evaluation, as `native_decide`, which compiles the decision procedure and trusts the
  compiler (an auxiliary axiom per use, stating the evaluated fact). When the procedure does not compile or its
  evaluation fails (a `noncomputable` definition, one that `meta` code cannot reach, an external declaration with no
  native implementation), `decide +kernel` decides the goal, and an information message says why. A goal that native
  evaluation finds false fails;
- kernel (`true`): `decide +kernel`, which the kernel evaluates, with only Lean's three standard axioms.

The package sets the option in its `leanOptions`, so it is in Lake's traces: a module built in one mode never
satisfies a build in the other. `lake-build.py --kernel-checks` builds the package in kernel mode, in its own build
directory; the nightly job does, and the gate before a merge to an upstream branch. `escape-scan.py` allows
`native_decide` and native evaluation only in this file and the symbolic executor's commands.

`#guard_axioms c` checks `c`'s axioms in the mode of the build: Lean's three (`propext`, `Classical.choice`,
`Quot.sound`) in kernel mode; in development mode also the auxiliary axioms of native evaluation, one per use, named
`<decl>._native.native_decide.ax_<k>` (`heavyAux`). `heavy_decide`, the symbolic executor's commands and a stray
`native_decide` share those names, so the guard does not tell them apart: `escape-scan.py` (no `native_decide`
outside this file) and the kernel mode (the three axioms exactly) catch a stray one. The guard is a convenience next to
the proof; `run/axioms.sh` is the authority on the package's axioms.

Two tactics check an equation of literals in the kernel without evaluating a decision procedure, in both modes:

- `kernel_rfl` closes `a = b` by `rfl`, which only the kernel checks;
- `mem_by_index` closes `a ∈ L` and `∀ x ∈ A, x ∈ B`, for closed lists: it finds each element's index in the terms
  of the list here (an untrusted search), and the kernel checks `L[i]? = some a` by `rfl`. A `decide` of such a
  membership compares the elements with their derived equality, and on labels the kernel builds each string's bytes
  and compares them byte by byte; `rfl` compares two literals.
-/

public meta section

open Lean Elab Tactic Meta in
/-- Closes a decidable goal: by `decide +kernel` when `proverAsm.kernelChecks` is set, else by native evaluation
(`Elf.nativeDecideProof`), or by `decide +kernel` when native evaluation does not compile or run. -/
elab "heavy_decide" : tactic => do
  unless proverAsm.kernelChecks.get (← getOptions) do
    let g ← getMainGoal
    -- As `native_decide`: the local definitions unfolded (`zetaReduce`), so that only a goal with a hypothesis falls back.
    let p ← g.withContext do
      let p ← instantiateMVars (← g.getType)
      if p.hasFVar then zetaReduce p else pure p
    let s ← saveState
    let r ← try pure (Except.ok (← Elf.nativeDecideProof p)) catch e => pure (Except.error e)
    match r with
    | .ok (some prf) => g.assign prf; replaceMainGoal []; return
    | .ok none => throwError "heavy_decide: native evaluation finds the proposition false{indentExpr p}"
    | .error e =>
      s.restore
      logInfo m!"heavy_decide: no native evaluation, the kernel decides: {e.toMessageData}"
  evalTactic (← `(tactic| decide +kernel))

open Lean in
/-- Whether `n` is an auxiliary axiom of `native_decide`: `<decl>._native.native_decide.ax_<k>`, as
`Lean.Meta.nativeEqTrue` names it by `mkAuxDeclName` (also `ax`, or `ax_<k>_<l>...` with nested indices), private
in a module. -/
def heavyAux (n : Name) : Bool :=
  match privateToUserName n with
  | .str (.str (.str p "_native") "native_decide") last => !p.isAnonymous && isAx last
  | _ => false
where
  /-- `ax`, or `ax_` and indices joined by `_`. -/
  isAx (s : String) : Bool :=
    s == "ax" || (s.startsWith "ax_" && ((s.drop 3).toString.splitOn "_").all fun i => !i.isEmpty && i.all Char.isDigit)

/-- `#guard_axioms c`: fails unless `c` depends on `propext`, `Classical.choice` and `Quot.sound` at most and, in
development mode, `heavyAux`'s axioms. -/
syntax (name := guardAxioms) "#guard_axioms " ident : command

open Lean Elab Command in
@[command_elab guardAxioms] def elabGuardAxioms : CommandElab := fun stx => do
  let kernel := proverAsm.kernelChecks.get (← getOptions)
  for c in ← liftCoreM <| realizeGlobalConstWithInfos stx[1] do
    let bad := (← collectAxioms c).filter fun a =>
      ![``propext, ``Classical.choice, ``Quot.sound].contains a && (kernel || !heavyAux a)
    unless bad.isEmpty do
      throwError m!"'{c}' depends on axioms beyond the mode's ({if kernel then "kernel" else "development"}): \
        {bad.qsort Name.lt |>.toList}"

open Lean Elab Tactic Meta in
/-- Closes `a = b` by `rfl`, which only the kernel checks. -/
elab "kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let some (α, a, _) := ty.eq? | throwError "kernel_rfl: not an equality"
  if ty.hasMVar || ty.hasFVar then throwError "kernel_rfl: the statement is not closed"
  g.assign (mkConst (← mkAuxLemma [] ty (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)))

end

public section

/-- The elements of `A` are those of `B` at the indexes `is`. -/
theorem ProverAsm.forall_mem_of_idx {α : Type _} {A B : List α} (is : List Nat) (h : A.map some = is.map fun i ↦ B[i]?) :
    ∀ x ∈ A, x ∈ B := by
  induction A generalizing is with
  | nil => intro x hx; cases hx
  | cons a A ih =>
    cases is with
    | nil => cases h
    | cons i is =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_of_getElem? h.1.symm
      · exact ih is h.2 x hx

/-- A check of a list from `i` on, as the check of `k` elements and of the rest: a long `decide` of `L.all p` split into
declarations of their own, each of which the kernel forgets before the next. -/
theorem ProverAsm.all_drop_of {α : Type _} {p : α → Bool} {L : List α} (i k : Nat)
    (h1 : ((L.drop i).take k).all p = true) (h2 : (L.drop (i + k)).all p = true) : (L.drop i).all p = true := by
  rw [← List.take_append_drop k (L.drop i), List.all_append, h1, Bool.true_and, List.drop_drop]
  first | exact h2 | (rw [Nat.add_comm]; exact h2)

end

public meta section

namespace ProverAsm.MemByIndex
open Lean Meta Elab Tactic

/-- The elements of a closed list, by weak head normal forms. -/
partial def listElems (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← whnfD e
  match_expr e with
  | List.cons _ h t => listElems t (acc.push h)
  | List.nil _ => return acc
  | _ => throwError "mem_by_index: not a list literal: {e}"

/-- The string first in a pair, if it has one. -/
def key (e : Expr) : MetaM (Option String) := do
  match (← whnfD e).getAppFnArgs with
  | (``Prod.mk, #[_, _, k, _]) => match ← whnfD k with
    | .lit (.strVal s) => return some s
    | _ => return none
  | _ => return none

/-- The list and the element of a membership `x ∈ L`. -/
def memArgs? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Membership.mem, #[_, _, _, L, x]) => some (L, x)
  | _ => none

/-- A list's elements, with the first index of each term and, when asked, the strings first in them. -/
structure Table where
  elems : Array Expr
  first : Std.HashMap Expr Nat
  keys : Option (Array (Option String)) := none

def Table.of (L : Expr) : MetaM Table := do
  let es ← listElems L
  let mut first : Std.HashMap Expr Nat := {}
  for h : i in [:es.size] do
    unless first.contains es[i] do first := first.insert es[i] i
  return { elems := es, first }

/-- The index of `a` in the list: the same term, else a term that unifies at reducible transparency, else the first
pair with the same string first. The kernel checks the element there. -/
def Table.find (t : Table) (a : Expr) : MetaM (Nat × Table) := do
  let a ← instantiateMVars a
  if let some i := t.first[a]? then return (i, t)
  for h : i in [:t.elems.size] do
    if ← withReducible (isDefEq a t.elems[i]) then return (i, t)
  let t ← match t.keys with
    | some _ => pure t
    | none => do pure { t with keys := some (← t.elems.mapM key) }
  if let some k ← key a then
    if let some i := t.keys.get!.findIdx? (· == some k) then return (i, t)
  throwError "mem_by_index: no element of the list is {a}"

/-- A closed proof term of `ty`, by `rfl` checked by the kernel alone. -/
def rflLemma (ty : Expr) : MetaM Expr := do
  let ty ← instantiateMVars ty
  if ty.hasMVar || ty.hasFVar then throwError "mem_by_index: the statement is not closed: {ty}"
  let some (_, lhs, _) := ty.eq? | throwError "mem_by_index: not an equality: {ty}"
  return mkConst (← mkAuxLemma [] ty (← mkEqRefl lhs))

end ProverAsm.MemByIndex

open Lean Elab Tactic Meta ProverAsm.MemByIndex in
/-- Closes `a ∈ L` or `∀ x ∈ A, x ∈ B`, the lists closed: the index of each element is found here in the lists'
terms, and the kernel checks `L[i]? = some a` by `rfl` (`ProverAsm.forall_mem_of_idx` for all of `A` at once). -/
elab "mem_by_index" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  match ty with
  | .forallE _ α (.forallE _ hA body _) _ =>
    let (some (A, x), some (B, y)) := (memArgs? hA, memArgs? body)
      | throwError "mem_by_index: the goal is not `∀ x ∈ A, x ∈ B`"
    unless x == .bvar 0 && y == .bvar 1 && !A.hasLooseBVars && !B.hasLooseBVars do
      throwError "mem_by_index: the goal is not `∀ x ∈ A, x ∈ B`"
    let mut t ← Table.of B
    let mut is : Array Nat := #[]
    for a in ← listElems A do
      let (i, t') ← t.find a
      t := t'
      is := is.push i
    let p ← mkAppOptM ``ProverAsm.forall_mem_of_idx #[some α, some A, some B, some (toExpr is.toList)]
    let .forallE _ hty _ _ ← whnfR (← inferType p) | throwError "mem_by_index: unexpected lemma"
    g.assign (mkApp p (← rflLemma hty))
  | _ =>
    let some (L, a) := memArgs? ty | throwError "mem_by_index: the goal is not `a ∈ L`"
    let (i, _) ← (← Table.of L).find a
    let lhs ← mkAppM ``GetElem?.getElem? #[L, mkNatLit i]
    let h ← rflLemma (← mkEq lhs (← mkAppM ``Option.some #[a]))
    g.assign (← mkAppM ``List.mem_of_getElem? #[h])

end
