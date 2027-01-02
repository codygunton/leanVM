module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Elf.Heavy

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

end
