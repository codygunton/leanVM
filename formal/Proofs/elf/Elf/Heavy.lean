module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Native

/-!
# The mode of the heavy checks

The option `proverAsm.kernelChecks` chooses how the heavy checks close their goals: `heavy_decide`
(`ProverAsm.Heavy`) and the symbolic executor's commands `sym_walk`, `sym_part` and `sym_block`
(`Elf.X64.Sym.WalkCmd`, `Elf.X64.Sym.Tactic`, `Elf.Arm.Sym.Tactic`).

- kernel (`true`, the default): the kernel checks each, with only Lean's three standard axioms;
- development (`false`): native evaluation, as `native_decide`: the compiled `decide p` evaluates to
  `true`, and the auxiliary axiom `<decl>._native.native_decide.ax_<k> : decide p = true` proves
  `p`. What is trusted is the compiler and the interpreter, as for `native_decide`.

The default is the kernel, so a package that does not set the option (`elf`, `lean_sig_asm`) keeps
its checks by the kernel; `lean_prover_asm` sets it in its `leanOptions`, so it is in Lake's traces.
-/

public meta section

register_option proverAsm.kernelChecks : Bool := {
  defValue := true
  descr := "the heavy checks (`heavy_decide`, `sym_walk`, `sym_part`, `sym_block`) by the kernel (true) or by native \
    evaluation as `native_decide` (false, development)"
}

namespace Elf

open Lean Meta

/-- The mode's name, for the commands' reports: `kernel` or `native`. -/
def heavyMode : CoreM String := do
  return if proverAsm.kernelChecks.get (← getOptions) then "kernel" else "native"

/-- A proof of the closed decidable proposition `p` by native evaluation, as `native_decide`'s: the
compiled `decide p` evaluates to `true`, and `native_decide`'s auxiliary axiom
`<decl>._native.native_decide.ax_<k> : decide p = true` (`decl` the declaration the name generator
serves) gives `p` by `of_decide_eq_true`. `none` when `decide p` evaluates to `false`; an error when
`decide p` does not compile or its evaluation fails. -/
def nativeDecideProof (p : Expr) : MetaM (Option Expr) := do
  let d ← mkDecide p
  match ← nativeEqTrue `native_decide d with
  | .success ax => return some (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! ax)
  | .notTrue => return none

/-- A proof of `lhs = rhs`, for the theorem `declName`, `rhs` the literal value that compiled code
computed for `lhs`: `Eq.refl rhs`, which the kernel checks, in kernel mode; `nativeDecideProof`, its
axiom named after `declName`, in development mode. -/
def heavyEqProof (declName : Name) (lhs rhs : Expr) : MetaM Expr := do
  if proverAsm.kernelChecks.get (← getOptions) then
    return ← mkEqRefl rhs
  let some prf ← withDeclNameForAuxNaming declName (nativeDecideProof (← mkEq lhs rhs))
    | throwError "{declName}: native evaluation finds the term unequal to the value it computed"
  return prf

end Elf

end
