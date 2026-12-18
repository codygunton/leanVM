/-
  LeanVM.Compiler.Kernel.Devirt

  `devirt`, the command: copies of monadic definitions with each operation of one monad (`bind`,
  `pure`, `get`, …) replaced by a definition of its own, each copy definitionally its original.
-/

module

public meta import Lean.Elab.Command

/-!
# `devirt`, the command

The kernel evaluates a monadic definition through its monad's instances: a `bind` of
`ReaderT ρ (StateT σ (Except ε))` is `Bind.bind` of an instance, projected, then `ReaderT.bind`,
`StateT.bind` and `Except.bind` with their matchers, a closure and a pattern match at each layer.

`devirt r₁ … within p₁ … monad M replace (c₁ d₁) …` copies each definition the roots `rᵢ` reach whose
name starts with a prefix `pᵢ`, as `d.dv`, its value with every application of a `cᵢ` at the monad
`M` as `dᵢ` applied to the arguments after the instance: `@Bind.bind M inst α β x f` as `dᵢ α β x
f`. Each `dᵢ` is a definition of the operation at `M`, definitionally `cᵢ` there (`bindK x f`, a
`match` on `x ctx st`), which a later `kernel_copy … unfold dᵢ` writes in place. References to copied
definitions become references to their copies. Each copy has its equation `d.dv_eq : @d.dv = @d`,
proved from the equations of the copies it uses by congruence, the rest by unfolding: the kernel
checks each against its original locally.

An application of a `cᵢ` at another monad, and an operation at `M` that no `cᵢ` names (a library
function generic in its monad, `List.mapM`), are kept.
-/

public meta section

namespace LeanVM.Compiler.Devirt

open Lean Elab Command

/-- A replacement: applications of `head` at the monad, as `to` applied to the arguments after
the first `drop` (the monad, the instance and what comes before them). -/
structure Rule where
  head : Name
  /-- The position of the monad among `head`'s arguments. -/
  mIdx : Nat
  drop : Nat
  to : Name

/-- The copy's name. -/
def copyName (n : Name) : Name := Name.str n "dv"

/-- The rule of `head`: its monad is its first argument of type `Type u → Type v`, and its
arguments up to its first instance are dropped. -/
def ruleOf (head to : Name) : MetaM Rule := do
  let some ci := (← getEnv).find? head | throwError "devirt: unknown `{head}`"
  Meta.forallTelescopeReducing ci.type fun xs _ => do
    let mut mIdx := none
    let mut inst := none
    for h : i in [0:xs.size] do
      let d ← xs[i].fvarId!.getDecl
      if mIdx.isNone then
        if let .forallE _ (.sort _) (.sort _) _ := d.type then mIdx := some i
      if inst.isNone && d.binderInfo.isInstImplicit then inst := some i
    match mIdx, inst with
    | some m, some k => return { head, mIdx := m, drop := k + 1, to }
    | _, _ => throwError "devirt: `{head}` has no monad argument and instance"

/-- `e` with each application of a rule's head at the monad `M` (by `isDefEq` at reducible
transparency) as the rule's definition applied to the arguments after the dropped ones. -/
def replaceOps (M : Expr) (rules : Array Rule) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    let some r := rules.find? (·.head == n) | return .continue
    let args := e.getAppArgs
    unless args.size ≥ r.drop do return .continue
    unless ← Meta.withReducible (Meta.isDefEq args[r.mIdx]! M) do return .continue
    return .visit (mkAppN (.const r.to []) args[r.drop:]))

/-- Whether `n` is copied: a definition under a prefix, not a rule's definition. -/
def copied (env : Environment) (pre : Array Name) (rules : Array Rule) (n : Name) : Bool :=
  !rules.any (·.to == n) && pre.any (·.isPrefixOf n) && !env.contains (copyName n) &&
    (match env.find? n with
     | some (.defnInfo d) => !(d.hints matches .opaque) && !d.type.getForallBody.isSort &&
         d.levelParams.isEmpty
     | _ => false)

/-- **`devirt`**: the copies of the definitions the roots reach, and their equations. -/
def run (roots : Array Name) (pre : Array Name) (M : Expr) (rules : Array Rule) : MetaM Unit := do
  let env ← getEnv
  let mut vals : Std.HashMap Name Expr := {}
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  -- depth-first, a definition after the ones it uses
  let mut stack : Array (Name × Bool) := roots.reverse.map (·, false)
  while stack.size > 0 do
    let (n, post) := stack.back!
    stack := stack.pop
    if post then
      order := order.push n
      continue
    if seen.contains n then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | throwError "devirt: `{n}` is not a definition"
    let v ← replaceOps M rules d.value
    vals := vals.insert n v
    stack := stack.push (n, true)
    for m in v.getUsedConstants do
      if copied env pre rules m && !seen.contains m then
        stack := stack.push (m, false)
  -- a definition is copied when an operation of its value is replaced or it reads a copy
  let mut changed : NameSet := {}
  for n in order do
    let some (.defnInfo d) := env.find? n | unreachable!
    let v := vals[n]!
    if v != d.value || v.getUsedConstants.any changed.contains then
      changed := changed.insert n
  let ren := fun (e : Expr) ↦ e.replace fun t => match t with
    | .const m us => if changed.contains m then some (.const (copyName m) us) else none
    | _ => none
  for n in order.filter changed.contains do
    let some (.defnInfo d) := env.find? n | unreachable!
    let v := ren vals[n]!
    addDecl (.defnDecl { d with name := copyName n, value := v, safety := .safe })
      (forceExpose := true)
    -- `v` is `B q₁ … qₖ` for the copies `qᵢ` it reads; `B o₁ … oₖ`, the originals, is the
    -- original's value up to the rules' definitions, which the kernel unfolds
    let qs := v.getUsedConstants.filter fun m => changed.contains m.getPrefix && m matches .str _ "dv"
    let lvl ← Meta.getLevel d.type
    let pf ← if qs.isEmpty then
        pure (mkApp2 (.const ``Eq.refl [lvl]) d.type (.const n []))
      else do
        let decls ← qs.mapM fun q ↦ do
          let some qi := (← getEnv).find? q | unreachable!
          return (q, qi.type)
        Meta.withLocalDeclsDND (decls.map fun (q, t) ↦ (q.eraseMacroScopes, t)) fun xs ↦ do
          let body := v.replace fun t => match t with
            | .const m _ => (qs.findIdx? (· == m)).map fun i ↦ xs[i]!
            | _ => none
          let B ← Meta.mkLambdaFVars xs body
          let mut pf ← Meta.mkEqRefl B
          for q in qs do
            pf ← Meta.mkCongr pf (.const (Name.str q.getPrefix "dv_eq") [])
          instantiateMVars pf
    -- the equation's proof states `B q… = B o…`; its type is `d.dv = d`, which the kernel checks by
    -- unfolding the rules' definitions in `B o…` against `d`'s value
    addDecl (.thmDecl
      { name := Name.str n "dv_eq", levelParams := []
        type := mkApp3 (.const ``Eq [lvl]) d.type (.const (copyName n) []) (.const n [])
        value := pf })

syntax devirtRule := "(" ident ident ")"

syntax (name := devirtCmd) "devirt " ident+ " within " ident+ " monad " ident " replace " devirtRule+ :
  command

@[command_elab devirtCmd] def elabDevirt : CommandElab := fun stx => do
  let roots ← stx[1].getArgs.mapM fun s => liftCoreM (realizeGlobalConstNoOverload s)
  let pre := stx[3].getArgs.map (·.getId)
  let M ← liftCoreM (realizeGlobalConstNoOverload stx[5])
  liftTermElabM do
    let rules ← stx[7].getArgs.mapM fun r => do
      let h ← realizeGlobalConstNoOverload r[1]
      let t ← realizeGlobalConstNoOverload r[2]
      ruleOf h t
    run roots pre (.const M []) rules

end LeanVM.Compiler.Devirt
