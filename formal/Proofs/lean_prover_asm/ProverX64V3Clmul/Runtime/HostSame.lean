module

public meta import Lean
public import ProverAsm.Runtime.X64.MaskedCall
public meta import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# What names the host only for labels and addresses is the same at two hosts with the same ones (x86-64)

The state of a cut is said with the host's labels and the addresses of its directives, and with no step. So it is the same at a host with data in place of a part of the code (`Host.mask`).

**`HostSame H' H`**: the two hosts have the same labels, addresses and thread. **`host_same C`** proves `C.hostSame : HostSame H' H → @C H' = @C H` for a definition or a structure `C` of propositions, and first the same for each definition that `C` uses. It fails, with the name, where a definition
uses more of the host, as `step1` does. `host_same_at F C` allows also the places of the code `F` (`HostSameAt F`).

A type `T` of data can name the host too, in its laws (`Ctx`, `DispatchEnv`). Then a function `T.to : HostSame H' H → @T H → @T H'` with the same data has to be there, and `C.hostSame` says `@C H' (c.to h) = @C H c`.
-/

open Lean Meta Elab Command
open NativeRustcX64

public section

/-- **Two hosts with the same labels, addresses and thread**, and the same fact that the library can refuse memory. -/
structure HostSame (H' H : Host) : Prop where
  labels : @instLabelsOfHost H' = @instLabelsOfHost H
  addr : @Host.addrOf H' = @Host.addrOf H
  tp : @Host.tp H' = @Host.tp H
  refuses : @Host.refuses H' = @Host.refuses H

theorem HostSame.symm {H' H : Host} (h : HostSame H' H) : HostSame H H' := ⟨h.labels.symm, h.addr.symm, h.tp.symm, h.refuses.symm⟩

theorem HostSame.mask (H : Host) (N : Nat → Prop) [DecidablePred N] : HostSame (H.mask N) H := ⟨mask_inst, funext mask_addrOf, rfl, rfl⟩

/-- **And the code `F` at the same places.** A state can say where a jump table points for each place of the walk's code. -/
structure HostSameAt (F : List Directive) (H' H : Host) : Prop extends HostSame H' H where
  code : @Placed H' F = @Placed H F

end

public meta section

namespace HostSame

/-- The place of the host among the parameters of `C`. -/
def hostAt? (C : Name) : MetaM (Option Nat) := do
  forallTelescope (← getConstInfo C).type fun xs _ ↦ do
    for h : i in [0:xs.size] do
      if (← inferType xs[i]).isConstOf ``Host then return some i
    return none

/-- `T.to` for a type `@T K` of data that names the host. -/
def conv? (K ty : Expr) : MetaM (Option Name) := do
  let .const T _ := ty.getAppFn | return none
  if ty.getAppArgs != #[K] then return none
  return if (← getEnv).contains (T ++ `to) then some (T ++ `to) else none

/-- The definitions and structures with the host `K` among their arguments in `e`. -/
def named (K : Expr) (strong : Bool) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let s := e.foldConsts ({} : NameSet) fun c s ↦ s.insert c
  let used := s.toArray.filter fun c ↦ (e.find? fun t ↦ t.isApp && t.getAppFn.isConstOf c && t.getAppArgs.contains K).isSome
  used.filterM fun c ↦ do
    if [``instLabelsOfHost, ``Host.addrOf, ``Host.tp, ``Host.refuses].contains c || strong && c == ``Placed then return false
    if env.contains (c ++ `to) || (c.getString! == "to" && env.contains c.getPrefix) then return false
    match env.find? c with
    | some (.thmInfo _) => return false
    | some i => return (← forallTelescope i.type fun _ b ↦ return !b.getAppFn.isConstOf ``Decidable && !(← isProp b))
    | none => return false

/-- From `h : HostSame K H` or `HostSameAt F K H`, the first. -/
def weak (h : Expr) : MetaM Expr := do
  if (← instantiateMVars (← inferType h)).isAppOf ``HostSameAt then mkAppM ``HostSameAt.toHostSame #[h] else return h

mutual

/-- `e` at `K` is `e` at `H`, for `h : HostSame K H` or `h : HostSameAt F K H`. -/
partial def toHost (F : Option Name) (K H h e : Expr) : MetaM Simp.Result := do
  let mut e ← instantiateMVars e
  -- an abbreviation is no pattern for a rewrite: what it says
  let env ← getEnv
  for _ in [0:8] do
    e ← deltaExpand e fun c ↦ getReducibilityStatusCore env c matches .reducible && (env.find? c).any (·.isDefinition) && !env.isProjectionFn c && !(c.getString! == "to")
      && (e.find? fun t ↦ t.isApp && t.getAppFn.isConstOf c && t.getAppArgs.contains K).isSome
  -- the labels are an instance: each place at once
  let l := mkApp (mkConst ``instLabelsOfHost) K
  let m ← kabstract e l
  let (e1, p1) ← if m.hasLooseBVars then do
      let mo := .lam `x (← inferType l) m .default
      unless ← isTypeCorrect mo do throwError "the labels in{indentExpr e}"
      pure ((m.instantiate1 (mkApp (mkConst ``instLabelsOfHost) H)), some (← mkCongrArg mo (← mkAppM ``HostSame.labels #[← weak h])))
    else pure (e, none)
  let mut t : SimpTheorems := {}
  for n in [``HostSame.addr, ``HostSame.tp, ``HostSame.refuses] do t ← t.add (.other n) #[] (← mkAppM n #[← weak h])
  let strong := (← instantiateMVars (← inferType h)).isAppOf ``HostSameAt
  if strong then t ← t.add (.other ``HostSameAt.code) #[] (← mkAppM ``HostSameAt.code #[h])
  for c in ← named K strong e1 do
    let n ← try prove F c catch x => throwError "{x.toMessageData}\n(in{indentExpr e1})"
    let i ← getConstInfo n
    let some at_ ← hostAt? c | throwError "{c} takes no host"
    -- at these two hosts
    let p ← forallBoundedTelescope i.type at_ fun pre _ ↦ do
      let f := mkAppN (.const n (i.levelParams.map .param)) (pre ++ #[K, H])
      let .forallE _ ty _ _ ← whnf (← inferType f) | throwError "{n}"
      if ty.isAppOf ``HostSameAt && !strong then throwError "{c} needs the places of the code"
      let h ← if ty.isAppOf ``HostSameAt then pure h else weak h
      mkLambdaFVars pre (mkApp f h)
    t ← t.add (.other n) i.levelParams.toArray p
  let ctx ← Simp.mkContext { zeta := false, zetaDelta := false, proj := true, maxSteps := 1000000 } (simpTheorems := #[t]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Meta.simp e1 ctx
  match p1 with
  | none => return r
  | some p => ({ expr := e1, proof? := some p } : Simp.Result).mkEqTrans r

/-- `C.hostSame`, proved if it is not there. -/
partial def prove (F : Option Name) (C : Name) : MetaM Name := do
  if (← getEnv).contains (C ++ `hostSame) then return C ++ `hostSame
  match F with
  | none => proveAs F false C
  | some _ => try proveAs F false C catch _ => proveAs F true C

/-- `C.hostSame` from `HostSame`, or with `strong` from `HostSameAt F`. -/
partial def proveAs (F : Option Name) (strong : Bool) (C : Name) : MetaM Name := do
  let n := C ++ `hostSame
  let info ← getConstInfo C
  let ls := info.levelParams.map Level.param
  let some i ← hostAt? C | throwError "{C} takes no host"
  let (ty, pf) ← forallBoundedTelescope info.type i fun pre _ ↦
    withLocalDeclD `K (mkConst ``Host) fun K ↦ withLocalDeclD `H (mkConst ``Host) fun H ↦ do
    withLocalDeclD `h (← if strong then mkAppM ``HostSameAt #[mkConst F.get!, K, H] else mkAppM ``HostSame #[K, H]) fun h ↦ do
      let at_ (X : Expr) := mkApp (mkAppN (.const C ls) pre) X
      -- the arguments up to the last one whose type names the host
      let last ← forallTelescope (← inferType (at_ H)) fun xs b ↦ do
        let mut k := 0
        for x in xs, j in [0:xs.size] do
          if (← conv? H (← inferType x)).isSome then k := j + 1
        return if (← conv? H b).isSome then xs.size else k
      forallBoundedTelescope (← inferType (at_ H)) last fun as b ↦ do
        let asK ← as.mapM fun a ↦ do
          match ← conv? H (← inferType a) with
          | some t => mkAppM t #[← weak h, a]
          | none => return a
        let lhs := mkAppN (at_ K) asK
        let mut rhs := mkAppN (at_ H) as
        let out ← conv? H b
        if let some t := out then rhs ← mkAppM t #[← weak h, rhs]
        let stmt ← mkEq lhs rhs
        let proj := (← getProjectionFnInfo? C).isSome
        let pf ← if out.isSome || proj then do
            unless ← isDefEq lhs rhs do throwError "{C}: not the same by its definition"
            mkEqRefl rhs
          else match info with
          | .defnInfo d => do
            let val (X : Expr) (ys : Array Expr) := (d.value.instantiateLevelParams d.levelParams ls).beta (pre ++ #[X] ++ ys)
            let r ← toHost F K H h (val K asK)
            unless ← isDefEq r.expr (val H as) do throwError "{C}: the two hosts give{indentExpr r.expr}\nand{indentExpr (val H as)}"
            r.getProof
          | .inductInfo d => do
            forallTelescope (← inferType rhs) fun xs s ↦ do
              unless s.isProp do throwError "{C} is no proposition"
              -- from the host `X` to the host `Y`
              let imp (X Y : Expr) (ax ay : Array Expr) (toH : Bool) : MetaM Expr := do
                withLocalDeclD `s (mkAppN (mkAppN (at_ X) ax) xs) fun s ↦ do
                  let g ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkAppN (at_ Y) ay) xs)
                  for c in ← g.mvarId!.cases s.fvarId!, cn in d.ctors do
                    c.mvarId.withContext do
                      let su := c.subst.apply
                      let np := d.numParams
                      let ps := ((pre ++ #[Y] ++ ay ++ xs).extract 0 np).map su
                      let mut f := mkAppN (.const cn ls) ps
                      for a in c.fields do
                        let .forallE _ want _ _ ← whnf (← inferType f) | throwError "{cn}: too many fields"
                        if ← isProp want then
                          let have_ ← inferType a
                          -- `side`: the type at `K`
                          let r ← toHost F (su K) (su H) (su h) (if toH then have_ else want)
                          let other := if toH then want else have_
                          unless ← isDefEq r.expr other do throwError "{cn}: the two hosts give{indentExpr r.expr}\nand{indentExpr other}"
                          let p ← r.getProof
                          f := mkApp f (← if toH then mkAppM ``Eq.mp #[p, a] else mkAppM ``Eq.mpr #[p, a])
                        else f := mkApp f a
                      c.mvarId.assign f
                  mkLambdaFVars #[s] (← instantiateMVars g)
              let mut p ← mkAppM ``propext #[← mkAppM ``Iff.intro #[← imp K H asK as true, ← imp H K as asK false]]
              for x in xs.reverse do p ← mkFunExt (← mkLambdaFVars #[x] p)
              return p
          | _ => throwError "{C} is no definition and no structure"
        let fv := pre ++ #[K, H, h] ++ as
        return (← mkForallFVars fv stmt, ← mkLambdaFVars fv pf)
  try addDecl (.thmDecl { name := n, levelParams := info.levelParams, type := ← instantiateMVars ty, value := ← instantiateMVars pf })
  catch e => throwError "{C}: {e.toMessageData}"
  return n

end

def run (F : Option Ident) (cs : Array Ident) : CommandElabM Unit := liftTermElabM do
  let F ← F.mapM (realizeGlobalConstNoOverloadWithInfo ·.raw)
  for c in cs do
    let n ← realizeGlobalConstNoOverloadWithInfo c
    discard <| withRef c (prove F n)

/-- `host_same C …` proves `C.hostSame`, for each `C`. -/
elab "host_same " cs:ident* : command => run none cs

/-- `host_same_at F C …`: and where `C` asks where the code `F` is placed, from `HostSameAt F`. -/
elab "host_same_at " F:ident cs:ident* : command => run (some F) cs

end HostSame

end
