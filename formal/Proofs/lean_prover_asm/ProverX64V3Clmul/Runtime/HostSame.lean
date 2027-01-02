module

public meta import Lean
public import ProverAsm.Runtime.X64.MaskedCall
public meta import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# What names the host only for labels and addresses is the same at two hosts with the same ones (x86-64)

The state of a cut is said with the host's labels and the addresses of its directives, and with no step. So it is the same at a host with data in place of a part of the code (`Host.mask`).

**`HostSame H' H`**: the two hosts have the same labels, addresses and thread. **`host_same C`** proves `C.hostSame : HostSame H' H → @C H' = @C H` for a definition or a structure `C` of propositions, and first the same for each definition that `C` uses. It fails, with the name, where a definition
uses more of the host, as `Placed` and `step1` do.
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

end

public meta section

namespace HostSame

/-- The place of the host among the parameters of `C`. -/
def hostAt (C : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo C).type fun xs _ ↦ do
    for h : i in [0:xs.size] do
      if (← inferType xs[i]).isConstOf ``Host then return i
    throwError "{C} takes no host"

/-- A subterm `D a₁ … a` that ends with the host `H'`, the inner ones first. -/
partial def find (H' : Expr) (e : Expr) : Option Expr :=
  match e with
  | .app .. =>
    let f := e.getAppFn; let as := e.getAppArgs
    (as.findSome? (find H')).orElse fun _ ↦ (find H' f).orElse fun _ ↦
      match as.findIdx? (· == H') with
      | some i => if f.isConst then some (mkAppN f (as.extract 0 (i + 1))) else none
      | none => none
  | .lam _ t b _ | .forallE _ t b _ => (find H' t).orElse fun _ ↦ find H' b
  | .letE _ t v b _ => (find H' t).orElse fun _ ↦ (find H' v).orElse fun _ ↦ find H' b
  | .mdata _ b | .proj _ _ b => find H' b
  | _ => none

mutual

/-- The proof of `t = t[H]` for a term `t` of `find`, where `h : HostSame H' H`. -/
partial def eqOf (h H : Expr) (t : Expr) : MetaM Expr := do
  let D := t.getAppFn.constName!
  if D == ``instLabelsOfHost then return ← mkAppM ``HostSame.labels #[h]
  if D == ``Host.addrOf then return ← mkAppM ``HostSame.addr #[h]
  if D == ``Host.tp then return ← mkAppM ``HostSame.tp #[h]
  if D == ``Host.refuses then return ← mkAppM ``HostSame.refuses #[h]
  let n ← prove D
  return mkAppN (.const n t.getAppFn.constLevels!) (t.getAppArgs ++ #[H, h])

/-- Each part of the goal at `H'` is taken at `H`. -/
partial def toOther (g : MVarId) (H' H h : Expr) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  match find H' ty with
  | none => return g
  | some t =>
    if t.hasLooseBVars then throwError "a bound variable in {t.getAppFn}"
    let r ← g.rewrite ty (← eqOf h H t)
    unless r.mvarIds.isEmpty do throwError "open goals for {t}"
    toOther (← g.replaceTargetEq r.eNew r.eqProof) H' H h

/-- `C.hostSame`, proved if it is not there. -/
partial def prove (C : Name) : MetaM Name := do
  let n := C ++ `hostSame
  if (← getEnv).contains n then return n
  let info ← getConstInfo C
  let ls := info.levelParams.map Level.param
  let i ← hostAt C
  let (ty, pf) ← forallBoundedTelescope info.type i fun pre _ ↦
    withLocalDeclD `H' (mkConst ``Host) fun H' ↦ withLocalDeclD `H (mkConst ``Host) fun H ↦ do
    withLocalDeclD `h (← mkAppM ``HostSame #[H', H]) fun h ↦ do
      let at_ (K : Expr) := mkApp (mkAppN (.const C ls) pre) K
      let stmt ← mkEq (at_ H') (at_ H)
      let pf ← match info with
        | .defnInfo d => do
          let val (K : Expr) := (d.value.instantiateLevelParams d.levelParams ls).beta (pre ++ #[K])
          let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq (val H') (val H))
          let g' ← toOther g.mvarId! H' H h
          g'.refl
          instantiateMVars g
        | .inductInfo d => do
          let imp (K' K k : Expr) : MetaM Expr := do
            forallTelescope (← inferType (at_ K')) fun xs s ↦ do
              unless s.isProp do throwError "{C} is no proposition"
              withLocalDeclD `s (mkAppN (at_ K') xs) fun s ↦ do
                let g ← mkFreshExprSyntheticOpaqueMVar (mkAppN (at_ K) xs)
                for c in ← g.mvarId!.cases s.fvarId!, cn in d.ctors do
                  c.mvarId.withContext do
                    for g' in ← c.mvarId.apply (mkApp (mkAppN (.const cn ls) (pre.map c.subst.apply)) (c.subst.apply K)) do
                      -- the goal is at `K`, the fields are at `K'`
                      let k' ← mkAppM ``HostSame.symm #[c.subst.apply k]
                      (← toOther g' (c.subst.apply K) (c.subst.apply K') k').assumption
                mkLambdaFVars (xs.push s) (← instantiateMVars g)
          let p1 ← imp H' H h
          let p2 ← imp H H' (← mkAppM ``HostSame.symm #[h])
          forallTelescope (← inferType (at_ H')) fun xs _ ↦ do
            let mut p ← mkAppM ``propext #[← mkAppM ``Iff.intro #[mkAppN p1 xs, mkAppN p2 xs]]
            for x in xs.reverse do p ← mkFunExt (← mkLambdaFVars #[x] p)
            return p
        | _ => throwError "{C} is no definition and no structure"
      let fv := pre ++ #[H', H, h]
      return (← mkForallFVars fv stmt, ← mkLambdaFVars fv pf)
  try addDecl (.thmDecl { name := n, levelParams := info.levelParams, type := ty, value := ← instantiateMVars pf })
  catch e => throwError "{C}: {e.toMessageData}"
  return n

end

/-- `host_same C …` proves `C.hostSame`, for each `C`. -/
elab "host_same " cs:ident* : command => liftTermElabM do
  for c in cs do
    let n ← realizeGlobalConstNoOverloadWithInfo c
    discard <| withRef c (prove n)

end HostSame

end
