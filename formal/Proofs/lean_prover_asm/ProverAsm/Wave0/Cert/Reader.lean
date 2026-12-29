import ProverAsm.Wave0.Cert.Bytes
import Lean.Elab.Command

/-!
# The matcher on a reader

`#reader_copy f as f'` copies `f` and every definition below it that takes a byte array, with `Rd` for `ByteArray` and
`Rd`'s fields for the primitive reads, and adds `f'_eq : f bs … = f' (Rd.of bs) …`. The kernel checks that equation by
unfolding, so nothing rests on the program that writes the copies.
-/

namespace Wave0.Cert

open Lean Meta Elab Command NativeRustc.Binary.Elf64

def leaves : NameMap Name := List.foldl (fun m (p : Name × Name) => m.insert p.1 p.2) {}
  [(``ByteArray, ``Rd), (``ByteArray.size, ``Rd.size), (``readU8, ``Rd.u8), (``readU16LE, ``Rd.u16),
    (``readU32LE, ``Rd.u32), (``readU64LE, ``Rd.u64), (``ByteArray.get, ``Rd.get),
    (``ByteArray.get!, ``Rd.bang), (``ByteArray.mk, ``ByteArray.mk), (``String.fromUTF8?, ``String.fromUTF8?)]

partial def copy (n : Name) : StateRefT (NameMap Name) MetaM Unit := do
  if (← get).contains n then return
  let info ← getConstInfo n
  let some v := info.value? | throwError "{n} has no value"
  for c in (info.type.getUsedConstants ++ v.getUsedConstants).toList.eraseDups do
    if (← get).contains c then continue
    if (← getConstInfo c).type.getUsedConstants.contains ``ByteArray then copy c
  let m ← get
  let r (e : Expr) : Expr := e.replace fun
    | .const c ls => (m.find? c).map (.const · ls)
    | _ => none
  let n' := `Wave0.Cert.R ++ n
  if (← getEnv).contains n' then
    modify (·.insert n n')
    return
  let d := mkDefinitionValEx n' info.levelParams (r info.type) (r v) info.hints .safe [n']
  addDecl (.defnDecl d)
  modify (·.insert n n')

elab "#reader_copy " f:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload f
  let (_, m) ← (copy n).run leaves
  let n' := (m.find? n).get!
  let info ← getConstInfo n
  let ls := info.levelParams.map mkLevelParam
  let ty ← forallTelescope info.type fun xs _ => do
    let ys ← xs.mapM fun x => do
      if (← inferType x).isConstOf ``ByteArray then pure (mkApp (mkConst ``Rd.of) x) else pure x
    mkForallFVars xs (← mkEq (mkAppN (mkConst n ls) xs) (mkAppN (mkConst n' ls) ys))
  let pf ← forallTelescope ty fun xs b => do mkLambdaFVars xs (← mkEqRefl (b.getArg! 1))
  let t0 ← IO.monoMsNow
  addDecl (.thmDecl ⟨⟨n'.appendAfter "_eq", info.levelParams, ty⟩, pf, [n'.appendAfter "_eq"]⟩)
  logInfo m!"{m.toList.length - leaves.toList.length} copies; {n'.appendAfter "_eq"} : {ty} ({(← IO.monoMsNow) - t0} ms)"

/-- Adds the theorem `nm : ty`, `ty` a statement `∀ xs, e = true`, by the kernel's evaluation of `e`, under the options' limits
as `addDecl`, and returns the time. -/
def kernelRefl (nm : Name) (ty : Expr) : TermElabM Nat := do
  let pf ← forallTelescope ty fun xs _ =>
    mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  let decl := Declaration.thmDecl ⟨⟨nm, [], ty⟩, pf, [nm]⟩
  let t0 ← IO.monoMsNow
  let opts ← getOptions
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .ok env =>
    setEnv env
    return (← IO.monoMsNow) - t0
  | .error ex => throwError "{nm}: {ex.toMessageData opts}"

/-- The same for `e = true`, with a report. -/
def kernelTrue (nm : Name) (e : Expr) : TermElabM Unit := do
  let t ← kernelRefl nm (← mkEq e (mkConst ``true))
  logInfo m!"kernel: {nm} in {t} ms"

def elabBool (b : Term) : TermElabM Expr := do
  let e ← Term.elabTermEnsuringType b (mkConst ``Bool)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- `#kernel_true n : b`: the theorem `n : b = true`, by the kernel's evaluation of `b`, and its time. -/
elab "#kernel_true " n:ident " : " b:term : command => liftTermElabM do
  kernelTrue ((← getCurrNamespace) ++ n.getId) (← elabBool b)

end Wave0.Cert
