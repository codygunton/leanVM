import ProverAsm.Runtime.X64.Wave0Host
import ProverAsm.Runtime.X64.Wave0HostOld
import Lean.Elab.Command

/-!
# The change of the frozen Host text is the change of `P01` only

`Wave0.HostOld` is the text 1d4a8ebaef93 under another namespace. The command compares every constant of it, by type and
value after the renaming of the namespace (else by definitional equality), with the constant of the same name in `Wave0.Host`.
-/

open Lean Elab Command

/-- `Wave0.HostOld.…` becomes `Wave0.Host.…`, also inside private names. -/
partial def toNew : Name → Name
  | .str (.str .anonymous "Wave0") "HostOld" => .str (.str .anonymous "Wave0") "Host"
  | .str p "Wave0HostOld" => .str (toNew p) "Wave0Host"
  | .str p s => .str (toNew p) s
  | .num p n => .num (toNew p) n
  | .anonymous => .anonymous

def ren (e : Expr) : Expr := e.replace fun
  | .const n us => some (.const (toNew n) us)
  | .proj n i b => some (.proj (toNew n) i (b.replace fun
      | .const m us => some (.const (toNew m) us)
      | _ => none))
  | _ => none

/-- `e` of the old constant `o` in the new names. The names of its universe parameters can hold the module's name, so
they become those of the new constant `c`. -/
def ren' (o c : ConstantInfo) (e : Expr) : Expr :=
  ren (e.instantiateLevelParams o.levelParams (c.levelParams.map .param))

example : @Wave0.HostOld.DivSoundAt = @Wave0.Host.DivSoundAt := rfl
example : @Wave0.HostOld.UsedFormSound = @Wave0.Host.UsedFormSound := rfl
example : Wave0.HostOld.PinnedEntries = Wave0.Host.PinnedEntries := rfl

run_cmd do
  let env ← getEnv
  let olds := env.constants.fold (init := #[]) fun a n _ =>
    if (`Wave0.HostOld).isPrefixOf n || (privateToUserName? n).any ((`Wave0.HostOld).isPrefixOf ·) then a.push n else a
  let news := env.constants.fold (init := #[]) fun a n _ =>
    if (`Wave0.Host).isPrefixOf n || (privateToUserName? n).any ((`Wave0.Host).isPrefixOf ·) then a.push n else a
  let mut same : Nat := 0
  let mut diff : Array Name := #[]
  let mut gone : Array Name := #[]
  for n in olds do
    let some o := env.find? n | continue
    match env.find? (toNew n) with
    | none => gone := gone.push n
    | some c =>
      let v := match o.value? (allowOpaque := true), c.value? (allowOpaque := true) with
        | some a, some b => ren' o c a == b
        | none, none => true
        | _, _ => false
      if ren' o c o.type == c.type && v && o.levelParams.length == c.levelParams.length then same := same + 1 else diff := diff.push n
  let back := olds.map toNew
  let added := news.filter fun n => !back.contains n
  -- a constant whose renamed value has another form can still be the same by definition: Lean's own test decides
  let mut left : Array Name := #[]
  let mut defeq : Array Name := #[]
  for n in diff do
    let some o := env.find? n | continue
    let some c := env.find? (toNew n) | continue
    let ok ← liftTermElabM do
      unless ← Meta.isDefEq (ren' o c o.type) c.type do return false
      match o.value? (allowOpaque := true), c.value? (allowOpaque := true) with
      | some a, some b => Meta.isDefEq (ren' o c a) b
      | none, none => return true
      | _, _ => return false
    if ok then
      defeq := defeq.push n
      logInfo m!"{n}: equal by definition; old, renamed: {(o.value?).map (ren' o c)}; new: {c.value?}"
    else left := left.push n
  logInfo m!"old {olds.size}, new {news.size}, same {same}, equal by definition {defeq.size}, changed {left.size}, \
    removed {gone.size}, added {added.size}\nchanged {left}\nequal by definition {defeq}\nremoved {gone}\nadded {added}"
  for n in [`Wave0.HostOld.P02, `Wave0.HostOld.P03, `Wave0.HostOld.UsedFormSound, `Wave0.HostOld.DivSoundAt] do
    unless olds.contains n && !diff.contains n && !gone.contains n do throwError "{n} changed"
  unless left == #[`Wave0.HostOld.P01] && gone.isEmpty && added.isEmpty do
    throwError "more than P01 changed: {left}, removed {gone}, added {added}"
