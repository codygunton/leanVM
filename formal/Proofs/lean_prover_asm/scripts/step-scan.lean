import Lean
/-!
Lists every definition and inductive type of ours that speaks of ONE guarded step: the step of a thread (`step1At`, or an abbreviation of it: `NativeRustcX64.step1`,
`Host.step`) applied to a state and a set. As a run relation (the argument of `Eventually`, a contract) the guard only claims less; in a definition that assumes a step it
makes the definition empty for a state with another FS base. Such a definition must name Kraken's `_root_.step1`.

The second list: an `Eventually` of guarded steps to the LEFT of an implication or under a negation, in the text of a definition. For a state with another base it holds
of every end, so the definition asks too much there. (A contract that is a premise by its name is not in the list: there the guard is what we want.)

Use: `lake env lean --run scripts/step-scan.lean DIR...`, each DIR a `.lake/build/lib/lean`.
-/
open Lean

/-- The number of arguments with which a name is one step: `tp exe s P`, `inst exe s P`, `inst s P`. -/
def arity : Name → Option Nat
  | `step1At => some 4
  | `NativeRustcX64.step1 => some 4
  | `Host.step => some 3
  | _ => none

partial def hits (e : Expr) : Bool := (e.find? fun e ↦ match e.getAppFn with
  | .const n _ => match arity n with
    | some k => e.getAppNumArgs ≥ k
    | none => false
  | _ => false).isSome

/-- An `Eventually` of a guarded step at a negative place of `e`. -/
partial def negative (e : Expr) (neg : Bool) : Bool :=
  if neg && e.isAppOf `Eventually && (e.find? fun e ↦ match e.getAppFn with
    | .const n _ => (arity n).isSome
    | _ => false).isSome then true else
  match e with
  | .forallE _ d b _ => negative d (!neg) || negative b neg
  | .lam _ _ b _ | .mdata _ b | .letE _ _ _ b _ => negative b neg
  | .app .. =>
    let args := e.getAppArgs
    if e.isAppOf ``Not then args.any (negative · (!neg))
    else if e.isAppOf ``Iff then args.any fun a ↦ negative a neg || negative a (!neg)
    else args.any (negative · neg)
  | _ => false

def main (dirs : List String) : IO UInt32 := do
  let mut n := 0
  let mut seen : Std.HashSet Name := {}
  for d in dirs do
    for f in (← System.FilePath.walkDir d) do
      unless f.extension == some "olean" do continue
      if (f.toString.splitOn "Arm").length > 1 then continue
      let parts := #[f, f.addExtension "server", f.addExtension "private"]
      let data ← readModuleDataParts ((← parts.filterM (·.pathExists)))
      n := n + 1
      for (m, _) in data do
        for c in m.constants do
          if seen.contains c.name then continue
          let hit := match c with
            | .defnInfo v => hits v.value
            | .ctorInfo v => hits v.type
            | .inductInfo v => hits v.type
            | _ => false
          let neg := match c with
            | .defnInfo v => negative v.value false
            | .ctorInfo v => negative v.type false
            | _ => false
          if neg && !c.name.isInternal then IO.println s!"NEG\t{((f.toString.splitOn "lib/lean/").getLast!)}\t{c.name}"
          if hit && !c.name.isInternal then
            seen := seen.insert c.name
            IO.println s!"STEP\t{((f.toString.splitOn "lib/lean/").getLast!)}\t{c.name}"
  IO.println s!"{n} modules, {seen.size} definitions"
  return 0
