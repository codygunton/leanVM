import Lean

/-!
# `premises`

`lean --run cli/Premises.lean NAME=MODULE[,MODULE...] ...` prints the premises of a theorem, or of a definition that is a statement, one JSON object for each NAME. The modules are tried in order;
the first that has the constant is read. `scripts/realrun/run.py` compares the premises with the checks of a row, so that a premise with no check is seen by a script.

**What is a premise.** Each hypothesis of the statement, in its conclusion too, and each part of the precondition of a contract (`Spec`, `SpecOrStop`, ...) in the conclusion. A premise that is a
conjunction or a structure, after its definition is unfolded, has its parts as children, one level deep, and deeper where a part speaks of runs. A definition in the conclusion is unfolded if it is a target or speaks of a run.

**Keys.** A premise has the name of its hypothesis, or that of its head constant; a part has the key of the whole, a dot, and its own name; `#2` marks the second of one name; `c1:` the first part of
a conclusion that is a conjunction.

**Kinds.** `contract`: a leaf that speaks of runs from all states. `free`: a leaf whose head is a variable. `plain`: all else.

What the walk does not enter (an existence, a disjunction, the claim itself) is in `claims`, so that nothing is left out in silence.
-/

open Lean Meta

namespace Premises

structure Out where
  vars : Array (String × String) := #[]
  premises : Array (String × Option String × String × String) := #[]
  claims : Array String := #[]
  used : Std.HashMap String Nat := {}

abbrev M := StateRefT Out MetaM

def oneLine (s : String) : String := " ".intercalate ((s.splitToList Char.isWhitespace).filter (· ≠ ""))

def text (e : Expr) : MetaM String := do
  let s := oneLine (toString (← ppExpr e))
  return if s.length > 400 then (s.take 400).toString ++ " …" else s

def lastName (n : Name) : String := match n.eraseMacroScopes with
  | .str _ s => s
  | n => toString n

/-- Lets and annotations away, applied functions reduced. -/
partial def clean (e : Expr) : Expr :=
  match e.headBeta with
  | .mdata _ e => clean e
  | .letE _ _ v b _ => clean (b.instantiate1 v)
  | e => e

/-- A constant whose definition speaks of runs, through the definitions of this development. -/
partial def speaksOfRuns (n : Name) (seen : IO.Ref (Std.HashMap Name Bool)) (fuel : Nat := 12) : MetaM Bool := do
  if [`Eventually, `Kraken.Eventually, `step1, `NativeRustcX64.Spec].contains n || lastName n == "Eventually" || lastName n == "step1" then return true
  if let some b := (← seen.get)[n]? then return b
  seen.modify (·.insert n false)
  if fuel == 0 then return false
  let some c := (← getEnv).find? n | return false
  let some idx := (← getEnv).getModuleIdxFor? n | return false
  let root := (← getEnv).header.moduleNames[idx.toNat]!.getRoot
  if [`Init, `Std, `Lean, `Mathlib, `Kraken, `Batteries, `Aesop].contains root then return false
  let parts : Array Name := match c with
    | .defnInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray.flatMap fun k ↦ (((c.type.getUsedConstants.push k).map fun _ ↦ k).toList.eraseDups).toArray
    | .ctorInfo v => v.type.getUsedConstants
    | _ => #[]
  for p in parts do
    if p != n then
      if ← speaksOfRuns p seen (fuel - 1) then
        seen.modify (·.insert n true)
        return true
  return false

def mentionsRuns (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) : MetaM Bool :=
  e.getUsedConstants.anyM (speaksOfRuns · seen)

/-- A name for a proposition, from its head. -/
partial def headName (e : Expr) : MetaM String := do
  let e := clean e
  if e.isForall then return "forall"
  let f := e.getAppFn
  let args := e.getAppArgs
  if let some n := f.constName? then
    if n == ``Eq || n == ``HEq then
      let l := clean args[1]!
      match l.getAppFn with
      | .const m _ =>
        let s := lastName m
        return if ["hMod", "hAdd", "hSub", "hMul", "hDiv", "ofNat"].contains s then s!"eq_{s}" else s
      | .proj _ i _ => return s!"eq_{i}"
      | .fvar x => return s!"eq_{lastName (← x.getUserName)}"
      | _ => return "eq"
    if n == ``Not then return "not_" ++ (← headName args[0]!)
    return match lastName n with
      | "Exists" => "exists"
      | s => s
  if let .fvar x := f then return lastName (← x.getUserName)
  if let .proj _ _ _ := f then return "field"
  return "prop"

/-- A key that is not in use. -/
def fresh (key : String) : M String := do
  let n := (← get).used.getD key 0
  modify fun s ↦ { s with used := s.used.insert key (n + 1) }
  return if n == 0 then key else s!"{key}#{n + 1}"

partial def conjuncts (e : Expr) : List Expr :=
  let e := clean e
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

/-- The fields of a structure that is a proposition: their names and types. -/
def structureParts (e : Expr) (k : List (String × Expr) → M Unit) : M Bool := do
  let some n := e.getAppFn.constName? | return false
  if n == ``And || n == ``Exists || n == ``Iff || n == ``Eq then return false
  let env ← getEnv
  unless isStructure env n do return false
  let ctor := getStructureCtor env n
  let ty ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams e.getAppFn.constLevels!) e.getAppArgs
  let names := getStructureFields env n
  forallTelescope ty fun xs _ ↦ do
    let ps ← (xs.toList.zip names.toList).mapM fun (x, f) ↦ return (lastName f, ← inferType x)
    k ps
  return true

/-- The definition of the head, unfolded; names of names are followed. -/
partial def unfold (e : Expr) (fuel : Nat := 6) : MetaM (Option Expr) := do
  let e := clean e
  if fuel == 0 then return none
  let some n := e.getAppFn.constName? | return none
  let some (.defnInfo _) := (← getEnv).find? n | return none
  let some d ← delta? e | return none
  return some (clean d)

/-- The parts of a proposition: conjuncts, or fields, after unfolding. -/
partial def parts (e : Expr) (k : List (String × Expr) → M Unit) (fuel : Nat := 6) : M Bool := do
  let e := clean e
  let cs := conjuncts e
  if cs.length > 1 then
    k (← cs.mapM fun c ↦ return (← headName c, c))
    return true
  if ← structureParts e k then return true
  if fuel == 0 then return false
  let some d ← unfold e | return false
  if d.isForall then return false
  parts d k (fuel - 1)

def kindOf (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) : MetaM String := do
  let e := clean e
  if ← mentionsRuns e seen then return "contract"
  let f := e.getAppFn
  if f.isFVar then return "free"
  -- a field of a variable: `rt.Inv σ d`
  if let some n := f.constName? then
    if let some i ← getProjectionFnInfo? n then
      if h : i.numParams < e.getAppArgs.size then
        if (clean e.getAppArgs[i.numParams]).isFVar && !i.fromClass then return "free"
  return "plain"

def emit (key : String) (parent : Option String) (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) : M Unit := do
  let t ← text e
  let kd ← kindOf e seen
  modify fun s ↦ { s with premises := s.premises.push (key, parent, kd, t) }

/-- The parts of a premise, one level deep. A part that speaks of runs and has parts of its own, one of which does not, is entered too: else a plain fact would hide behind the word `contract`. -/
partial def emitParts (key : String) (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) (depth : Nat) : M Unit := do
  let _ ← parts e fun ps ↦ do
    if depth > 0 && !(← ps.anyM fun (_, p) ↦ return (← kindOf p seen) == "plain" || (← kindOf p seen) == "contract" && (← hasPlain p seen 3)) then return
    for (n, p) in ps do
      let k ← fresh s!"{key}.{n}"
      emit k (some key) p seen
      if (← kindOf p seen) == "contract" && depth < 4 then emitParts k p seen (depth + 1)
where
  hasPlain (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) : Nat → M Bool
    | 0 => return false
    | fuel + 1 => do
      let r ← IO.mkRef false
      let _ ← parts e fun ps ↦ do
        r.set (← ps.anyM fun (_, p) ↦ do if (← kindOf p seen) == "plain" then return true else hasPlain p seen fuel)
      r.get

/-- One premise, with its parts. -/
def premise (key : String) (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) : M Unit := do
  let key ← fresh key
  emit key none e seen
  emitParts key e seen 0

/-- A hypothesis: a conjunction that is written out gives one premise for each part. -/
def hypothesis (pre name : String) (e : Expr) (seen : IO.Ref (Std.HashMap Name Bool)) : M Unit := do
  let cs := conjuncts e
  for c in cs do
    let n ← headName c
    premise (pre ++ (if name.isEmpty || cs.length > 1 then n else name)) c seen

def isPred (e : Expr) : MetaM Bool := do
  let t ← whnf (← inferType e)
  match t with
  | .forallE _ d b _ => return (d.getAppFn.constName?.map lastName) == some "MachineData" && b.isProp
  | _ => return false

partial def walk (pre : String) (e : Expr) (depth : Nat) (seen : IO.Ref (Std.HashMap Name Bool)) : M Unit := do
  let e := clean e
  if let .forallE n d b bi := e then
    let isP ← isProp d
    if isP then
      let nm := if n.hasMacroScopes || n.isAnonymous || n.isInternal || (lastName n).startsWith "a✝" then "" else lastName n
      hypothesis pre nm d seen
    else if bi != .instImplicit then
      let t ← text d
      modify fun s ↦ { s with vars := s.vars.push (lastName n, t) }
    withLocalDecl n bi d fun x ↦ walk pre (b.instantiate1 x) depth seen
    return
  let cs := conjuncts e
  if cs.length > 1 then
    let mut i := 1
    for c in cs do
      walk s!"{pre}c{i}:" c depth seen
      i := i + 1
    return
  if let some n := e.getAppFn.constName? then
    if (lastName n).startsWith "Spec" then
      for a in e.getAppArgs do
        if ← isPred a then
          let ty ← whnf (← inferType a)
          if let .forallE _ d _ _ := ty then
            withLocalDecl `m .default d fun m ↦ hypothesis (pre ++ "pre.") "" (clean (mkApp a m)) seen
          return
    let target := n.components.any (· == `Target)
    if depth < 12 && !(lastName n == "Eventually" || lastName n == "step1") then
      if target || (← speaksOfRuns n seen) then
        if ← structureParts e fun ps ↦ do for (f, p) in ps do walk s!"{pre}{f}:" p (depth + 1) seen then return
        if let some d ← unfold e then
          walk pre d (depth + 1) seen
          return
  let t ← text e
  modify fun s ↦ { s with claims := s.claims.push (pre ++ t) }

def premisesOf (n : Name) : MetaM Json := do
  let c ← getConstInfo n
  let seen ← IO.mkRef {}
  let go : M Unit := do
    if ← isProp c.type then walk "" c.type 0 seen
    else
      let some v := c.value? | throwError "{n} is no statement"
      let us := c.levelParams
      let v := v.instantiateLevelParams us (us.map Level.param)
      lambdaTelescope v fun xs b ↦ do
        unless ← isProp b do throwError "{n} is no statement"
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo != .instImplicit then
            if ← isProp d.type then hypothesis "" (lastName d.userName) d.type seen
            else
              let t ← text d.type
              modify fun s ↦ { s with vars := s.vars.push (lastName d.userName, t) }
        walk "" b 0 seen
  let ((), o) ← go.run {}
  return Json.mkObj [("const", toString n),
    ("vars", Json.arr (o.vars.map fun (a, b) ↦ Json.arr #[a, b])),
    ("premises", Json.arr (o.premises.map fun (k, p, kd, t) ↦ Json.mkObj [("key", k), ("parent", (p.map Json.str).getD .null), ("kind", kd), ("text", t)])),
    ("claims", Json.arr (o.claims.map Json.str))]

def readName (s : String) : Name := s.splitOn "." |>.foldl (fun n p ↦ .str n p) .anonymous

unsafe def fetch (m : String) : IO Environment := do
  enableInitializersExecution
  importModules #[{ module := readName m }] {} (loadExts := true)

unsafe def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut bad : UInt32 := 0
  let mut last : Option (String × Environment) := none
  for a in args do
    let [n, ms] := a.splitOn "=" | IO.eprintln s!"premises: NAME=MODULE,... and not {a}"; return 2
    let name := readName n
    let mut done := false
    let mut why := "no module has it"
    for m in ms.splitOn "," do
      unless done do
        try
          let env ← match last with
            | some (m', env) => if m' == m then pure env else fetch m
            | none => fetch m
          last := some (m, env)
          if env.contains name then
            let opts := (({} : Options).set `pp.fullNames false).set `pp.maxSteps (20000 : Nat)
            let ctx : Core.Context := { fileName := "premises", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000, options := opts }
            let (j, _) ← ((premisesOf name).run' {}).toIO ctx { env }
            IO.println (j.setObjVal! "module" m).compress
            done := true
        catch e => why := s!"{m}: {e}"
    unless done do
      bad := 1
      IO.println (Json.mkObj [("const", n), ("error", oneLine why)]).compress
  return bad

end Premises

unsafe def main (args : List String) : IO UInt32 := Premises.run args
