import Lean

/-!
# The jump tables the proofs state

`lake env lean --run cli/DumpJumpTables.lean`, from `Proofs/lean_prover_asm` after building the modules of `roots`:
the relative jump tables (`.long target - table`) that the proofs state, and those the image lists, for
`Bridge/rustc_prover/ingest/rodata-closure.py --tables` (`rodata.sh` joins this output to `dump-tables`'). The
program imports `roots` with their private parts and reads the declarations; it links no code of them, so it needs
their `.olean` files only.

One line per table a proof states: `@jt`, the hypothesis, the table's label, the number of targets and the targets in
order, space-separated, tab-separated. The tables:

* every `RelJtAt _ _ jt targets` with closed `jt` and `targets` in the type or the value of a declaration of the
  scanned modules (`relJtSites`);
* every `JumpTab _ _ jt n target` and `JumpAt _ _ jt target` (38 entries) with closed `jt`, `n` and `target` there
  (`jumpTabSites`), its targets `target 0` to `target (n - 1)`: the setups' (`Statement/Runtime/Setup.lean`);
* `HintsJtAt` (`hintsJtLabel`, `hintsJtTargets`), `ProgramNew.JumpTablesOk` (each of `ProgramNew.jumpTables`) and
  `JTEntryAt` (`fixupsJT`, `fixupsArm` up to its first empty label); `ValueColumnJtElf` (`valueColumnJtLabel`,
  `valueColumnArms`, the arms' labels by entry); `GatheredJtElf` (the one `.LJTI…` label it names, `gatheredArms`);
  `offsetCoordsJT` with `offsetCoordsArms`, the statement's table of `offset_coords`, which no contract states yet;
* `DecodeOp.TableAt` and `JumpTableAt`, which state their targets as directive indices of the function's code
  (`armAt`, `jumpTargets`): each target is the label of that directive of the ingested `code`, else
  `?directive<i>`, which the check rejects;
* `walk::<Mem>`'s `WalkMem.JtAt` (its three tables `jtLabel t`, `t < 3`, each of `jtSize t` entries, entry `j`
  the directive index `jtTarget t j` of `ExecuteMem.code`, read as above) and `walk::<Segment>`'s
  `SegRun.SegJtAt` (its two tables `segJtLabel t`, `t < 2`, the targets `segJtTargets t`, labels).

Then one line per `.LJTI…` entry of the image's list `proverRelro` (`relroSites`): `@jtrelro`, `proverRelro`, the
label, the number of its `.rel32` targets and the targets in order. The generator of the list writes them from the
assembly, so such a line is no proof's statement: `rodata-closure.py` compares it with the assembly, and asks beside it
an `@jt` line or an entry of `unstated_jump_tables` in `rodata-contracts.json`.

Then one line `@jtlabel`, the label and a declaration that names it, for every string literal `.LJTI…` in the type
or the value of a declaration of the scanned modules (`jtLabels`): the check fails on such a label that no `@jt`
line states and `unstated_jump_tables` does not list.
The scanned modules are the statement's (`Bridge.ProverAsm`) and the proofs' (`ProverX64V3Clmul`,
`ProverAsm`) that `roots` import, not the ingested code; a theorem's proof is not scanned. The values are computed by
reduction (`whnf`), not by running code.
-/

open Lean Meta

/-- The modules whose declarations state the jump tables, with all they import, and the ingested code whose labels
`JumpTableAt`'s directive indices name (`Shim/Contracts.lean` does not import it). -/
def roots : Array Name :=
  #[`ProverX64V3Clmul.Shim.Contracts, `ProverX64V3Clmul.Shim.Start.Callees, `ProverAsm.Runtime.FinishSite,
    `ProverAsm.Runtime.SetupDefs, `ProverX64V3Clmul.Shim.Start.EntryJumpTables, `Bridge.ProverAsm.StatementX64.Rodata,
    `ProverAsm.Bus.X64.LayoutTables.Contract, `ProverAsm.Contract.Bus.Callees,
    `ProverAsm.Contract.Commit.TransformJobs,
    `Bridge.ProverAsm.Statement.Build.X64,
    `Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve, `ProverX64V3Clmul.Execute.WalkMem.Contract,
    `ProverX64V3Clmul.Execute.SegRun.Worker.Contract, `Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem]

/-- The modules the scans read: the statement's and the proofs', not the ingested code. -/
def scannedModule (m : Name) : Bool :=
  m.getRoot == `ProverX64V3Clmul || m.getRoot == `ProverAsm || (`Bridge.ProverAsm).isPrefixOf m

/-- The subterms of `e` that satisfy `p`, each distinct subterm visited once. -/
partial def subterms (p : Expr → Bool) (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun s ↦ (s.1.insert e, if p e then s.2.push e else s.2)
  match e with
  | .app f x => subterms p f; subterms p x
  | .lam _ t b _ | .forallE _ t b _ => subterms p t; subterms p b
  | .letE _ t v b _ => subterms p t; subterms p v; subterms p b
  | .mdata _ b | .proj _ _ b => subterms p b
  | _ => pure ()

/-- Each scanned declaration's name with each subterm of its type and, for a definition, of its value that
satisfies `p`, by name. -/
def scan (env : Environment) (p : Expr → Bool) : Array (Name × Expr) := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless scannedModule mods[i.toNat]! do continue
    let es := match ci with
      | .defnInfo d => #[ci.type, d.value]
      | _ => #[ci.type]
    for e in es do
      let ((), (_, hits)) := (subterms p e).run ({}, #[])
      for h in hits do out := out.push (n, h)
  return out.qsort fun a b ↦ a.1.toString < b.1.toString

/-- The elements of a list that reduces to a literal. -/
partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← listElems e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  throwError "not a list: {e}"

def str (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | e => throwError "not a string: {e}"

/-- A numeral: a literal, `OfNat.ofNat _ n _`, or a definition whose value is one. Read off the terms, not by
`whnf`, which an environment imported without its extensions does not take through instances. -/
partial def nat (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | .const n _ =>
    let some (.defnInfo d) := (← getEnv).find? n | throwError "not a number: {e}"
    nat d.value
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then nat e.appFn!.appArg! else throwError "not a number: {e}"

def strs (e : Expr) : MetaM (List String) := do (← listElems e).mapM str

/-- One reduction step of `e` for the readers below: `whnfCore` (beta, a matcher on literals, a projection), else
the head constant's definition unfolded once. `whnf` does not do: it runs a `List.getD` into `Option.rec` over
`getElem?` and stops there. -/
def step? (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  unfoldDefinition? e

/-- The elements of a list: a literal (`List.cons`, `List.nil`), `List.map f l` of one (`f` applied to each element),
`List.flatten` of one, or one a step makes so. -/
partial def listE (e : Expr) : MetaM (List Expr) := do
  let e := e.headBeta
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← listE e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.map 4 then
    let a := e.getAppArgs
    return (← listE a[3]!).map (mkApp a[2]! ·)
  if e.isAppOfArity ``List.flatten 2 then return (← (← listE e.appArg!).mapM listE).flatten
  match ← step? e with
  | some e' => listE e'
  | none => throwError "not a list: {e}"

/-- A numeral: one `nat` reads, `List.getD` of a literal list at a numeral, or one a step makes so (an application
such as `jtSize 0` or `jtTarget 0 3`). -/
partial def natW (e : Expr) : MetaM Nat := do
  let e := e.headBeta
  let r ← try (some <$> nat e) catch _ => pure none
  if let some n := r then return n
  if e.isAppOfArity ``List.getD 4 then
    let a := e.getAppArgs
    return ← natW ((← listE a[1]!).getD (← natW a[2]!) a[3]!)
  match ← step? e with
  | some e' => natW e'
  | none => throwError "not a number: {e}"

/-- The truth of an equation of numerals, or of an `∨`, `∧` or `¬` of such. -/
partial def propE (e : Expr) : MetaM Bool := do
  if e.isAppOfArity ``Eq 3 then return (← natW e.appFn!.appArg!) == (← natW e.appArg!)
  if e.isAppOfArity ``Or 2 then return (← propE e.appFn!.appArg!) || (← propE e.appArg!)
  if e.isAppOfArity ``And 2 then return (← propE e.appFn!.appArg!) && (← propE e.appArg!)
  if e.isAppOfArity ``Not 1 then return !(← propE e.appArg!)
  throwError "not an equation of numerals: {e}"

/-- A string: a literal, one built by `s!` (`++` of strings and `toString` of strings and numerals; `whnf` does not
fold `String.append`), an `if` on numerals, `List.getD` of a literal list at a numeral, or one a step makes so (an
application such as `jtLabel 0`). -/
partial def strE (e : Expr) : MetaM String := do
  let e := e.headBeta
  if let .lit (.strVal s) := e then return s
  if e.isAppOfArity ``HAppend.hAppend 6 then return (← strE e.appFn!.appArg!) ++ (← strE e.appArg!)
  if e.isAppOfArity ``String.append 2 then return (← strE e.appFn!.appArg!) ++ (← strE e.appArg!)
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    return ← strE (if ← propE a[1]! then a[3]! else a[4]!)
  if e.isAppOfArity ``List.getD 4 then
    let a := e.getAppArgs
    return ← strE ((← listE a[1]!).getD (← natW a[2]!) a[3]!)
  if e.isAppOfArity ``ToString.toString 3 then
    let x := e.appArg!
    if (← whnf (← inferType x)).isConstOf ``String then return ← strE x
    return toString (← natW x)
  match ← step? e with
  | some e' => strE e'
  | none => throwError "not a string: {e}"

/-- The labels of the ingested function `ns`'s `code` by directive index, from the ingest's kernel-checked facts
`code[o]? = some (.label l)` (one per label, `RustcIngest/Core.lean`). -/
def codeLabels (env : Environment) (ns : Name) : MetaM (Std.HashMap Nat String) := do
  let code := ns ++ `code
  let mut out := {}
  for (n, ci) in env.constants.map₁.toList do
    unless ns.isPrefixOf n do continue
    let .thmInfo _ := ci | continue
    let t := ci.type
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := t.appFn!.appArg!
    let rhs := t.appArg!
    unless rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isAppOfArity `Kraken.Directive.label 3 do continue
    let args := lhs.getAppArgs
    unless lhs.getAppFn.isConstOf ``GetElem?.getElem? && args.size == 7 && args[5]!.isConstOf code do continue
    out := out.insert (← nat args[6]!) (← str rhs.appArg!.appArg!)
  return out

/-- The label of directive `i` in `labels`, else `?directive<i>`. -/
def labelAt (labels : Std.HashMap Nat String) (i : Nat) : String := labels.getD i s!"?directive{i}"

def jtLine (src : Name) (jt : String) (targets : List String) : String :=
  s!"@jt\t{src}\t{jt}\t{targets.length}\t{" ".intercalate targets}"

/-- No variable is free in `e`: a lemma about any table (its label or targets a bound variable) states none. -/
def closed (e : Expr) : Bool := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar

/-- The distinct closed tables and targets of the `RelJtAt` the scanned declarations state. -/
def relJtSites (env : Environment) : MetaM (Array String) := do
  let mut seen : Std.HashSet (String × List String) := {}
  let mut out := #[]
  for (n, e) in scan env (·.isAppOfArity `ProverX64V3Clmul.Shim.RelJtAt 4) do
    let args := e.getAppArgs
    unless closed args[2]! && closed args[3]! do continue
    let t := (← str args[2]!, ← strs args[3]!)
    if seen.contains t then continue
    seen := seen.insert t
    out := out.push (jtLine n t.1 t.2)
  return out

/-- The distinct closed tables and targets of the `JumpTab` and `JumpAt` the scanned declarations state. -/
def jumpTabSites (env : Environment) : MetaM (Array String) := do
  let tab := `ProverAsm.Runtime.JumpTab
  let at38 := `ProverAsm.Runtime.JumpAt
  for n in [tab, at38] do
    unless env.contains n do throwError "no {n}"
  let mut seen : Std.HashSet (String × List String) := {}
  let mut out := #[]
  for (n, e) in scan env (fun e ↦ e.isAppOfArity tab 5 || e.isAppOfArity at38 4) do
    let args := e.getAppArgs
    unless (args.extract 2 args.size).all closed do continue
    -- `JumpAt d t target` is `JumpTab d t 38 target`: its size is read off that definition
    let args ← if args.size == 5 then pure args else do
      let some e ← unfoldDefinition? e | throwError "JumpAt does not unfold"
      unless e.isAppOfArity tab 5 do throwError "JumpAt is not a JumpTab: {e}"
      pure e.getAppArgs
    let targets ← (List.range (← natW args[3]!)).mapM fun i ↦ strE (mkApp args[4]! (mkNatLit i))
    let t := (← strE args[2]!, targets)
    if seen.contains t then continue
    seen := seen.insert t
    out := out.push (jtLine n t.1 t.2)
  return out

/-- The `.LJTI…` entries of the image's list `proverRelro`, each with its targets, which must all be `.rel32`. -/
def relroSites : MetaM (Array String) := do
  let mut out := #[]
  for t in ← listE (mkConst `ProverAsm.Statement.X64.proverRelro) do
    unless t.isAppOfArity ``Prod.mk 4 do throwError "not a pair: {t}"
    let l ← strE t.appFn!.appArg!
    unless l.startsWith ".LJTI" do continue
    let targets ← (← listE t.appArg!).mapM fun i ↦ do
      unless i.isAppOfArity `NativeRustcX64.BinaryBridge.RelroItem.rel32 1 do
        throwError "{l} of proverRelro: not a `.rel32`: {i}"
      strE i.appArg!
    out := out.push s!"@jtrelro\tproverRelro\t{l}\t{targets.length}\t{" ".intercalate targets}"
  return out

/-- Each `.LJTI…` string literal of the scanned declarations, with the first declaration naming it. -/
def jtLabels (env : Environment) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for (n, e) in scan env (fun | .lit (.strVal s) => s.startsWith ".LJTI" | _ => false) do
    let .lit (.strVal s) := e | continue
    if seen.contains s then continue
    seen := seen.insert s
    out := out.push s!"@jtlabel\t{s}\t{n}"
  return out

def dump (env : Environment) : MetaM (Array String) := withTransparency .all do
  let c (n : Name) : Expr := mkConst n
  let mut out := (← relJtSites env) ++ (← jumpTabSites env)
  out := out.push (jtLine `ProverX64V3Clmul.Shim.HintsJtAt (← str (c `ProverX64V3Clmul.Shim.hintsJtLabel))
    (← strs (c `ProverX64V3Clmul.Shim.hintsJtTargets)))
  for t in ← listElems (c `ProverX64V3Clmul.Shim.ProgramNew.jumpTables) do
    let t ← whnf t
    unless t.isAppOfArity ``Prod.mk 4 do throwError "not a pair: {t}"
    out := out.push (jtLine `ProverX64V3Clmul.Shim.ProgramNew.JumpTablesOk (← str t.appFn!.appArg!)
      (← strs t.appArg!))
  -- `fixupsArm i` is `[…].getD i ""`: its list, read off its definition
  let some (.defnInfo arm) := env.find? `ProverAsm.Runtime.fixupsArm | throwError "no fixupsArm"
  let arms ← lambdaTelescope arm.value fun _ b ↦ do
    unless b.isAppOfArity ``List.getD 4 do throwError "fixupsArm is not a List.getD: {b}"
    strs b.appFn!.appFn!.appArg!
  out := out.push (jtLine `ProverAsm.Runtime.JTEntryAt (← str (c `ProverAsm.Runtime.fixupsJT)) arms)
  let idx (n : Name) : MetaM (List Nat) := do (← listElems (c n)).mapM nat
  let opLabels ← codeLabels env `ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp
  out := out.push (jtLine `ProverX64V3Clmul.Shim.DecodeOp.TableAt (← str (c `ProverX64V3Clmul.Shim.DecodeOp.tableLabel))
    ((← idx `ProverX64V3Clmul.Shim.DecodeOp.armAt).map (labelAt opLabels)))
  let proveLabels ← codeLabels env `ProverX64V3Clmul.Prove.LeanvmProverProve
  out := out.push (jtLine `ProverX64V3Clmul.Shim.JumpTableAt (← str (c `ProverX64V3Clmul.Shim.jumpTableLabel))
    ((← idx `ProverX64V3Clmul.Shim.jumpTargets).map (labelAt proveLabels)))
  out := out.push (jtLine `ProverAsm.Bus.X64.LayoutTables.ValueColumnJtElf
    (← str (c `ProverAsm.Bus.X64.LayoutTables.valueColumnJtLabel))
    (← strs (c `ProverAsm.Bus.X64.LayoutTables.valueColumnArms)))
  -- `walk::<Mem>`'s tables (`WalkMem.JtAt`: `∀ t < 3`), targets directive indices of `ExecuteMem.code`
  let memLabels ← codeLabels env `ProverX64V3Clmul.Execute.ExecuteMem
  for t in [0, 1, 2] do
    let app (n : Name) : Expr := mkApp (c n) (mkNatLit t)
    let size ← natW (app `ProverX64V3Clmul.Execute.WalkMem.jtSize)
    let targets ← (List.range size).mapM fun j ↦
      natW (mkApp (app `ProverX64V3Clmul.Execute.WalkMem.jtTarget) (mkNatLit j))
    out := out.push (jtLine `ProverX64V3Clmul.Execute.WalkMem.JtAt (← strE (app `ProverX64V3Clmul.Execute.WalkMem.jtLabel))
      (targets.map (labelAt memLabels)))
  -- `walk::<Segment>`'s tables (`SegRun.SegJtAt`: `∀ t < 2`), targets labels
  for t in [0, 1] do
    let app (n : Name) : Expr := mkApp (c n) (mkNatLit t)
    out := out.push (jtLine `ProverX64V3Clmul.Execute.SegRun.SegJtAt (← strE (app `ProverX64V3Clmul.Execute.SegRun.segJtLabel))
      (← (← listE (app `ProverX64V3Clmul.Execute.SegRun.segJtTargets)).mapM strE))
  out := out.push (jtLine `ProverAsm.Statement.Build.X64.offsetCoordsArms
    (← str (c `ProverAsm.Statement.Build.X64.offsetCoordsJT))
    (← strs (c `ProverAsm.Statement.Build.X64.offsetCoordsArms)))
  -- `GatheredJtElf` names its table by a literal: read off its definition
  let gElf := `ProverAsm.Contract.Commit.TransformJobs.GatheredJtElf
  let some (.defnInfo g) := env.find? gElf | throwError "no GatheredJtElf"
  let ((), (_, hits)) := (subterms (fun | .lit (.strVal s) => s.startsWith ".LJTI" | _ => false) g.value).run ({}, #[])
  let #[.lit (.strVal gLabel)] := hits | throwError "GatheredJtElf names not one jump table: {hits}"
  out := out.push (jtLine gElf gLabel (← strs (c `ProverAsm.Contract.Commit.TransformJobs.gatheredArms)))
  return out ++ (← relroSites) ++ jtLabels env

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map ({ module := ·, importAll := true })) {} (loadExts := false)
  let ctx : Core.Context :=
    { fileName := "DumpJumpTables", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  let (lines, _) ← ((dump env).run' {} {}).toIO ctx { env }
  for l in lines do IO.println l
  return 0
