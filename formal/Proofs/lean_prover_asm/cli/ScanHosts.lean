import Lean.Environment
import Lean.Util.FoldConsts

/-!
# `scan-hosts`

`lean --run cli/ScanHosts.lean [--partial] [--build-dir NAME] PACKAGE...` reads the compiled modules of the packages (default: this one and `../prover_end`) and reports each theorem whose type, and each definition whose type or value, speaks of one fixed machine:
a constant with no parameter but numbers whose type is `Host`, `Kraken.Labels` or `Runtime`, or a definition that speaks of such a constant.

A theorem of the proof is for each host. If its `variable` line has no `[Host]` and a module it imports has a global instance, Lean takes that instance and the theorem is about a model machine only. The text does not show it; the type does.

- `allowed`: the modules that build model machines, or examples on them, and single declarations, each with its reason, by the prefix of their names. They are read, not reported.
- A module with a source and no compiled file is an error, unless `--partial` is given.
- `--build-dir NAME`: the compiled files are in `.lake/NAME` of each package (default `build`).

It reads the files of each module by itself, so modules that no module can import together are no problem. Exit status 0 with no report, 1 with one, 2 if a file is missing.
-/

open Lean System

namespace ScanHosts

/-- The types of the machines and of the library's model. -/
def machineTypes : List Name := [`Host, `NativeRustcArm.Host, `Kraken.Labels, `ProverAsm.Runtime.Runtime]

/-- What is not reported: the witnesses, and declarations that name an empty machine for a check of the kernel. -/
def allowed : List Name := [`ProverAsm.Witness, `ProverAsm.Runtime.LibcWitness, `ProverAsm.Runtime.Witness, `ProverX64V3Clmul.Runtime.Witness, `ProverX64V3Clmul.Pool.FinishCall.WitnessTwo,
  `ProverX64V3Clmul.Mle.MleEval.Witness, `ProverX64V3Clmul.DropGlue.VecVec.Witness, `ProverX64V3Clmul.Ntt.Transpose.Witness, `ProverX64V3Clmul.Ntt.DeepMsg.State, `ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat, `ProverX64V3Clmul.KeccakGkr.OpenFolds.Sat,
  `ProverX64V3Clmul.KeccakGkr.OpenFolds2.Sat, `ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat, `ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSitesSat, `ProverAsm.Transcript.X64Tier.Grind.DispatchWitness,
  `ProverEnd.ColdRun, `ProverEnd.ColdRunRefused, `ProverEnd.ProveEntry, `ProverEnd.PacketCallHolds, `ProverEnd.EntryTwo, `ProverEnd.BuildTwo,
  -- examples that a premise is needed
  `ProverAsm.Runtime.X64.Spawn.MinStackAbsentCounter, `ProverAsm.Runtime.X64.Spawn.StackBudgetCounter,
  -- the conditions of a leaf read no label: each host has them where the machine with no label has
  `ProverAsm.Bus.X64.LayoutTables.Placed.S2, `ProverAsm.Bus.X64.LayoutTables.Placed.KC, `ProverAsm.Bus.X64.LayoutTables.VC.Spec,
  -- the premises of the end statement hold together, and entries that it refuses, on a model host
  `ProverX64V3Clmul.Shim.ExecuteJoin.Example, `ProverX64V3Clmul.Shim.ExecuteJoin.Wrong,
  -- the premises of two jobs hold together, on a model machine
  `ProverX64V3Clmul.Whir.Chunks.Example,
  -- the model runtime meets a premise
  `ProverAsm.Runtime.DrainWalk.ownFixed_witness]

/-- Is a constant of type `e` one machine, for numbers at most? -/
partial def isMachine : Expr → Bool
  | .forallE _ d b _ => (d.getAppFn.constName? matches some ``Nat | some ``BitVec | some ``Int64) && isMachine b
  | .mdata _ e => isMachine e
  | e => (e.getAppFn.constName?.map machineTypes.contains).getD false

/-- A module of examples, by the last part of its name: a state on a model machine that meets a job's premises (`Sat`, `Example`), or entries that a text refuses (`Wrong`). -/
def isExample (m : Name) : Bool := [`Sat, `Example, `Wrong].any (m.componentsRev.head? == some ·)

structure Mod where
  name : Name
  constants : Array ConstantInfo

/-- The module's constants with their values: those of the last of its files. -/
def readMod (name : Name) (olean : FilePath) : IO Mod := do
  let parts ← #[olean, olean.addExtension "server", olean.addExtension "private"].filterM (·.pathExists)
  let data ← readModuleDataParts parts
  return ⟨name, (data.back?.map (·.1.constants)).getD #[]⟩

/-- The value of a definition. A proof is not read. -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- The constants of `bad` that the type of `c` speaks of, or its value if it is a definition. -/
def mentions (bad : NameSet) (c : ConstantInfo) : Array Name :=
  let ns := c.type.getUsedConstants ++ ((valueOf c).map (·.getUsedConstants)).getD #[]
  (ns.filter fun n ↦ bad.contains n && n != c.name).toList.eraseDups.toArray

/-- The work on each module, on many threads. -/
def onMods {α : Type} (mods : Array Mod) (f : Mod → Array α) : Array α :=
  (mods.map fun m ↦ Task.spawn fun _ ↦ f m).foldl (fun r t ↦ r ++ t.get) #[]

def main (args : List String) : IO UInt32 := do
  let part := args.contains "--partial"
  let (dir, pkgs) := match args.filter (· != "--partial") with
    | "--build-dir" :: d :: l => (d, l)
    | l => ("build", l)
  if let some a := pkgs.find? (·.startsWith "-") then
    IO.eprintln s!"unknown option: {a}"
    return 2
  let pkgs := if pkgs.isEmpty then [".", "../prover_end"] else pkgs
  let mut mods : Array Mod := #[]
  let mut missing : Array Name := #[]
  let mut tasks : Array (Task (Except IO.Error Mod)) := #[]
  for pkg in (pkgs : List String) do
    let root : FilePath := ⟨pkg⟩
    for top in ← root.readDir do
      unless (← top.path.isDir) && !top.fileName.startsWith "." && top.fileName != "cli" do continue
      for f in ← top.path.walkDir (fun p ↦ return p.fileName != some ".lake") do
        unless f.extension == some "lean" do continue
        let parts : List String := (f.withExtension "").components.drop root.components.length
        let name := parts.foldl (fun n s ↦ .str n s) Name.anonymous
        let olean : FilePath := parts.foldl (fun (p : FilePath) (s : String) ↦ p / s) (root / ".lake" / dir / "lib" / "lean")
        let olean : FilePath := olean.toString ++ ".olean"
        if ← olean.pathExists then tasks := tasks.push (← IO.asTask (readMod name olean))
        else missing := missing.push name
  for t in tasks do
    mods := mods.push (← IO.ofExcept t.get)
  if mods.isEmpty then
    IO.eprintln "no compiled module"
    return 2
  -- the machines, then each definition that speaks of one
  let machines := onMods mods fun m ↦ m.constants.filterMap fun c ↦ match c with
    | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ => if isMachine c.type then some c.name else none
    | _ => none
  for t in machineTypes do
    unless part || !missing.isEmpty || mods.any (·.constants.any fun c ↦ c.type.getUsedConstants.contains t) do
      IO.eprintln s!"no constant speaks of {t}: is it still the name of the type?"
      return 2
  let mut bad : NameSet := machines.foldl (·.insert ·) {}
  let mut again := true
  while again do
    let now := bad
    let new := onMods mods fun m ↦ m.constants.filterMap fun c ↦
      if (valueOf c).isSome && !now.contains c.name && !(mentions now c).isEmpty then some c.name else none
    bad := new.foldl (·.insert ·) bad
    again := !new.isEmpty
  let all := bad
  let hits := onMods mods fun m ↦ if isExample m.name || allowed.any (·.isPrefixOf m.name) then #[] else m.constants.filterMap fun c ↦
    if c.name.isInternalDetail || allowed.any (·.isPrefixOf c.name) then none else
      let ns := mentions all c
      if ns.isEmpty then none else some s!"{m.name}: {privateToUserName c.name}: {ns.toList.map privateToUserName}"
  for h in hits do IO.println h
  unless part do for n in missing do IO.eprintln s!"not compiled: {n}"
  IO.println s!"scan-hosts: {mods.size} modules, {missing.size} not compiled, {machines.size} machines, {hits.size} reports"
  return if !hits.isEmpty then 1 else if missing.isEmpty || part then 0 else 2

end ScanHosts

def main (args : List String) : IO UInt32 := ScanHosts.main args
