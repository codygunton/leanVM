module

public meta import Bridge.RustcIngest.Core
public meta import Lean.Elab.Command
public meta import Lean.Parser.Module

namespace Ingest

open Lean Elab Command

public meta section

/-- Parse the generated module body in the importing module's environment. -/
def elaborateSource (path source : String) : CommandElabM Unit := do
  let input := Parser.mkInputContext source path
  let (_, initial, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    throwError "invalid generated module header: {path}"
  let mut state := initial
  repeat
    let (command, next, messages) := Parser.parseCommand input
      { env := ← getEnv, options := ← getOptions } state {}
    if messages.hasErrors then
      for message in messages.toList do
        logError (← message.data.toString)
      throwError "invalid generated command in {path}"
    if Parser.isTerminalCommand command then break
    -- Without info trees: the generated source is in no file, and the module's `.ilean` would collect a
    -- reference for every term of it.
    withReader (fun context => { context with fileName := path, fileMap := input.fileMap }) do
      withEnableInfoTree false <| elabCommand command
    state := next

/-- Function modules parse only their function; aggregate modules check the whole program. -/
def filesForModule {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (env : Environment) (names : Std.HashMap String String)
    (inputs : Array (String × String)) (path : String) : IO (Array File) := do
  let pieces := (path.splitOn "/").toArray
  if pieces.size ≥ 4 then
    let dir := pieces[2]!
    let name := (pieces[3]!.splitOn ".").head!
    if name != "Names" && name != "Offsets" && name != "Labels" && !(dir == "Common" && name == "Program") then
      let mut selected : Option (Fn I C) := none
      for (scheme, text) in inputs do
        if dir != "Common" && dir != dirOf scheme then continue
        let functions ← IO.ofExcept (functions (text.splitOn "\n").toArray)
        let some function := functions.find? (fun f => (names[f.name]? <|> shortName f.name) == some name)
          | throw <| IO.userError s!"{scheme}: missing function {name}"
        let function ← ingestFunction arch env names function
        if let some previous := selected then
          unless previous.lines == function.lines && previous.prog == function.prog do
            throw <| IO.userError s!"{function.sym} differs between schemes"
        selected := some function
      let some function := selected | throw <| IO.userError s!"missing function for {path}"
      return (fnModules arch dir function).1
  let schemes ← inputs.mapM fun (scheme, text) => ingestScheme arch env names scheme text
  emit arch env schemes

/-- The file at `rel` in the package of the module being elaborated: the package directory is the
nearest directory above the module's source file that holds a Lake configuration, so that the read
does not depend on the working directory. -/
def packageFile (rel : System.FilePath) : CommandElabM System.FilePath := do
  let file : System.FilePath := (← read).fileName
  let parts := file.components
  for k in (List.range parts.length).reverse do
    if k == 0 && file.isAbsolute then break
    let dir : System.FilePath := if k == 0 then "." else System.mkFilePath (parts.take k)
    if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
      return dir / rel
  throwError "no Lake package above {file}"

/-- Generated modules (path and source) that a module of the ingestion records for the modules that import it:
these elaborate their source from the record (`recordedSource`) and do not ingest the assembly again. -/
initialize recordExt : SimplePersistentEnvExtension File Unit ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ _ => (), addImportedFn := fun _ => () }

/-- The source of the module `path` as the modules this one imports recorded it: an error if none did, or if
two recorded different sources. -/
def recordedSource (path : String) : CommandElabM String := do
  let found := (recordExt.toEnvExtension.getState (← getEnv)).importedEntries.filterMap fun files =>
    (files.find? (·.1 == path)).map (·.2)
  let some source := found[0]?
    | throwError "no module that {path} imports recorded its source; run the ingestion's wrappers script"
  unless found.all (· == source) do throwError "two modules that {path} imports recorded different sources of it"
  return source

/-- Records the generated files `recorded` for the modules that import this one, then elaborates the module
`path` of `files`. -/
def elaborateFile (files recorded : Array File) (path missing : String) : CommandElabM Unit := do
  for file in recorded do modifyEnv (recordExt.addEntry · file)
  let some (_, source) := files.find? (·.1 == path) | throwError missing
  elaborateSource path source

/-- Whether `elaborateModule` elaborates the module `path` from a record (`recordFor`): the root module, a
function's module, and a scheme's `Offsets` and `Labels`; not a scheme's `Names`, nor the shared functions'
program. -/
def readsRecord (path : String) : Bool :=
  match path.splitOn "/" with
  | [_, "Code.lean"] => true
  | [_, "Code", dir, file] => file != "Names.lean" && !(dir == "Common" && file == "Program.lean")
  | _ => false

/-- What the module `path` of `elaborateModule` records of the generated `files`: a function's `Names` the
function's module, a scheme's program its `Offsets` and `Labels` and the root module. -/
def recordFor (ns path : String) (files : Array File) : Array File :=
  let pieces := path.splitOn "/"
  let stem := (path.dropEnd ".lean".length).toString
  if pieces.length ≥ 5 && pieces.getLast? == some "Names.lean" then files.filter (readsRecord ·.1)
  else if pieces.length == 3 && files.any (·.1 == s!"{stem}/Offsets.lean") then
    files.filter fun (p, _) => p == s!"{stem}/Offsets.lean" || p == s!"{stem}/Labels.lean" || p == s!"{ns}/Code.lean"
  else #[]

/-- The assembly `asm` and optional naming and alignment files are package-relative,
Lake-tracked inputs of every reader module. Each scheme is ingested from `asm`, except by a module that an
imported module recorded (`readsRecord`). -/
def elaborateModule {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (ns path : String) (asm : String) (schemes : Array String) (names : Option String)
    (zeroAlignsFile : Option String := none) : CommandElabM Unit := do
  if readsRecord path then
    return ← elaborateSource path (← recordedSource path)
  let zeroAligns ← match zeroAlignsFile with
    | some file => do
      let text ← IO.FS.readFile (← packageFile file)
      some <$> IO.ofExcept (parseZeroAligns text)
    | none => pure base.zeroAligns
  let arch := { base with ns, labels := labelsFor schemes, zeroAligns }
  let assembly ← IO.FS.readFile (← packageFile asm)
  let inputs := schemes.map fun scheme => (scheme, assembly)
  let names ← match names with
    | some file => readNames (← packageFile file)
    | none => pure {}
  let files ← filesForModule arch (← getEnv) names inputs path
  elaborateFile files (recordFor ns path files) path
    s!"the assembly does not produce module {path}; run {wrappersScript schemes}"

/-- Ingest one function from the package-relative assembly `asm`, with the zero-padding alignment table `aligns`,
directly into the current module: all its modules, or with `part` only the one named `part` of the function split
into parts (`fnModules` with `split`): `Names`, which records the function's other modules, or `Part<p>` or
`short` for the function's module that joins them, which import `Names` and elaborate what it recorded. -/
def elaborateFnFrom {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (asm aligns ns dir fnSym short : String) (lbl : String := short)
    (part : Option String := none) (jumps : Bool := false) : CommandElabM Unit := do
  let mod := s!"{ns}.Code.{dir}.{short}"
  let path? := part.map fun m => modPath (if m == short then mod else s!"{mod}.{m}")
  if let some path := path? then
    if part != some "Names" then
      return ← elaborateSource path (← recordedSource path)
  let assembly ← IO.FS.readFile (← packageFile asm)
  let zeros ← IO.FS.readFile (← packageFile aligns)
  let arch := { base with ns, labels := true, zeroAligns := some (← IO.ofExcept (parseZeroAligns zeros)) }
  -- Only the function's text, from its label to the first end label after it, is split into lines and read.
  let [_, rest] := assembly.splitOn s!"\n{fnSym}:\n"
    | throwError "{asm}: the label {fnSym} is not there once"
  let body :: tail :: _ := rest.splitOn "\n.Lfunc_end"
    | throwError "{asm}: {fnSym} has no end"
  let text := s!"{fnSym}:\n{body}\n.Lfunc_end{(tail.splitOn "\n").head!}"
  let #[rawFn] ← IO.ofExcept (functions (text.splitOn "\n").toArray)
    | throwError "{asm}: the text of {fnSym} is not one function"
  let names : Std.HashMap String String := ({} : Std.HashMap String String).insert fnSym short
  let fn ← ingestFunction arch (← getEnv) names rawFn (some lbl)
  let (files, _) := fnModules arch dir fn (split := part.isSome) (jumps := jumps)
  match path? with
  | none => for (p, src) in files do elaborateSource p src
  | some path =>
    elaborateFile files (files.filter (·.1 != path)) path
      s!"{fnSym} has no module {path}; run the ingestion's ingest/wrappers.sh"

/-- Ingest one function from `rustc/asm/{stem}-{target}.s` directly into the current module. -/
def elaborateSingleFn {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (stem target ns dir fnSym short : String) : CommandElabM Unit :=
  elaborateFnFrom base s!"rustc/asm/{stem}-{target}.s" s!"rustc/asm/{stem}-{target}.aligns" ns dir fnSym short

end

end Ingest
