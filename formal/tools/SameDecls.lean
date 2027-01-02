import Lean

/-!
# Whether two builds declare the same

`lake env lean --run ../../tools/SameDecls.lean OLD NEW [DIR...]`, from a project's directory: OLD and NEW are
two builds' `.lake/build/lib/lean`, DIR subdirectories of them (default: all). For each module under DIR: whether
both builds have it, whether its `.olean` parts and `.ir` files are the same bytes, and, where the `.olean` parts
differ, whether its declarations are the same: names, kinds, universe parameters, types and values, binder names
included, at each level of the module system (`.olean`, `.olean.server`, `.olean.private`), and its imports. The
exit status is 0 only if every module is in both builds, with the same declarations and the same IR.
-/

open Lean

def kind : ConstantInfo → Nat
  | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3 | .quotInfo _ => 4
  | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7

def sameConst (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type.equal b.type &&
  (match a.value? (allowOpaque := true), b.value? (allowOpaque := true) with
    | some x, some y => x.equal y
    | none, none => true
    | _, _ => false) &&
  a.isUnsafe == b.isUnsafe && a.isPartial == b.isPartial && kind a == kind b

def sameData (a b : ModuleData) : Bool :=
  a.imports.map (·.module) == b.imports.map (·.module) && a.constNames == b.constNames &&
  a.constants.size == b.constants.size && (a.constants.zip b.constants).all fun (x, y) => sameConst x y

/-- The parts of the module whose `.olean` is `f`, in the order `saveModuleDataParts` wrote them. -/
def parts (f : String) : IO (Array System.FilePath) := do
  let mut fs : Array System.FilePath := #[f]
  for s in [".server", ".private"] do
    if ← System.FilePath.pathExists (f ++ s) then fs := fs.push (f ++ s)
  return fs

def sameBytes (a b : System.FilePath) : IO Bool := do
  if !(← a.pathExists) && !(← b.pathExists) then return true
  if !(← a.pathExists) || !(← b.pathExists) then return false
  return (← IO.FS.readBinFile a) == (← IO.FS.readBinFile b)

unsafe def main (args : List String) : IO UInt32 := do
  let old :: new :: dirs := args | IO.eprintln "usage: SameDecls.lean OLD NEW [DIR...]"; return 2
  let dirs := if dirs.isEmpty then [""] else dirs
  let mut mods : Array String := #[]
  for d in dirs do
    for root in [old, new] do
      let dir : System.FilePath := root / d
      if ← dir.isDir then
        for f in ← dir.walkDir do
          if f.extension == some "olean" then
            let rel := ((f.toString.drop root.length).dropWhile (· == '/')).toString
            unless mods.contains rel do mods := mods.push rel
  let mut bytes := 0
  let mut decls := 0
  let mut bad := 0
  for rel in mods.qsort (· < ·) do
    let (a, b) := (s!"{old}/{rel}", s!"{new}/{rel}")
    unless (← System.FilePath.pathExists a) && (← System.FilePath.pathExists b) do
      IO.println s!"only in one build: {rel}"; bad := bad + 1; continue
    let ir := (rel.dropEnd ".olean".length).toString
    for s in [".ir", ".ir.sig"] do
      unless ← sameBytes s!"{old}/{ir}{s}" s!"{new}/{ir}{s}" do
        IO.println s!"other IR: {ir}{s}"; bad := bad + 1
    let (pa, pb) := (← parts a, ← parts b)
    if pa.size == pb.size && (← (pa.zip pb).allM fun (x, y) => sameBytes x y) then
      bytes := bytes + 1; continue
    let (da, db) := (← readModuleDataParts pa, ← readModuleDataParts pb)
    if da.size == db.size && (da.zip db).all (fun ((x, _), (y, _)) => sameData x y) then
      decls := decls + 1
    else
      IO.println s!"other declarations: {rel}"; bad := bad + 1
  IO.println s!"{mods.size} modules: {bytes} the same bytes, {decls} other bytes with the same declarations, {bad} problems"
  return if bad == 0 then 0 else 1
