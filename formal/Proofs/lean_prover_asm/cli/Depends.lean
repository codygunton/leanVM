import Lean

/-!
# `depends`

`lean --run cli/Depends.lean FILES ROOTS CONSTANT ...` says which statements rest on a constant. FILES has a line for each compiled module, its name and its `.olean` with a tab between; ROOTS has a
name in each line: a full name, or the last part of one. A CONSTANT is a full name or the last part of one too.

For each root it follows the constants of the terms, down to the core library, Mathlib and Kraken, and prints a line, tab-separated: the root, the constants that its **statement** reaches (its type, and
the definitions there), and those that only its **proof** reaches. The modules' files are read one by one and not imported, so two modules with a common name do no harm: of a common name one is read.
-/

open Lean

namespace Depends

def library : List Name := [`Init, `Std, `Lean, `Mathlib, `Kraken, `Batteries, `Aesop, `Qq, `Plausible]

def last : Name → String | .str _ s => s | n => toString n

structure St where
  info : Std.HashMap Name ConstantInfo := {}
  /-- The targets, each with its bit. -/
  bits : Std.HashMap Name Nat := {}
  /-- What a constant reaches, without its proof if it is a theorem. -/
  statement : Std.HashMap Name Nat := {}
  /-- What it reaches. -/
  proof : Std.HashMap Name Nat := {}

abbrev M := StateRefT St IO

/-- The constants that `c` reaches, as a set of bits. An inductive type and its constructors name each other: one of them is entered while the other is open, which adds nothing. -/
partial def reach (inProofs : Bool) (c : Name) : M Nat := do
  let s ← get
  if let some b := (if inProofs then s.proof else s.statement)[c]? then return b
  let own := s.bits.getD c 0
  let put (b : Nat) : M Unit := modify fun s ↦ if inProofs then { s with proof := s.proof.insert c b } else { s with statement := s.statement.insert c b }
  put own
  let some i := s.info[c]? | return own
  let more := match i with
    | .thmInfo v => if inProofs then v.value.getUsedConstants else #[]
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  let mut b := own
  for d in i.type.getUsedConstants ++ more do
    unless library.contains d.getRoot do b := b ||| (← reach inProofs d)
  put b
  return b

unsafe def main (args : List String) : IO UInt32 := do
  let files :: roots :: targets := args | do IO.eprintln "usage: FILES ROOTS CONSTANT ..."; return 2
  let mut info : Std.HashMap Name ConstantInfo := {}
  for l in ← IO.FS.lines files do
    let [_, f] := l.splitOn "\t" | continue
    let parts := if ← System.FilePath.pathExists (f ++ ".private") then #[f, f ++ ".server", f ++ ".private"] else #[f]
    let mods ← readModuleDataParts (parts.map System.FilePath.mk)
    let some (data, _) := mods.back? | continue
    for c in data.constNames, i in data.constants do info := info.insert c i
  let wanted : Std.HashSet String := ((← IO.FS.lines roots).filter (· ≠ "")).foldl (·.insert ·) {}
  let mut bits : Std.HashMap Name Nat := {}
  let mut found : Std.HashSet String := {}
  let mut starts := #[]
  for (c, i) in info do
    let full := toString (privateToUserName c)
    let short := last c
    for t in targets, k in [0:targets.length] do
      if t == full || t == short then bits := bits.insert c (bits.getD c 0 ||| 1 <<< k); found := found.insert t
    if wanted.contains full || wanted.contains short then
      if i matches .thmInfo _ || i matches .defnInfo _ then starts := starts.push c
  for t in targets do unless found.contains t do IO.eprintln s!"no constant {t}"
  let names (b : Nat) : String := " ".intercalate ((targets.zipIdx.filter fun x ↦ b.testBit x.2).map (·.1))
  let go : M Unit := do
    for c in starts do
      let s ← reach false c
      let p ← reach true c
      IO.println s!"{privateToUserName c}\t{names s}\t{names (p ^^^ (p &&& s))}"
  go.run' { info, bits }
  return 0

end Depends

unsafe def main (args : List String) : IO UInt32 := Depends.main args
