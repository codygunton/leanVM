import Lean

/-!
# `check_hash`

`lean --run cli/CheckHash.lean FILES NAME ...` prints for each definition `NAME` (a row of the real-run check) a line, tab-separated: the name and the hash of its checks. FILES has a line for each `.olean` of
`ProverX64V3Clmul.Runtime.RealRun`.

The hash is over each definition of these modules that the row reaches, its type and its value, and over the statement of each theorem of these modules that names one of them. So it changes with a check, a helper of it, or the statement of a lemma
about it; not with a proof, a comment or another row. What the checks take from other modules (the specifications' own definitions) is not in it.
-/

open Lean

namespace CheckHash

unsafe def main (args : List String) : IO UInt32 := do
  let files :: names := args | do IO.eprintln "usage: FILES NAME ..."; return 2
  let mut info : Std.HashMap Name ConstantInfo := {}
  for f in ← IO.FS.lines files do
    let parts := if ← System.FilePath.pathExists (f ++ ".private") then #[f, f ++ ".server", f ++ ".private"] else #[f]
    let some (data, _) := (← readModuleDataParts (parts.map System.FilePath.mk)).back? | continue
    for c in data.constNames, i in data.constants do info := info.insert c i
  let uses (i : ConstantInfo) : Array Name := i.type.getUsedConstants ++ match i with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  let mut about : Std.HashMap Name (Array Name) := {}
  for (c, i) in info do
    if i matches .thmInfo _ then for d in i.type.getUsedConstants do if info.contains d then about := about.insert d ((about.getD d #[]).push c)
  let mut bad := 0
  for n in names do
    let some c := info.keys.find? fun c ↦ (privateToUserName c).toString == n | do IO.eprintln s!"no definition {n}"; bad := 1; continue
    let mut seen : NameSet := NameSet.empty.insert c
    let mut todo := #[c]
    while !todo.isEmpty do
      let d := todo.back!
      todo := todo.pop
      let some i := info[d]? | continue
      for e in uses i do
        if info.contains e && !seen.contains e then seen := seen.insert e; todo := todo.push e
    let mut all := seen
    for d in seen.toList do for t in about.getD d #[] do all := all.insert t
    let l := (all.toList.map fun d ↦ (toString d, d)).toArray.qsort fun a b ↦ a.1 < b.1
    let h := l.foldl (init := 7) fun (h : UInt64) (s, d) ↦ match info[d]? with
      | some (.thmInfo v) => mixHash h (mixHash (hash s) v.type.hash)
      | some i => mixHash h (mixHash (hash s) (mixHash i.type.hash ((i.value?.map Expr.hash).getD 0)))
      | none => h
    IO.println s!"{n}\t{String.ofList (Nat.toDigits 16 h.toNat)}"
  return bad

end CheckHash

unsafe def main (args : List String) : IO UInt32 := CheckHash.main args
