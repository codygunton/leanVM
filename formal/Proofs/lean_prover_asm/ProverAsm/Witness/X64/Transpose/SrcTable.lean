module

public import ProverAsm.Witness.X64.Transpose.Stage

/-!
# `src_rows` and `decide_rows`: a check split into one kernel decision per row

- `src_rows tab := S, base, r, lo, stride`: the theorems `tab.row_0` to `tab.row_63`,
  `RowOk S base r lo stride z (tab.getD z []) = true`, each by `decide +kernel`, so that each
  evaluates one word's form; and `tab.ok : TabOk S base r lo stride tab`, their conjunction. The
  table `tab` is a literal that `scripts/transpose-tables.lean` writes.
- `decide_rows name := f`: the theorems `name.r_0` to `name.r_63`, `f z = true`, each by
  `decide +kernel`; and `name : AllBelow (fun z ↦ f z = true) 64`.

Both expand to plain declarations, one kernel check each.
-/

namespace ProverAsm.Witness.X64.Transpose

open Lean

/-- The conjunction of the theorems `rows`, as `AllBelow`. -/
meta def allBelowOf (rows : Array Ident) : MacroM (TSyntax `term) := do
  let mut pf ← `(allBelow_zero _)
  for r in rows do
    pf ← `(allBelow_succ $pf $r)
  return pf

/-- `src_rows tab := S, base, r, lo, stride`: `tab.row_z` for `z < 64` and `tab.ok`. -/
syntax (name := srcRows) "src_rows " ident " := " term ", " num ", " num ", " num ", " num : command

macro_rules
  | `(src_rows $t := $s, $b, $r, $lo, $st) => do
    let rows := (List.range 64).toArray.map fun z ↦ mkIdent (t.getId ++ .mkSimple s!"row_{z}")
    let mut cmds : Array (TSyntax `command) := #[]
    for z in List.range 64 do
      let zl := Syntax.mkNumLit (toString z)
      cmds := cmds.push (← `(command|
        theorem $(rows[z]!) : RowOk $s $b $r $lo $st $zl (List.getD $t $zl []) = true := by
          decide +kernel))
    let ok := mkIdent (t.getId ++ `ok)
    cmds := cmds.push (← `(command| theorem $ok : TabOk $s $b $r $lo $st $t := $(← allBelowOf rows)))
    return mkNullNode cmds

/-- `decide_rows name := f`: `name.r_z : f z = true` for `z < 64` and
`name : AllBelow (fun z ↦ f z = true) 64`. -/
syntax (name := decideRows) "decide_rows " ident " := " term : command

macro_rules
  | `(decide_rows $n := $f) => do
    let rows := (List.range 64).toArray.map fun z ↦ mkIdent (n.getId ++ .mkSimple s!"r_{z}")
    let mut cmds : Array (TSyntax `command) := #[]
    for z in List.range 64 do
      let zl := Syntax.mkNumLit (toString z)
      cmds := cmds.push (← `(command| theorem $(rows[z]!) : $f $zl = true := by decide +kernel))
    cmds := cmds.push (← `(command|
      theorem $n : AllBelow (fun z ↦ $f z = true) 64 := $(← allBelowOf rows)))
    return mkNullNode cmds

end ProverAsm.Witness.X64.Transpose
