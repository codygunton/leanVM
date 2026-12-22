/-
  Writes the leaves of each table's walks in `RowSet::append`, of the tasks' loop
  (`ProverX64V3Clmul/Trace/Append/TasksLeaves.lean`) and of the publication
  (`ProverX64V3Clmul/Trace/Append/PubLeaves.lean`): it runs each walk of each table (`Tbl`) from
  its start state (`Trace/Append/Tbl.lean`, `Trace/Append/PubTbl.lean`) and writes its leaves as
  literal definitions (each distinct state `name.S0`, ..., each leaf `name.L0`, ...), then, for each
  walk and each of its leaves, the function from a table to that leaf (`Tbl.ent0`, ...) and to the
  walk's leaves (`Tbl.ent`). The tables' walks must have as many leaves; a table without the walk
  (`XOR`'s entry, `XOR`'s and `KECCAK`'s publication) maps to `noLeaf`. It is an oracle:
  `TasksWalks.lean` and `PubWalks.lean` check, by `sym_walk`, that each table's walks give these
  leaves, so a stale file fails the build.

  Run from lean_prover_asm after `lake build ProverX64V3Clmul.Trace.Append.PubTbl`:
  `lake env lean --run scripts/rowset-tbl-leaves.lean [--check]`; `--check` writes nothing and fails
  when the file differs.
-/
import ProverX64V3Clmul.Trace.Append.PubTbl

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Trace.Append ProverX64V3Clmul.Execute.RowSetAppend

def tables : List (Tbl × String) :=
  [(.xor, "xor"), (.mul, "mul"), (.set, "set"), (.deref, "deref"), (.jump, "jump"), (.kec, "kec")]

/-- The walks: a name, the walk of a table (`none` when the table has no such walk), and what it is. -/
def tasksWalks : List (String × (Tbl → Option (Option (List Leaf))) × String) := [
  ("ent", fun t ↦ if t = .xor then none else
    some (run t.tseg (jumpTable t.tseg) t.cutsT t.iEnt t.entS), "The entry."),
  ("out", fun t ↦ some (run t.tseg (jumpTable t.tseg) t.cutsT t.iOut t.outS), "A part's head."),
  ("head", fun t ↦ some (run t.tseg (jumpTable t.tseg) t.cutsT t.iHead headS), "A chunk's head."),
  ("post", fun t ↦ some (run t.tseg (jumpTable t.tseg) t.cutsT t.iPost headS), "After `grow_one`."),
  ("body", fun t ↦ some (run t.tseg (jumpTable t.tseg) t.cutsT t.iBody t.bodyS), "A chunk's body.")]

/-- The publication's walks. `XOR`'s job's head is other code (`__tls_get_addr`): two walks, to the
call (`xpre`) and from its return (`xpost`). -/
def pubWalks : List (String × (Tbl → Option (Option (List Leaf))) × String) :=
  let all (f : Tbl → Option (List Leaf)) (t : Tbl) : Option (Option (List Leaf)) := some (f t)
  [("pub", fun t ↦ if t = .xor then none else some (run t.pseg (jumpTable t.pseg) t.cutsP 0 (pubS t)),
      "The job's head."),
   ("xpre", fun t ↦ if t = .xor then some (run t.pseg (jumpTable t.pseg) t.cutsP 0 headS) else none,
      "`XOR`'s job's head, to `__tls_get_addr`."),
   ("xpost", fun t ↦ if t = .xor then some (run t.pseg (jumpTable t.pseg) t.cutsP Tbl.xTls (pubS t))
      else none, "`XOR`'s job's head, from `__tls_get_addr`."),
   ("lock", all fun t ↦ run t.pseg (jumpTable t.pseg) t.cutsP t.pPool lockS, "The dispatch lock and the job's words."),
   ("call", all fun t ↦ run t.pseg (jumpTable t.pseg) t.cutsP t.pCall headS, "`drain`'s call."),
   ("wset", all fun t ↦ run t.wseg (jumpTable t.wseg) cutsW 0 (wake0S t), "The wake loop's setup."),
   ("wake", all fun t ↦ run t.wseg (jumpTable t.wseg) cutsW 11 (wakeS t), "A worker's head."),
   ("park", all fun t ↦ run t.wseg (jumpTable t.wseg) cutsW 18 (parkS t), "A parked started worker."),
   ("woke", all fun t ↦ run t.wseg (jumpTable t.wseg) cutsW 30 (init []), "After the futex wake.")]

/-- A value as Lean source, its lines indented. -/
def src {α : Type} [Repr α] (a : α) : String :=
  ((repr a).pretty 100).replace "\n" "\n    "

/-- A walk's leaves as Lean source. -/
def leavesText (name : String) (lv : List Leaf) : String := Id.run do
  let mut states : Array SState := #[]
  for lf in lv do
    unless states.contains lf.S do states := states.push lf.S
  let mut out := ""
  for (S, j) in states.toList.zipIdx do
    out := out ++ s!"abbrev {name}.S{j} : SState :=\n  {src S}\n\n"
  for (lf, j) in lv.zipIdx do
    out := out ++ s!"abbrev {name}.L{j} : Leaf where\n  conds :=\n    {src lf.conds}\n  S := {name}.S{(states.idxOf? lf.S).getD 0}\n  stop := {src lf.stop}\n\n"
  return out

def cap (s : String) : String := s.capitalize

/-- A walk's leaves for each table, and the functions from a table to them. -/
def walkText (w : String) (f : Tbl → Option (Option (List Leaf))) (doc : String) : Except String String := do
  let mut out := ""
  let mut count : Option Nat := none
  for (t, tn) in tables do
    match f t with
    | none => pure ()
    | some none => throw s!"{tn} {w}: the walk fails"
    | some (some lv) =>
      if let some c := count then
        unless c = lv.length do throw s!"{tn} {w}: {lv.length} leaves, not {c}"
      count := some lv.length
      out := out ++ leavesText s!"{tn}{cap w}" lv
  let some c := count | throw s!"{w}: no table"
  for j in List.range c do
    out := out ++ s!"/-- {doc} Leaf {j}. -/\ndef Tbl.{w}{j} : Tbl → Leaf\n"
    for (t, tn) in tables do
      out := out ++ (match f t with
        | none => s!"  | .{tn} => noLeaf\n"
        | _ => s!"  | .{tn} => {tn}{cap w}.L{j}\n")
    out := out ++ "\n"
  let names := (List.range c).map fun j ↦ s!"t.{w}{j}"
  return out ++ s!"/-- {doc} -/\ndef Tbl.{w} (t : Tbl) : List Leaf := [{", ".intercalate names}]\n"

def moduleText (imp what checker : String) (noLeaf : Bool)
    (walks : List (String × (Tbl → Option (Option (List Leaf))) × String)) : Except String String := do
  let parts ← walks.mapM fun (w, f, d) ↦ walkText w f d
  let nl := if noLeaf then "/-- No leaf: a table's walk that the table has not. -/
abbrev noLeaf : Leaf := ⟨[], headS, .stuck 0⟩

" else ""
  return s!"module

public import {imp}

/-!
# The tables' walks' leaves of {what}, in `RowSet::append` (x86-64)

Generated by `scripts/rowset-tbl-leaves.lean`; do not edit. The leaves of each table's walks of
{what} from their start states, and for each walk the function from a table to its leaves.
`{checker}` checks, by `sym_walk`, that each table's walks give these leaves.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

" ++ nl ++ "\n".intercalate parts ++ "
end

end ProverX64V3Clmul.Trace.Append
"

def outputs : List (String × Except String String) := [
  ("ProverX64V3Clmul/Trace/Append/TasksLeaves.lean",
    moduleText "ProverX64V3Clmul.Trace.Append.Tbl" "the tasks' loop" "TasksWalks.lean" true tasksWalks),
  ("ProverX64V3Clmul/Trace/Append/PubLeaves.lean",
    moduleText "ProverX64V3Clmul.Trace.Append.PubTbl
public import ProverX64V3Clmul.Trace.Append.TasksLeaves" "the publication" "PubWalks.lean" false pubWalks)]

def main (args : List String) : IO UInt32 := do
  let mut code : UInt32 := 0
  for (path, r) in outputs do
    match r with
    | .error e => IO.eprintln e; code := 1
    | .ok text =>
      if args.contains "--check" then
        unless (← IO.FS.readFile path) == text do
          IO.eprintln s!"{path} is stale: run scripts/rowset-tbl-leaves.lean"
          code := 1
      else
        IO.FS.writeFile path text
  return code
