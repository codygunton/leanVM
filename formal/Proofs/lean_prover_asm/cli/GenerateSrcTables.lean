module

public meta import ProverAsm.Witness.X64.Lanes.WalksDefs
public meta import ProverAsm.Witness.X64.BlockLanes.LanesWalksDefs
public meta import ProverAsm.Witness.X64.Tramp.Slice.Walks
public meta import Elf.X64.Sym.Walk
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1

/-!
# `GenerateSrcTables`

`lake env lean --run cli/GenerateSrcTables.lean ROOT [--check]` (`scripts/src-tables.sh`) writes the
transpose's source tables, `Lanes/WalksTabs.lean`, `BlockLanes/LanesWalksTabs.lean` and
`Tramp/Slice/WalksTabs.lean` in `ProverAsm/Witness/X64` under `ROOT`, or with `--check` compares
them with the committed ones. It runs each transpose walk as its module's `sym_walk` does (the same
code, cuts, start and template), takes the leaf's state as `sym_walk` numbers them (`name.S0`,
`name.S1`, ...: the distinct states, in order), and writes `Transpose.tabOf` of the leaf's sources
as `Transpose.ofParts` of 256 parts of 192 bits.

The tables are data, trusted for nothing: each walks' module checks every table against its leaf
(`src_chunks`, by `decide +kernel`), so a table this program got wrong fails that module's build.
It imports no module that checks a table (the walks' definitions `Lanes.WalksDefs` and
`BlockLanes.LanesWalksDefs`, and `Tramp.Slice.Walks`, whose tables `Tramp.Slice.Transpose` checks),
so that it runs when the committed tables are stale.

Exit status 0 when written or up to date, 1 when `--check` finds a table stale, 2 when a walk fails.
-/

namespace GenerateSrcTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64

/-- The distinct states of a walk's leaves, in order: `sym_walk`'s `name.S0`, `name.S1`, ... -/
public meta def states (r : Option (List Leaf)) : Array SState :=
  (r.getD []).foldl (fun acc lf ↦ if acc.contains lf.S then acc else acc.push lf.S) #[]

/-- State `j` of the walk `name`. -/
public meta def stateOf (name : String) (r : Option (List Leaf)) (j : Nat) :
    Except String SState :=
  match (states r)[j]? with
  | some S => .ok S
  | none => .error s!"{name}: the walk fails or has no state {j}"

/-- `n` in `w` hexadecimal digits. -/
public meta def hex (w n : Nat) : String :=
  let s := String.join ((Nat.toDigits 16 n).map toString)
  "".pushn '0' (w - s.length) ++ s

/-- The definition `name := Transpose.ofParts [...]` of the table `tab`, two parts a line: a
`noncomputable def`, data that only the kernel reads (`formal/AGENTS.md`'s generated code). -/
public meta def tableDef (name src : String) (tab : Nat) : Except String String := do
  unless tab < 2 ^ 49152 do
    throw s!"{name}: a source outside the 64 words"
  let parts := (List.range 256).map fun i ↦ s!"0x{hex 48 ((tab >>> (192 * i)) % 2 ^ 192)}"
  let lines := (List.range 128).map fun l ↦ "  " ++ ", ".intercalate ((parts.drop (2 * l)).take 2)
  return s!"/-- `{src}`. -/\nnoncomputable def {name} : Transpose.SrcTab := Transpose.ofParts [\n" ++
    ",\n".intercalate lines ++ "]\n"

/-- The module of the tables `defs` of the walks' module `walks`, in the namespace `ns`. -/
public meta def moduleText (ns walks : String) (defs : List String) : String :=
  "module\n\npublic import ProverAsm.Witness.X64.Transpose.Stage\n\nset_option linter.all false\n\n/-!\n" ++
  s!"# The source tables of `{walks}` (generated)\n\n" ++
  "Written by `cli/GenerateSrcTables.lean` (`scripts/src-tables.sh`); do not edit. Each\n" ++
  "table is `Transpose.tabOf` of a leaf's sources, data trusted for nothing: the walks'\n" ++
  "module checks each against its leaf (`src_chunks`).\n-/\n\n" ++
  s!"namespace {ns}\n\n@[expose] public section\n\n" ++ "\n".intercalate defs ++
  s!"\nend\n\nend {ns}\n"

/-- `Lanes.Walks`'s tables: its walks `wG`, `w8`, `w4`, `w2`, `w1`, `wFix`. -/
public meta def lanesModule : Except String String := do
  let code := ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code
  let jt := jumpTable code
  let wG ← stateOf "wG" (run code jt [257] 54 Lanes.gS) 0
  let w8 ← stateOf "w8" (run code jt [286] 257 (Lanes.stageS 960)) 0
  let w4 ← stateOf "w4" (run code jt [328] 286 (Lanes.stageS 832)) 0
  let w2 ← stateOf "w2" (run code jt [359] 328 (Lanes.stageS 768)) 0
  let w1 ← stateOf "w1" (run code jt [368] 359 (Lanes.stageS 736)) 0
  let wFix ← stateOf "wFix" (run code jt [508] 368 (Lanes.stageS 1248 16)) 0
  let defs ← [
    tableDef "wGTab" "tabOf (gatherSrc wG.S0)" (Transpose.tabOf (Lanes.gatherSrc wG)),
    tableDef "w8Tab" "tabOf (srcW w8.S0 704)" (Transpose.tabOf (Lanes.srcW w8 704)),
    tableDef "w4Tab" "tabOf (srcW w4.S0 704)" (Transpose.tabOf (Lanes.srcW w4 704)),
    tableDef "w2Tab" "tabOf (srcW w2.S0 704)" (Transpose.tabOf (Lanes.srcW w2 704)),
    tableDef "w1Tab" "tabOf (srcW w1.S0 704)" (Transpose.tabOf (Lanes.srcW w1 704)),
    tableDef "wFixTab" "tabOf (srcW wFix.S0 96)" (Transpose.tabOf (Lanes.srcW wFix 96))].mapM id
  return moduleText "ProverAsm.Witness.X64.Lanes" "ProverAsm.Witness.X64.Lanes.Walks" defs

open BlockLanes in
/-- `BlockLanes.LanesWalks`'s tables: its walks `wG`, `w8`, `w4`, `w2`, `w1`, `wFix` (state `S2`,
after the failed checks' leaves). -/
public meta def blockLanesModule : Except String String := do
  let code := ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code
  let jt := jumpTable code
  let wG ← stateOf "wG" (run code jt [s8At] wordAt gS) 0
  let w8 ← stateOf "w8" (run code jt [s4At] s8At (sS 384 vregs8)) 0
  let w4 ← stateOf "w4" (run code jt [s2At] s4At (sS 256)) 0
  let w2 ← stateOf "w2" (run code jt [s1At] s2At (sS 192)) 0
  let w1 ← stateOf "w1" (run code jt [fixAt] s1At (sS 160)) 0
  let wFix ← stateOf "wFix" (run code jt [latchAt, fail1At, fail2At] fixAt fS) 2
  let defs ← [
    tableDef "wGTab" "tabOf (gatherSrc wG.S0)" (Transpose.tabOf (gatherSrc wG)),
    tableDef "w8Tab" "tabOf (srcW w8.S0)" (Transpose.tabOf (srcW w8)),
    tableDef "w4Tab" "tabOf (srcW w4.S0)" (Transpose.tabOf (srcW w4)),
    tableDef "w2Tab" "tabOf (srcW w2.S0)" (Transpose.tabOf (srcW w2)),
    tableDef "w1Tab" "tabOf (srcW w1.S0)" (Transpose.tabOf (srcW w1)),
    tableDef "wFixTab" "tabOf (dstSrcW wFix.S2)" (Transpose.tabOf (dstSrcW wFix))].mapM id
  return moduleText "ProverAsm.Witness.X64.BlockLanes" "ProverAsm.Witness.X64.BlockLanes.LanesWalks"
    defs

open Tramp.Slice in
/-- `Tramp.Slice.Transpose`'s tables: the walks `s0` to `s4` of `Tramp.Slice.Walks`. -/
public meta def sliceModule : Except String String := do
  let code := runT.code
  let jt := jumpTable code
  let start := Transpose.stageS runT
  let s0 ← stateOf "s0" (run code jt [257] 161 start) 0
  let s1 ← stateOf "s1" (run code jt [287] 257 start) 0
  let s2 ← stateOf "s2" (run code jt [318] 287 start) 0
  let s3 ← stateOf "s3" (run code jt [346] 318 start) 0
  let s4 ← stateOf "s4" (run code jt [484] 346 start) 0
  let defs ← [
    tableDef "s0Tab" "tabOf (srcW s0.S0 768 256)" (Transpose.tabOf (Transpose.srcW s0 768 256)),
    tableDef "s1Tab" "tabOf (srcW s1.S0 768 768)" (Transpose.tabOf (Transpose.srcW s1 768 768)),
    tableDef "s2Tab" "tabOf (srcW s2.S0 768 768)" (Transpose.tabOf (Transpose.srcW s2 768 768)),
    tableDef "s3Tab" "tabOf (srcW s3.S0 768 768)" (Transpose.tabOf (Transpose.srcW s3 768 768)),
    tableDef "s4Tab" "tabOf (srcW s4.S0 256 768)" (Transpose.tabOf (Transpose.srcW s4 256 768))].mapM id
  return moduleText "ProverAsm.Witness.X64.Tramp.Slice" "ProverAsm.Witness.X64.Tramp.Slice.Walks" defs

/-- The generated modules, by path under the package. -/
public meta def modules : List (String × Except String String) :=
  [("ProverAsm/Witness/X64/Lanes/WalksTabs.lean", lanesModule),
    ("ProverAsm/Witness/X64/BlockLanes/LanesWalksTabs.lean", blockLanesModule),
    ("ProverAsm/Witness/X64/Tramp/Slice/WalksTabs.lean", sliceModule)]

end GenerateSrcTables

open GenerateSrcTables in
public meta def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let root := (args.filter (· != "--check")).headD "."
  let mut status : UInt32 := 0
  for (path, txt) in modules do
    let file : System.FilePath := root ++ "/" ++ path
    match txt with
    | .error e =>
      IO.eprintln e
      return 2
    | .ok t =>
      if check then
        let r ← (IO.FS.readFile file).toBaseIO
        let same := match r with
          | .ok old => old == t
          | .error _ => false
        if !same then
          IO.eprintln s!"{file}: stale (scripts/src-tables.sh regenerates it)"
          status := 1
      else
        IO.FS.writeFile file t
        IO.println s!"wrote {file}"
  return status
