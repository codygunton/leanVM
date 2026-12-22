/-
  Writes the templates of `run_group`'s walks (`ProverX64V3Clmul/KeccakGkr/Skip/RunGroup/Gen/`) as
  literal definitions: `T91g<half>`, the template at the cofactor loop
  (`chainEndT (T90 half) b90Offset [.at]`), in `Gen/T91.lean`, and `TendG<half>`, the template at
  `b124` (`chainEndT (afterCof half T91) b92Offset plan`), in `Gen/Tend<half>.lean`. Each template's
  words are definitions of 256 words each, `<name>.w<j>`, and each long value a definition
  `<name>.s<k>`, shared by the equal values, so that no term is deep. A module's definitions go in
  parts of at most 900 kB (`Gen/<module>/P<i>.lean`, each importing the one before), so that each
  file stays under `size.yml`'s 1 MiB.

  The values come from compiled code, an untrusted oracle: `RunGroup/Walk91.lean` and
  `RunGroup/WalkEnd<half>.lean` prove, by `heavy_decide`, that the chains end at these literals, so
  a stale file fails the build. The files are committed, and the build does not run this script.

  Run from lean_prover_asm after `lake build ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec`:
  `lake env lean --run scripts/skip-cut-gen.lean [--check]`; `--check` writes nothing and fails
  when a file differs. About 9 minutes, nearly all of it the interpreted walks to `b124`.
-/
import Std.Data.HashMap
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec

open NativeRustcX64 ProverX64V3Clmul.KeccakGkr.Skip ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

def outDir : System.FilePath := "ProverX64V3Clmul/KeccakGkr/Skip/RunGroup/Gen"

/-- A value of an enumeration as dot notation (`.xor`), or its `repr` in parentheses if it has
arguments. -/
def ctor [Repr α] (a : α) : String :=
  let s := (repr a).pretty 1000000
  if s.any (· == ' ') then s!"({s})" else "." ++ ((s.splitOn ".").getLast?.getD s)

def int (i : Int) : String := if i < 0 then s!"({i})" else toString i

/-- The definitions written so far (`<pre>.s<k> : Sym`), each value's text and its name. -/
structure Shared where
  pre : String
  defs : Array String := #[]
  names : Std.HashMap String String := {}

/-- A value's text, or the name of a definition of it if it is long, so that no term is deep. -/
def share (t : String) : StateM Shared String := do
  if t.length ≤ 120 then return t
  let g ← get
  match g.names[t]? with
  | some n => return n
  | none =>
    let n := s!"{g.pre}.s{g.defs.size}"
    set { g with defs := g.defs.push s!"def {n} : Sym := {t}\n", names := g.names.insert t n }
    return n

mutual

partial def sym : Sym → StateM Shared String
  | .lit n => pure s!"(.lit {n})"
  | .reg r => pure s!"(.reg {ctor r})"
  | .var i => pure s!"(.var {i})"
  | .ptr r off => pure s!"(.ptr {r} {int off})"
  | .label l => pure s!"(.label {repr l})"
  | .load r off n => pure s!"(.load {r} {off} {n})"
  | .loadx r off idx n => do share s!"(.loadx {r} {off} {← sym idx} {n})"
  | .retAddr => pure ".retAddr"
  | .vreg r j => pure s!"(.vreg {ctor r} {j})"
  | .bin op w a b => do share s!"(.bin {ctor op} {ctor w} {← sym a} {← sym b})"
  | .un op w a => do share s!"(.un {ctor op} {ctor w} {← sym a})"
  | .tern op w a b c => do share s!"(.tern {ctor op} {ctor w} {← sym a} {← sym b} {← sym c})"
  | .ite c a b => do share s!"(.ite {← sbool c} {← sym a} {← sym b})"

partial def sbool : SBool → StateM Shared String
  | .lit b => pure s!"(.lit {b})"
  | .not b => return s!"(.not {← sbool b})"
  | .and b c => return s!"(.and {← sbool b} {← sbool c})"
  | .or b c => return s!"(.or {← sbool b} {← sbool c})"
  | .beq b c => return s!"(.beq {← sbool b} {← sbool c})"
  | .ite c a b => return s!"(.ite {← sbool c} {← sbool a} {← sbool b})"
  | .cmp op w a b => return s!"(.cmp {ctor op} {ctor w} {← sym a} {← sym b})"
  | .msb w a => return s!"(.msb {ctor w} {← sym a})"
  | .flagCF => pure ".flagCF"
  | .flagZF => pure ".flagZF"
  | .flagSF => pure ".flagSF"
  | .flagOF => pure ".flagOF"

end

def list (xs : List String) : String := "[" ++ ",\n  ".intercalate xs ++ "]"

/-- The definitions of the template `T` named `n`, in order: each reads only those before it. -/
def cutDefs (n : String) (T : CutT) : List String := Id.run do
  let chunks := (List.range ((T.words.length + 255) / 256)).map fun j ↦ (T.words.drop (256 * j)).take 256
  let go : StateM Shared (List String × List String × List String) := do
    let ws ← chunks.mapM fun c ↦ c.mapM fun w ↦ return s!"⟨{w.r}, {w.off}, {w.n}, {← sym w.v}⟩"
    let regs ← T.regs.mapM fun p ↦ return s!"({ctor p.1}, {← sym p.2})"
    let vregs ← T.vregs.mapM fun p ↦ return s!"({ctor p.1}, {list (← p.2.mapM sym)})"
    return (ws.map list, regs, vregs)
  let ((ws, regs, vregs), g) := go.run { pre := n }
  let words := if chunks.isEmpty then "[]"
    else " ++ ".intercalate ((List.range chunks.length).map (s!"{n}.w{·}"))
  return g.defs.toList ++ ws.zipIdx.map (fun (c, j) ↦ s!"\ndef {n}.w{j} : List Write :=\n  {c}\n") ++
    [s!"\ndef {n} : CutT where\n  regs := {list regs}\n  words := {words}\n  vregs := {list vregs}\n"]

/-- The most bytes of definitions in one file, so that each file stays under 1 MiB (`size.yml`). -/
def partBytes : Nat := 900000

/-- The definitions in parts of at most `partBytes` bytes, in order. -/
def parts (ds : List String) : List (List String) :=
  let (done, cur, _) := ds.foldl (fun (done, cur, n) d ↦
    if n + d.utf8ByteSize > partBytes && !cur.isEmpty then (done ++ [cur], [d], d.utf8ByteSize)
    else (done, cur ++ [d], n + d.utf8ByteSize)) (([] : List (List String)), ([] : List String), 0)
  done ++ [cur]

def modPre : String := "ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Gen."

def text (imp doc : String) (ds : List String) : String :=
  s!"module\n\npublic import {imp}\n\n/-!\n{doc}\n\nGenerated by `scripts/skip-cut-gen.lean`; do not edit.\n-/\n\n" ++
  "namespace ProverX64V3Clmul.KeccakGkr.Skip\n\nopen NativeRustcX64\n\n@[expose] public section\n\n" ++
  String.join ds ++ "\nend\n\nend ProverX64V3Clmul.KeccakGkr.Skip\n"

/-- The files of a module `name` of definitions `ds`: its parts `name/P<i>.lean`, each importing the
one before, and `name.lean`, the last part. -/
def files (name doc : String) (ds : List String) : List (System.FilePath × String) :=
  let ps := parts ds
  let n := ps.length
  ps.zipIdx.map fun (p, i) ↦
    let path : System.FilePath := if i + 1 = n then outDir / s!"{name}.lean" else outDir / name / s!"P{i}.lean"
    let imp := if i = 0 then "ProverX64V3Clmul.KeccakGkr.Skip.Cut" else s!"{modPre}{name}.P{i - 1}"
    (path, text imp (if i + 1 = n then doc else s!"{doc} Part {i}.") p)

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let t0 ← IO.monoMsNow
  let t91 := (List.range 2).map fun h ↦ chainEndT (T90 h) b90Offset [.at]
  for (T, h) in t91.zipIdx do
    IO.eprintln s!"T91g{h}: {T.regs.length} registers, {T.words.length} words, {T.vregs.length} vector registers"
  let t1 ← IO.monoMsNow
  let tend := (List.range 2).map fun h ↦ chainEndT (afterCof h (t91.getD h ⟨[], [], []⟩)) b92Offset plan
  for (T, h) in tend.zipIdx do
    IO.eprintln s!"TendG{h}: {T.regs.length} registers, {T.words.length} words, {T.vregs.length} vector registers"
  let t2 ← IO.monoMsNow
  let fs := files "T91" "The templates at `run_group`'s cofactor loop (`b91`), per group."
      (t91.zipIdx.flatMap fun (T, h) ↦ cutDefs s!"T91g{h}" T) ++
    tend.zipIdx.flatMap fun (T, h) ↦
      files s!"Tend{h}" s!"The template at `run_group`'s end (`b124`), group {h}." (cutDefs s!"TendG{h}" T)
  let mut bad := false
  for (path, t) in fs do
    if check then
      if (← IO.FS.readFile path) != t then
        IO.eprintln s!"skip-cut-gen: {path} is stale; run scripts/skip-cut-gen.lean"
        bad := true
    else
      if let some d := path.parent then IO.FS.createDirAll d
      IO.FS.writeFile path t
      IO.println s!"wrote {path} ({t.utf8ByteSize} bytes)"
  let t3 ← IO.monoMsNow
  IO.eprintln s!"walks to b91 {t1 - t0} ms, walks to b124 {t2 - t1} ms, printing {t3 - t2} ms"
  return if bad then 1 else 0
