module

import Bridge.ProverAsm.StatementX64.BinaryX64
import Lean.Data.Json

/-!
# Linked-ELF check of the x86-64 prover pin (`check-linked-elf-prover-x64`)

Checks a linked x86-64 ELF holding the pinned prover (`run/link-prover.sh` links the pinned
assembly with a driver) against `proverX64ElfSpec` from its raw bytes, with the pure Lean ELF64
parser and x86-64 decoder: it finds every ingested function, its instruction sizes, the tables and
the GOT slots (`checkLinkedElfX64`, with the tables folded: `X64ElfLayout.rodataFold`, as the linker
merges equal constants), and accepts the layout only if `verifyX64Elf` does. Acceptance
places every ingested function, the hypothesis `AllPlaced` of the end statements
(`ProverAsm.Statement.X64.LinkedElfTheorems`).

For each table that no checked code and no checked table names (`x64UnreadTables`) it prints a line `placed by its
bytes`: acceptance says that the table's bytes are there, not that the linker meant that place for the label.

It also rejects a binary that holds a second copy of an entry point (`x64DuplicateCopies`) and,
unless `--no-require-caller`, one in which no call or jump outside the proved code reaches an entry
(`x64CallersOf`): an accident gate, not a proof.
-/

namespace CheckLinkedElfProverX64

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64

structure CliArgs where
  requireCaller : Bool := true
  layoutJson : Option System.FilePath := none
  files : List String := []

def parseAllArgs (args : List String) : Except String CliArgs := do
  let rec go : List String → CliArgs → Except String CliArgs
    | [], acc => pure acc
    | "--no-require-caller" :: rest, acc => go rest { acc with requireCaller := false }
    | "--layout-json" :: output :: rest, acc =>
      go rest { acc with layoutJson := some (System.FilePath.mk output) }
    | arg :: rest, acc =>
      if arg.startsWith "-" then throw s!"unknown option `{arg}`"
      else go rest { acc with files := acc.files ++ [arg] }
  let parsed ← go args {}
  if parsed.files.isEmpty then
    throw "usage: check-linked-elf-prover-x64 [--no-require-caller] [--layout-json PATH] ELF...\n\
      The caller check (on by default) requires a call or jump from outside the proved code to each\n\
      entry point; it is an accident gate, not a proof."
  if parsed.layoutJson.isSome && parsed.files.length != 1 then
    throw "--layout-json requires exactly one ELF"
  pure parsed

/-- The entry points: `leanvm_prover_prove` and `leanvm_prover_execute`. -/
def entryNames : List String := [proveLabel, executeLabel]

def checkBytes (elfBytes : ByteArray) (requireCaller : Bool) : Except String (String × X64ElfLayout) := do
  let spec := proverX64ElfSpec
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  for name in entryNames do
    unless spec.codeFns.any (·.1 == name) do
      throw s!"internal: entry `{name}` is not an ingested function"
  -- The linker folds equal mergeable constants: the prover's tables may share bytes.
  let lay ← checkLinkedElfX64 spec elfBytes [] (foldRodata := true)
  for (name, copies) in x64DuplicateCopies (spec.codeFns.filter (entryNames.contains ·.1)) elf do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (lay.instrSizes.map fun szs => szs.foldl (· + ·) 0)
  let mut callerLines : List String := []
  if requireCaller then
    for name in entryNames do
      let some (_, va) := (spec.codeFns.map (·.1)).zip lay.codeAddrs |>.find? (·.1 == name)
        | throw s!"internal: no address for `{name}`"
      match x64CallersOf elf va proved with
      | [] => throw s!"no call or jump outside the proved code reaches `{name}` at {hexNat va} (caller check; --no-require-caller turns it off)"
      | callers => callerLines := callerLines ++ [s!"  caller {name}: {callers.map hexNat}"]
  let totalInsns := (lay.instrSizes.map List.length).foldl (· + ·) 0
  let header := s!"OK x86_64 ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables, {spec.relroSecs.length} relocated tables, {spec.dataSecs.length} statics, {lay.gotAddrs.length} GOT slots, {proverExtern.length} external labels)"
  let unread := x64UnreadTables spec
  let byBytes := (spec.rodataSecs.zip lay.rodataAddrs).filterMap fun ((l, bs), va) =>
    if unread.contains l then some s!"  placed by its bytes: `{l}` at {hexNat va} ({bs.length} B)" else none
  pure (String.intercalate "\n" (header :: callerLines ++ byBytes), lay)

/-- The accepted layout in specification order. -/
def layoutJson (lay : X64ElfLayout) : Lean.Json :=
  Lean.Json.mkObj [
    ("codeAddrs", Lean.toJson lay.codeAddrs),
    ("instrSizes", Lean.toJson lay.instrSizes),
    ("rodataAddrs", Lean.toJson lay.rodataAddrs),
    ("gotAddrs", .arr (lay.gotAddrs.toArray.map fun (name, addr) =>
      .arr #[Lean.toJson name, Lean.toJson addr])),
    ("relroAddrs", Lean.toJson lay.relroAddrs),
    ("dataAddrs", Lean.toJson lay.dataAddrs),
    ("rodataFold", Lean.toJson lay.rodataFold)]

end CheckLinkedElfProverX64

public def main (args : List String) : IO UInt32 := do
  let cli ← match CheckLinkedElfProverX64.parseAllArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  let mut failed := false
  for path in cli.files do
    let bytes ← try
        IO.FS.readBinFile path
      catch e =>
        IO.eprintln s!"FAIL {path}: {e}"
        failed := true
        continue
    match CheckLinkedElfProverX64.checkBytes bytes cli.requireCaller with
    | .ok (summary, lay) =>
      if let some output := cli.layoutJson then
        try IO.FS.writeFile output (CheckLinkedElfProverX64.layoutJson lay).compress
        catch e =>
          IO.eprintln s!"FAIL {output}: {e}"
          return 1
      IO.println s!"{path}: {summary}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      failed := true
  return if failed then 1 else 0
