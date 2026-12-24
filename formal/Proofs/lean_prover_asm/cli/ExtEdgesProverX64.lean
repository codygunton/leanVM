module

import Bridge.ProverAsm.StatementX64.Functions
import Bridge.ProverAsm.StatementX64.BinaryX64
import Bridge.ProverAsm.Statement.Runtime.Basic
import Bridge.Elf.X64.BinaryBridge
import Kraken.X64.LabelSet
import Std.Data.HashMap

/-!
# External edges of the x86-64 prover pin (`ext-edges-prover-x64`)

A test harness for `x64InstrExtEdgeCheck` (`Bridge/Elf/X64/BinaryBridge.lean`), not a check of the
statement. For each ingested function of `proverFunctions` it walks the function's slice of a linked
ELF (its symbol's address and size) with the decoder's lengths, as `decode-x64-prover-census` does,
and runs `x64InstrExtEdgeCheck` on every instruction, with the labels of the ingested functions as
the layout's labels, `proverExtern` as `allowExt` and `File.definedSymAddr?` as the external
targets: the check that `verifyX64ElfBytes` runs on every function when `checkExtTargets` is set.
The walk takes the linker's local-dynamic to local-exec rewrite (`mov %fs:0, %rax`, 12 bytes) for
the two directives `leaq S@TLSLD(%rip), %rdi` and `callq __tls_get_addr@PLT` and checks neither
(the relaxed TLS sites, DecoderExt piece 5).

It counts each call, jump and conditional jump by class: `internal` (the layout's labels resolve
it), `direct` (a label of `proverExtern` that `.symtab` defines at one address that no other
defined name has), `alias` (the same, at an address with several defined names), `plt` (a
`sym@PLT` label of `pltSyms`, checked by `x64InstrMatches` against the stub `x64PltTable` finds;
another `@PLT` label counts as `unlisted`), `ext-missing` (a label of `proverExtern` that `.symtab` does not define at one
address), `unlisted` (a label outside both), `got` (through a `@GOTPCREL` slot), `indirect` (through
a register or another memory operand). It also counts the other instructions that name a label of
`proverExtern` (`operand`), and how many of those labels `.symtab` defines (`operand-defined`),
by kind (`OPERAND` lines: the instruction's form, the sublists of `proverExtern`, `.L` local or
named, and whether `.symtab` defines the labels).

Usage: `ext-edges-prover-x64 ELF`. It prints a line per edge of an external class (`EDGE`), per
failure of the check (`FAIL`), the stop entries the code reaches by an edge, and the totals. Exit 0
iff the check passes on every walked instruction and every function is walked to its end.
-/

namespace ExtEdgesProverX64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64.BinaryBridge

/-- The linker's local-dynamic to local-exec rewrite at `off`, as `decode-x64-prover-census` finds it. -/
def tlsRewriteAt (slice : ByteArray) (off : Nat) : Bool :=
  (slice.extract off (off + 12)).data.toList ==
    [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]

/-- One directive of a walk: its offset and its size, `none` for the call of a TLS rewrite. -/
structure Step where
  off : Nat
  size : Option Nat

/-- The function's walk: each directive's offset and size, the decoder's length for an instruction,
the padding for an alignment. `none` when the decoder rejects an instruction outside a TLS rewrite. -/
def walk (slice : ByteArray) (va : Nat) (prog : Program) : Except String (List Step × Nat) := do
  let mut off := 0
  let mut out : Array Step := #[]
  let mut tlsCall := false
  for d in prog do
    match d with
    | .label _ => out := out.push ⟨off, some 0⟩
    | .align a _ =>
      let pad := if a == 0 then 0 else (a - (va + off) % a) % a
      out := out.push ⟨off, some pad⟩
      off := off + pad
    | .instr _ =>
      if tlsCall then
        out := out.push ⟨off, none⟩
        tlsCall := false
      else if tlsRewriteAt slice off then
        out := out.push ⟨off, none⟩
        off := off + 12
        tlsCall := true
      else
        match decodeX64Instr slice off (va + off) with
        | .ok (_, n) => out := out.push ⟨off, some n⟩; off := off + n
        | .error e => throw s!"{hexNat (va + off)}: {e}"
    | _ => throw s!"{hexNat (va + off)}: data directive"
  return (out.toList, off)

structure Totals where
  internal : Nat := 0
  direct : Nat := 0
  alias : Nat := 0
  plt : Nat := 0
  extMissing : Nat := 0
  unlisted : Nat := 0
  got : Nat := 0
  indirect : Nat := 0
  operand : Nat := 0
  operandDefined : Nat := 0
  tls : Nat := 0
  fail : Nat := 0
  unwalked : Nat := 0

/-- The label of a direct call, jump or conditional jump, and whether it is one. -/
def edgeLabels : Instr → Option (List Label)
  | .regular _ _ (.call (.rel t)) | .regular _ _ (.jmp (.rel t)) => some (x64RelInner t).usedLabels
  | .regular _ _ (.jcc _ l) => some [l]
  | _ => none

/-- Whether the instruction is a call or jump through a register or memory, and its GOT symbol. -/
def indirectOf : Instr → Option (Option Label)
  | .regular _ _ (.call (.mem a)) | .regular _ _ (.jmp (.mem a)) =>
    some (a.disp.usedLabels.findSome? gotSymOf?)
  | .regular _ _ (.call (.reg _)) | .regular _ _ (.jmp (.reg _)) => some none
  | _ => none

end ExtEdgesProverX64

open ExtEdgesProverX64 NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64.BinaryBridge in
public def main (args : List String) : IO UInt32 := do
  let [elfPath] := args | IO.eprintln "usage: ext-edges-prover-x64 ELF"; return 2
  let elf ← match NativeRustc.Binary.Elf64.parse (← IO.FS.readBinFile elfPath) with
    | .ok f => pure f
    | .error e => IO.eprintln s!"FAIL {elfPath}: {e}"; return 1
  let spec := ProverAsm.Statement.X64.proverX64ElfSpec
  let fns := spec.codeFns
  let allowExt := spec.allowExt
  let mut t : Totals := {}
  -- The checked PLT stubs (`x64PltTable`) and, apart, the loader-filled slots their symbols bind.
  let pltTab ← match x64PltTable spec elf with
    | .ok tab => pure tab
    | .error e => IO.println s!"PLTSTUB FAIL {e}"; t := { t with fail := t.fail + 1 }; pure []
  for (l, stub) in pltTab do
    IO.println s!"PLTSTUB {l} {hexNat stub} slot {(elf.loaderSlotCheck (l.dropEnd 4).toString).toOption.map hexNat}"
  -- The sublist of `proverExtern` that names each label, for the operand classes.
  let sub : Std.HashMap Label String := Id.run do
    let mut m := {}
    for (n, ls) in [("callee", ProverAsm.Statement.X64.externCallee),
        ("function", ProverAsm.Statement.X64.externFunction),
        ("unstated", ProverAsm.Statement.X64.externUnstated),
        ("panic", ProverAsm.Statement.X64.externPanic),
        ("relro", ProverAsm.Statement.X64.externRelro),
        ("unlisted", ProverAsm.Statement.X64.externUnlisted)] do
      for l in ls do
        if !m.contains l then m := m.insert l n
    return m
  let mut opClasses : Std.HashMap String Nat := {}
  -- The defined names at each address, for the alias class.
  let namesAt : Std.HashMap Nat (List String) := elf.symtab.foldl (fun m s =>
    if s.shndx != SHN_UNDEF && s.shndx < SHN_LORESERVE && s.name != "" then
      let ns := m.getD s.value []
      if ns.contains s.name then m else m.insert s.value (s.name :: ns)
    else m) {}
  -- Pass 1: every function's walk and the labels of all ingested functions (the layout's labels).
  let mut walks : Array (String × Program × Nat × ByteArray × List Step) := #[]
  let mut labels : Std.HashMap Label Nat := {}
  for (name, prog) in fns do
    let some sym := elf.findSym name
      | IO.println s!"UNWALKED\t{name}\tno symbol"; t := { t with unwalked := t.unwalked + 1 }; continue
    let some slice := elf.vaddrToSlice sym.value sym.size
      | IO.println s!"UNWALKED\t{name}\tno slice"; t := { t with unwalked := t.unwalked + 1 }; continue
    match walk slice sym.value prog with
    | .error e => IO.println s!"UNWALKED\t{name}\t{e}"; t := { t with unwalked := t.unwalked + 1 }
    | .ok (steps, len) =>
      if len != sym.size then
        IO.println s!"UNWALKED\t{name}\twalked {len} of {sym.size} bytes"
        t := { t with unwalked := t.unwalked + 1 }
      else
        for (d, s) in prog.zip steps do
          if let .label l := d then labels := labels.insert l (sym.value + s.off)
        walks := walks.push (name, prog, sym.value, slice, steps)
  let lookupLabel (l : Label) : Option Nat :=
    labels[l]? <|> (pltTab.find? (·.1 == l)).map (·.2)
  -- Pass 2: the check and the classes.
  let mut stops : Std.HashMap Label Nat := {}
  for (name, prog, va, slice, steps) in walks do
    for (d, s) in prog.zip steps do
      let .instr e := d | continue
      let some n := s.size | t := { t with tls := t.tls + 1 }; continue
      let pc := va + s.off
      match edgeLabels e with
      | some ls =>
        if ls.any (fun l => pltTab.any (·.1 == l)) then
          t := { t with plt := t.plt + 1 }
          let ok := match decodeX64Instr slice s.off pc with
            | .ok (dec, _) => x64InstrMatches e dec pc (pc + n) lookupLabel allowExt
            | .error _ => false
          IO.println s!"EDGE\tplt\t{hexNat pc}\t{name}\t{ls}\t{ok}"
          if !ok then
            IO.println s!"FAIL\t{hexNat pc}\t{name}\tthe call or jump to {ls} does not reach its checked PLT stub"
            t := { t with fail := t.fail + 1 }
        else if ls.all (lookupLabel · |>.isSome) then
          t := { t with internal := t.internal + 1 }
        else
          let ext' := ls.filter (lookupLabel · |>.isNone)
          let cls :=
            if ext'.any (·.endsWith "@PLT") then "plt-unbound"
            else if !ext'.all allowExt then "unlisted"
            else match ext'.mapM elf.definedSymAddr? with
              | none => "ext-missing"
              | some as => if as.any (fun a => (namesAt.getD a []).length > 1) then "alias" else "direct"
          t := match cls with
            | "plt-unbound" => { t with unlisted := t.unlisted + 1 }
            | "unlisted" => { t with unlisted := t.unlisted + 1 }
            | "ext-missing" => { t with extMissing := t.extMissing + 1 }
            | "alias" => { t with alias := t.alias + 1 }
            | _ => { t with direct := t.direct + 1 }
          for l in ext' do
            if ProverAsm.Runtime.stopEntries.contains l then stops := stops.insert l (stops.getD l 0 + 1)
          IO.println s!"EDGE\t{cls}\t{hexNat pc}\t{name}\t{ext'}\t{ext'.map (elf.definedSymAddr? · |>.map hexNat)}"
      | none =>
        match indirectOf e with
        | some (some _) => t := { t with got := t.got + 1 }
        | some none => t := { t with indirect := t.indirect + 1 }
        | none =>
          let ls := e.usedLabels.filter fun l => (lookupLabel l).isNone && allowExt l
          if !ls.isEmpty then
            t := { t with operand := t.operand + 1 }
            let defined := ls.all (elf.definedSymAddr? · |>.isSome)
            if defined then
              t := { t with operandDefined := t.operandDefined + 1 }
            let kind := match e with
              | .regular _ _ (.lea _ _) => "address(lea)"
              | .regular _ _ (.mov (.mem _) _) => "store"
              | .regular _ _ (.mov _ (.regOrMem (.mem _))) => "load(mov)"
              | .regular _ _ (.mov _ (.imm _)) => "address(imm)"
              | .regular _ _ _ => "alu-operand"
              | _ => "avx-operand"
            let loc := if ls.all (·.startsWith ".L") then ".L-local" else "named"
            let key := s!"{kind}\t{(ls.map (sub.getD · "?")).eraseDups}\t{loc}\t{if defined then "symtab" else "no-symtab"}"
            opClasses := opClasses.insert key (opClasses.getD key 0 + 1)
      match x64InstrExtEdgeCheck slice s.off pc (pc + n) lookupLabel elf.definedSymAddr? allowExt e with
      | .ok () => pure ()
      | .error err => IO.println s!"FAIL\t{hexNat pc}\t{name}\t{err}"; t := { t with fail := t.fail + 1 }
  for (k, c) in opClasses.toList do
    IO.println s!"OPERAND\t{c}\t{k}"
  for (l, k) in stops.toList do
    IO.println s!"STOP\t{l}\t{k} edges\t{(elf.definedSymAddr? l).map hexNat}"
  IO.println s!"TOTAL functions={fns.length} walked={walks.size} unwalked={t.unwalked} internal={t.internal} direct={t.direct} alias={t.alias} plt={t.plt} ext-missing={t.extMissing} unlisted={t.unlisted} got={t.got} indirect={t.indirect} operand={t.operand} operand-defined={t.operandDefined} tls-skipped={t.tls} fail={t.fail}"
  return if t.fail + t.unwalked == 0 then 0 else 1
