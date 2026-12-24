module

import Bridge.ProverAsm.StatementX64.Functions
import Bridge.Elf.Binary.DecodeX64
import Std.Data.HashMap

/-!
# Decoder census of the x86-64 prover pin (`decode-x64-prover-census`)

A test harness for `decodeX64Instr`, not a check of the statement. For each ingested function of
`proverFunctions` (Kraken's parse of the pinned assembly, as `check-linked-elf-prover-x64` compares
it), it decodes the function's slice of a linked ELF (its symbol's address and size) and walks the
program and the bytes together, as `matchX64Program` does, but does not stop at a failure. Each
instruction is `OK`, `REJECT` (the decoder rejects its bytes), `MISMATCH` (`x64InstrMatches` rejects
the decoded instruction) or `LENGTH` (the decoded length differs from the reference length). After a
`REJECT`, the walk continues at the reference length; without one, the rest of the function is
`SKIP`.

Label operands resolve to the function's own labels and to the ELF's symbols; a label neither
resolves is accepted as any value (`allowExt` true): this harness checks the decoder, the gate
checks the labels.

Usage: `decode-x64-prover-census ELF [LENGTHS]`. `LENGTHS` has one line `ADDR LEN` (hexadecimal
address, decimal length) per instruction, from `objdump -d -w` (`run/decode20-census.py` writes it).
It prints a line per instruction that is not `OK` (status, address, function, length, Kraken's
instruction, the decoded instruction or the decoder's error, tab-separated) and the totals.
-/

namespace DecodeX64Census

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64

def oneLine {α} [Repr α] (a : α) : String :=
  ((repr a).pretty 1000000).replace "\n" " "

/-- The reference lengths: `ADDR LEN` per line. -/
def parseLengths (text : String) : Std.HashMap Nat Nat := Id.run do
  let mut m := {}
  for line in text.splitOn "\n" do
    match line.trimAscii.toString.splitOn " " with
    | [a, l] =>
      let a := (a.drop 2).toString
      let addr := a.foldl (fun acc c =>
        acc * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)) 0
      if let some n := l.toNat? then m := m.insert addr n
    | _ => pure ()
  return m

structure Totals where
  ok : Nat := 0
  reject : Nat := 0
  mismatch : Nat := 0
  length : Nat := 0
  skip : Nat := 0
  missing : Nat := 0

/-- The length of the instruction at `off`: the decoder's, else the reference's. -/
def stepLen (slice : ByteArray) (off va : Nat) (lens : Std.HashMap Nat Nat) : Option Nat :=
  match decodeX64Instr slice off va with
  | .ok (_, n) => some n
  | .error _ => lens[va]?

/-- The linker's local-dynamic to local-exec rewrite at `off`, `mov %fs:0, %rax` with three `0x66`:
one 12-byte load for the two directives `leaq S@TLSLD(%rip), %rdi` and `callq __tls_get_addr@PLT`. -/
def tlsRewriteAt (slice : ByteArray) (off : Nat) : Bool :=
  (slice.extract off (off + 12)).data.toList ==
    [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]

/-- The function's labels, at the addresses the lengths give, up to the first unknown length. -/
def localLabels (slice : ByteArray) (va : Nat) (lens : Std.HashMap Nat Nat) (prog : Program) :
    Std.HashMap Label Nat := Id.run do
  let mut off := 0
  let mut m := {}
  let mut tlsCall := false
  for d in prog do
    match d with
    | .label l => m := m.insert l (va + off)
    | .align a _ => off := off + (a - (va + off) % a) % a
    | .instr _ =>
      if tlsCall then
        tlsCall := false
      else if tlsRewriteAt slice off then
        off := off + 12
        tlsCall := true
      else
        match stepLen slice off (va + off) lens with
        | some n => off := off + n
        | none => return m
    | _ => return m
  return m

end DecodeX64Census

open DecodeX64Census NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 in
public def main (args : List String) : IO UInt32 := do
  let (elfPath, lens) ← match args with
    | [e] => pure (e, ({} : Std.HashMap Nat Nat))
    | [e, l] => pure (e, parseLengths (← IO.FS.readFile l))
    | _ =>
      IO.eprintln "usage: decode-x64-prover-census ELF [LENGTHS]"
      return 2
  let elf ← match NativeRustc.Binary.Elf64.parse (← IO.FS.readBinFile elfPath) with
    | .ok f => pure f
    | .error e => IO.eprintln s!"FAIL {elfPath}: {e}"; return 1
  let syms : Std.HashMap String Nat := elf.symtab.foldl (fun m s => m.insert s.name s.value) {}
  let symSize : Std.HashMap String Nat := elf.symtab.foldl (fun m s => m.insert s.name s.size) {}
  let mut t : Totals := {}
  let fns := ProverAsm.Statement.X64.proverFunctions
  for (name, prog) in fns do
    let some va := syms[name]? | IO.println s!"MISSING\t-\t{name}"; t := { t with missing := t.missing + 1 }; continue
    let size := symSize[name]?.getD 0
    let some slice := elf.vaddrToSlice va size | IO.println s!"MISSING\t{hexNat va}\t{name}\tno slice"; t := { t with missing := t.missing + 1 }; continue
    let locals := localLabels slice va lens prog
    let lookup (l : Label) : Option Nat := locals[l]? <|> syms[l]?
    let mut off := 0
    let mut idx := 0
    let mut stopped := false
    let mut tlsCall := false
    for d in prog do
      if stopped then
        if let .instr _ := d then t := { t with skip := t.skip + 1 }
        continue
      if tlsCall then
        if let .instr expected := d then
          IO.println s!"REJECT\t{hexNat (va + off)}\t{name}\t0\t{oneLine expected}\tthe call of the linker's TLS rewrite"
          t := { t with reject := t.reject + 1 }
          tlsCall := false
          continue
      match d with
      | .label _ => pure ()
      | .align a _ =>
        let pad := (a - (va + off) % a) % a
        if pad != 0 && !checkNopPadding slice off pad then
          IO.println s!"PAD\t{hexNat (va + off)}\t{name}\t{pad}"
        off := off + pad
      | .instr expected =>
        let pc := va + off
        match decodeX64Instr slice off pc with
        | .error e =>
          IO.println s!"REJECT\t{hexNat pc}\t{name}\t{(lens[pc]?).getD 0}\t{oneLine expected}\t{e}"
          t := { t with reject := t.reject + 1 }
          match lens[pc]? with
          | some n =>
            off := off + n
            if tlsRewriteAt slice (off - n) then tlsCall := true
          | none => stopped := true
        | .ok (decoded, n) =>
          if !x64InstrMatches expected decoded pc (pc + n) lookup (fun _ => true) then
            IO.println s!"MISMATCH\t{hexNat pc}\t{name}\t{n}\t{oneLine expected}\t{oneLine decoded}"
            t := { t with mismatch := t.mismatch + 1 }
          else if lens[pc]?.any (· != n) then
            IO.println s!"LENGTH\t{hexNat pc}\t{name}\t{n}\t{oneLine expected}\t{oneLine decoded}"
            t := { t with length := t.length + 1 }
          else
            t := { t with ok := t.ok + 1 }
          off := off + n
      | _ =>
        IO.println s!"DATA\t{hexNat (va + off)}\t{name}\tdirective #{idx}"
        stopped := true
      idx := idx + 1
    if !stopped && off != size then
      IO.println s!"SIZE\t{hexNat va}\t{name}\twalked {off} of {size} bytes"
  IO.println s!"TOTAL functions={fns.length} ok={t.ok} reject={t.reject} mismatch={t.mismatch} length={t.length} skip={t.skip} missing={t.missing}"
  return if t.reject + t.mismatch + t.length + t.skip + t.missing == 0 then 0 else 1
