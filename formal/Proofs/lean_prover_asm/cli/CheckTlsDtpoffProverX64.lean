module

import Bridge.ProverAsm.StatementX64.BinaryX64
import Bridge.ProverAsm.StatementX64.Image

/-!
# The thread-local accesses of the linked x86-64 prover (`check-tls-dtpoff-prover-x64`)

Runs `checkLinkedElfX64` on a linked ELF against `proverX64ElfSpec` with its thread-locals
(`tlsSyms`: the symbols of `tlsIndexSyms`). Acceptance (`verifyX64Elf`) means:

- the ELF has one supported TLS segment (`x64TlsSupported`: an executable, `p_align` 0, 1 or a power
  of two, residue `p_vaddr % p_align` 0, block below `2 ^ 31`), and the layout's `@DTPOFF` windows are each
  thread-local's thread-pointer offset `x64TlsTpoff` modulo `2 ^ 64` (`x64TlsLayoutCheck`, theorem
  `verifyX64Elf_tls`);
- `structuralOk` holds with the windows (near `2 ^ 64`) beside the code, tables, GOT slots and statics;
- each relaxed pair of the ingested code is the 12 bytes `x64RelaxedTlsBytes`, and each `S@DTPOFF+a`
  operand of the ingested code has the displacement window plus `a` (`matchX64Program`).

It then prints, in `Int`, every `@DTPOFF` use of the ingested code (`USE`: address, symbol, addend, the
decoded sign-extended displacement, `x64TlsTpoff v memsz al + addend`), every relaxed site (`SITE`), and
accounts for each occurrence of the 12 bytes in `.text`: a site of the ingested code, or one of the sites
in the 9 standard-library functions outside it (`externalSites`), whose first `%rax`-based displacement is
checked against the expected thread-local and addend (taken from the pinned assembly). The run fails on
any mismatch. It checks bytes and displacements only, not the effects of the relaxed instruction.
-/

namespace CheckTlsDtpoffProverX64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64

/-- `proverX64ElfSpec` with the thread-locals of `tlsIndexSyms`. -/
def tlsSpec : X64ElfSpec := { proverX64ElfSpec with tlsSyms := tlsIndexSyms.map tlsSymOf }

/-- The relaxed sites in standard-library functions outside the ingested code, from the pinned
assembly (`prover-x86v3clmul.s`, sha256 643eaaae…): the function, the thread-local (index into
`tlsIndexSyms`) and the addend of the first `@DTPOFF` use after the pair. -/
def externalSites : List (String × Nat × Int) := [
  ("_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17is_zero_slow_path", 5, 0),
  ("_RNvNvNtCs8ZKwes1zzDd_3std9panicking12catch_unwind7cleanup", 5, 0),
  ("_RNvNtCs8ZKwes1zzDd_3std9panicking15panic_with_hook", 5, 8),
  ("_RNvNtCs8ZKwes1zzDd_3std9panicking13resume_unwind", 5, 8),
  ("_RNvNtNtCs8ZKwes1zzDd_3std6thread7current12init_current", 6, 0),
  ("_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start", 6, 0),
  ("_RNvNtNtCs8ZKwes1zzDd_3std2io5stdio7__eprint", 7, 0),
  ("_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register", 8, 0),
  ("_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable3run", 8, 0)]

def rmAddr {w} : RegOrMem w → Option AddrExpr
  | .mem a => some a
  | .reg _ => none

def opAddr {w} : Operand w → Option AddrExpr
  | .regOrMem x => rmAddr x
  | .imm _ => none

/-- The memory operand of a scalar instruction of the forms that carry `@DTPOFF` operands. -/
def memAddr? : Instr → Option AddrExpr
  | .regular _ _ op =>
    match op with
    | .mov d s | .add d s | .sub d s | .cmp d s | .test d s | .and d s | .or d s | .xor d s =>
      (rmAddr d).orElse fun _ => opAddr s
    | .movzx _ s | .movsx _ s => rmAddr s
    | .lea _ a => some a
    | .inc d | .dec d | .not d | .neg d | .setcc _ d => rmAddr d
    | .cmovcc _ _ s => rmAddr s
    | _ => none
  | .avx .. => none

/-- `(S, addend)` of a displacement `S@DTPOFF` or `S@DTPOFF + a`. -/
def dtpoffOf? : ConstExpr → Option (String × Int)
  | .label l => if l.endsWith "@DTPOFF" then some (String.ofList (l.toList.take (l.length - 7)), 0) else none
  | .add (.label l) (.int64 a) => if l.endsWith "@DTPOFF" then some (String.ofList (l.toList.take (l.length - 7)), a.toInt) else none
  | _ => none

def hexInt (i : Int) : String := if i < 0 then "-" ++ hexNat i.natAbs else hexNat i.toNat

structure Seg where
  memsz : Nat
  al : Nat

/-- The expected displacement of `S@DTPOFF + a`, in `Int`. -/
def expected (bytes : ByteArray) (seg : Seg) (s : String) (a : Int) : Except String Int := do
  let some v := x64TlsSymValue bytes s | throw s!"no unique STT_TLS symbol `{s}`"
  pure (x64TlsTpoff v seg.memsz seg.al + a)

/-- The decoded instruction at `pc`. -/
def decodeAt (elf : File) (pc : Nat) : Except String (Instr × Nat) := do
  let some slice := elf.vaddrToSlice pc 16 | throw s!"no bytes at {hexNat pc}"
  decodeX64Instr slice 0 pc

/-- Walk the ingested functions: every relaxed site `(pc, fn, S@TLSLD)` and every `@DTPOFF` use
`(pc, S, addend, disp)`. -/
def walk (elf : File) (lay : X64ElfLayout) :
    Except String (List (Nat × String × String) × List (Nat × String × Int × Int)) := do
  let mut sites := []
  let mut uses := []
  for (((name, prog), va), szs) in (tlsSpec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let mut pc := va
    let mut rest := szs
    let mut ds := prog
    while true do
      match ds with
      | [] => break
      | d :: ds' =>
        ds := ds'
        match d with
        | .label _ => pure ()
        | .align .. =>
          let s :: r := rest | throw s!"`{name}`: sizes end early"
          pc := pc + s; rest := r
        | .instr e =>
          let s :: r := rest | throw s!"`{name}`: sizes end early"
          if x64TlsLeaPair e ds' then
            if let .regular _ _ (.lea _ a) := e then
              sites := sites ++ [(pc, name, (x64TlsLdOperand? a.disp).getD "?")]
          else if (toString (repr e)).contains "@DTPOFF" then
            let some ea := memAddr? e | throw s!"{hexNat pc}: @DTPOFF in an unsupported form"
            let some (sym, addend) := dtpoffOf? ea.disp | throw s!"{hexNat pc}: @DTPOFF in an unsupported operand"
            let (dec, _) ← decodeAt elf pc
            let some da := memAddr? dec | throw s!"{hexNat pc}: decoded instruction has no memory operand"
            let .int64 d := da.disp | throw s!"{hexNat pc}: decoded displacement is not a constant"
            uses := uses ++ [(pc, sym, addend, d.toInt)]
          pc := pc + s; rest := r
        | _ => throw s!"`{name}`: unexpected directive"
  pure (sites, uses)

/-- The offsets of the 12 relaxed bytes in `.text`, as addresses. -/
def relaxedInText (elf : File) : Except String (List Nat) := do
  let some text := elf.shdrs.find? (·.shName == ".text") | throw "no .text"
  let mut out := []
  for i in List.range (text.shSize - 11) do
    if x64RelaxedTlsAt elf.bytes (text.shOffset + i) then out := out ++ [text.shAddr + i]
  pure out

/-- The `.symtab` function containing `pc`. -/
def funcAt (elf : File) (pc : Nat) : Option String :=
  (elf.symtab.find? fun s => (s.info &&& 0xF) == 2 && s.value ≤ pc && pc < s.value + s.size).map (·.name)

/-- The first `%rax`-based displacement in the 6 instructions after the 12 bytes at `pc`. -/
def firstRaxDisp (elf : File) (pc : Nat) : Except String Int := do
  let mut p := pc + 12
  for _ in List.range 6 do
    let (dec, len) ← decodeAt elf p
    if let some a := memAddr? dec then
      if a.base == some (.reg .rax) then
        if let .int64 d := a.disp then return d.toInt
    p := p + len
  throw s!"no %rax displacement after the site at {hexNat pc}"

def run (bytes : ByteArray) : Except String (List String) := do
  -- The linker folds equal mergeable constants: the prover's tables may share bytes, as in
  -- `check-linked-elf-prover-x64`.
  let lay ← checkLinkedElfX64 tlsSpec bytes [] (foldRodata := true)
  let elf ← parse bytes
  let some (va, memsz, al) := x64TlsSegment bytes | throw "no single PT_TLS"
  let seg : Seg := { memsz, al }
  let mut out := [s!"OK verifyX64Elf: PT_TLS p_vaddr {hexNat va} p_memsz {hexNat memsz} p_align {al}, " ++
    s!"block {hexNat (x64TlsAlignUp memsz al)}, structuralOk with {lay.dtpoffAddrs.length} @DTPOFF windows"]
  for (l, a) in lay.dtpoffAddrs do
    out := out ++ [s!"WINDOW {hexNat a} {l}"]
  let (sites, uses) ← walk elf lay
  for (pc, s, a, d) in uses do
    let e ← expected bytes seg s a
    if d != e then throw s!"USE {hexNat pc} `{s}` +{a}: displacement {hexInt d} but expected {hexInt e}"
    out := out ++ [s!"USE {hexNat pc} {s} addend {a} disp {hexInt d} expected {hexInt e} ok"]
  let occ ← relaxedInText elf
  let ingPcs := sites.map (·.1)
  let mut ext : List (Nat × String) := []
  for pc in occ do
    unless ingPcs.contains pc do
      ext := ext ++ [(pc, (funcAt elf pc).getD "?")]
  for (pc, fn, ld) in sites do
    unless occ.contains pc do throw s!"ingested site {hexNat pc} is not in .text"
    let s := tlsSymOf ld
    -- The first use after the site, for the agreement with the analysis script.
    let d ← firstRaxDisp elf pc
    let some (_, _, a, _) := uses.find? fun (u, s', _, _) => s' == s && pc < u
      | throw s!"site {hexNat pc}: no @DTPOFF use of `{s}` after it"
    let e ← expected bytes seg s a
    out := out ++ [s!"SITE {hexNat pc} ING {s} first {hexInt d} expected {hexInt e} {if d == e then "ok" else "MISMATCH"} | {fn}"]
    if d != e then throw s!"site {hexNat pc}: first displacement {hexInt d}, expected {hexInt e}"
  if ext.length != externalSites.length then
    throw s!"{ext.length} relaxed sites outside the ingested code, expected {externalSites.length}: {ext.map fun (p, f) => (hexNat p, f)}"
  for (pc, fn) in ext do
    let some (_, k, a) := externalSites.find? (·.1 == fn)
      | throw s!"relaxed site {hexNat pc} in `{fn}`, outside the ingested code and the known functions"
    let s := tlsSymOf (tlsIndexSyms.getD k "")
    let d ← firstRaxDisp elf pc
    let e ← expected bytes seg s a
    out := out ++ [s!"SITE {hexNat pc} non {s} first {hexInt d} expected {hexInt e} {if d == e then "ok" else "MISMATCH"} | {fn}"]
    if d != e then throw s!"site {hexNat pc}: first displacement {hexInt d}, expected {hexInt e}"
  out := out ++ [s!"SUMMARY {occ.length} relaxed sites in .text: {sites.length} ingested, {ext.length} outside; " ++
    s!"{uses.length} @DTPOFF uses in the ingested code, each disp = x64TlsTpoff + addend"]
  pure out

end CheckTlsDtpoffProverX64

public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: check-tls-dtpoff-prover-x64 ELF"; return 2
  let bytes ← IO.FS.readBinFile path
  match CheckTlsDtpoffProverX64.run bytes with
  | .ok lines =>
    for l in lines do IO.println l
    return 0
  | .error e =>
    IO.eprintln s!"FAIL {path}: {e}"
    return 1
