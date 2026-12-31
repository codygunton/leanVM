module

public import Bridge.Elf.Binary.Elf64

/-!
# The old checker: what it reads of the file

Copied, word for word, from `formal/Bridge/Elf/Binary/Elf64.lean` of the held checker tree `e584b425c5` (lines 99-104, 793-805, 877-942), which the frozen `P02` names and main does not have: the address
of a symbol of `.symtab` (`definedSymAddr?`), the slot that the loader fills for an import (`loaderSlotCheck`) and the linkage stub through it (`pltStubCheck`).
-/

namespace NativeRustc.Binary.Elf64

@[expose] public section

/-- The first of the reserved section indices. -/
def SHN_LORESERVE : UInt16 := 0xFF00
/-- `st_info & 0xF` of a thread-local. -/
def STT_TLS   : UInt8  := 6

/-- The link-time address of the symbol `name` in `.symtab`: the one value of its entries that are
defined in a section (`0 < st_shndx < SHN_LORESERVE`: not undefined, absolute or common) and are not
thread-local (`STT_TLS`, whose value is an offset in the TLS block). Such an address moves with the
one load bias of the file, as its code does. `none` when no such entry exists, or when two of them
have different values (an ambiguous name). Several entries with one value, or several names at
one address, are not ambiguous. -/
def File.definedSymAddr? (f : File) (name : String) : Option Nat :=
  let target := name.toUTF8.data.toList
  let vals := (f.symtab.filter fun s => s.nameBytes == target && s.shndx != SHN_UNDEF &&
    s.shndx < SHN_LORESERVE && (s.info &&& 0xF) != STT_TLS).map (·.value)
  match vals with
  | [] => none
  | v :: vs => if vs.all (· == v) then some v else none

/-- The GOT slot that the dynamic loader fills with the address of the symbol `sym` that the file
imports. There must be exactly one `R_X86_64_GLOB_DAT` or `R_X86_64_JUMP_SLOT` relocation whose
`.dynsym` symbol is named `sym`; that symbol must be undefined in the file (`SHN_UNDEF`: the loader
binds it to another object); the relocation's addend must be 0 and no other relocation may touch
its 8 bytes; the slot must lie in `PT_GNU_RELRO` and outside `PT_DYNAMIC`; the file must ask for
immediate binding (`bindsNow`) and must need a dynamic loader (not `runsWithoutLoader`). Then the
loader writes the address it binds `sym` to there before the program runs, and the slot is
read-only after that. -/
def File.loaderSlotCheck (f : File) (sym : String) : Except String Nat := do
  let target := sym.toUTF8.data.toList
  let named (r : Rela) : Bool :=
    (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
      (f.dynsym[r.symIdx.toNat]?.any (·.nameBytes == target))
  let r ← match f.relas.filter named with
    | [r] => pure r
    | [] => throw s!"no GLOB_DAT or JUMP_SLOT relocation names `{sym}`"
    | _ => throw s!"several GLOB_DAT or JUMP_SLOT relocations name `{sym}`"
  let slot := r.offset
  if !(f.dynsym[r.symIdx.toNat]?.any (·.shndx == SHN_UNDEF)) then
    throw s!"`{sym}`, which the relocation at {hexNat slot} names, is defined in the file"
  if r.addend != 0 then
    throw s!"the relocation of `{sym}` at {hexNat slot} has a non-zero addend"
  match f.relas.filter (f.relaTouches slot 8) with
  | [_] => pure ()
  | _ => throw s!"another relocation touches the GOT slot of `{sym}` at {hexNat slot}"
  if !f.bindsNow then
    throw s!"the file does not ask for immediate binding, so the GOT slot of `{sym}` is filled lazily"
  if f.runsWithoutLoader then
    throw s!"the file may run without a dynamic loader, which fills the GOT slot of `{sym}`"
  if f.phdrs.any fun p =>
      p.pType == PT_DYNAMIC && !decide (p.pVaddr + p.pMemsz ≤ slot ∨ slot + 8 ≤ p.pVaddr) then
    throw s!"the GOT slot of `{sym}` at {hexNat slot} overlaps PT_DYNAMIC"
  if !f.inRelro slot 8 then
    throw s!"the GOT slot of `{sym}` at {hexNat slot} is not covered by PT_GNU_RELRO"
  pure slot

/-- The addresses in the `count` bytes from file offset `segOff` (at address `segVa`) of a segment,
starting at its byte `i`, where the 6 bytes `FF 25 disp32` (`jmp *disp32(%rip)`, no prefix) jump
through the 8-byte word at `slot`, prepended to `acc`. The caller keeps the 6 bytes in the segment. -/
def scanRipJmpsAux (bs : ByteArray) (segOff segVa slot : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let o := segOff + i
    let hit := readU8 bs o == some 0xFF && readU8 bs (o + 1) == some 0x25 &&
      (readI32LE bs (o + 2)).any fun d => ((segVa + i + 6 : Nat) : Int) + d == (slot : Int)
    scanRipJmpsAux bs segOff segVa slot rem (i + 1) (if hit then (segVa + i) :: acc else acc)

/-- The procedure linkage table stub of the symbol `sym` that the file imports: the one address in
the file bytes of an executable `PT_LOAD` segment whose 6 bytes are `jmp *disp32(%rip)` (`FF 25`,
no prefix) through the GOT slot that the loader fills with `sym` (`loaderSlotCheck`). The 6 bytes
must lie in a segment with `PF_X` and without `PF_W`, and no relocation may touch them. A call to
the stub jumps to the address that the loader binds `sym` to. Two such jumps (another stub, or a
`jmp *sym@GOTPCREL(%rip)` in the code) are rejected as ambiguous. -/
def File.pltStubCheck (f : File) (sym : String) : Except String Nat := do
  let slot ← f.loaderSlotCheck sym
  let stubs := f.execSegments.foldl (init := []) fun acc p =>
    scanRipJmpsAux f.bytes p.pOffset p.pVaddr slot (p.pFilesz - 5) 0 acc
  let stub ← match stubs with
    | [s] => pure s
    | [] => throw s!"no jmp *disp32(%rip) in an executable segment reads the GOT slot of `{sym}` at {hexNat slot}"
    | _ => throw s!"several jmp *disp32(%rip) read the GOT slot of `{sym}` at {hexNat slot}: {stubs.map hexNat}"
  if !f.isExecNonWritable stub 6 then
    throw s!"the PLT stub of `{sym}` at {hexNat stub} is not PF_X && !PF_W"
  if !f.noRelasInRange stub 6 then
    throw s!"a dynamic relocation touches the PLT stub of `{sym}` at {hexNat stub}"
  pure stub

/-- `st_info & 0xF` of a data object and of a function. -/
def STT_OBJECT : UInt8 := 1
def STT_FUNC   : UInt8 := 2

end

end NativeRustc.Binary.Elf64
