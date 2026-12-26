module

public import Bridge.Elf.X64.Basic
public import Bridge.Elf.ElfWitness
public import Bridge.Elf.Binary.Elf64
public import Bridge.Elf.Binary.DecodeX64
public import Std.Data.HashSet.Basic

/-!
# Linked-ELF layout bridge for x86-64

Connects raw linked x86-64 ELF bytes (`ByteArray`) to a concrete Kraken `Host` instance via the
pure Lean ELF64 parser (`Elf.Binary.Elf64`), variable-length scalar x86-64 decoder
(`Elf.Binary.DecodeX64`), and `Elf.ElfWitness` (address-sorted sections with `.word` gap
fillers):

- `verifyX64Elf`: pure, total validator checking ELF64 headers, disjoint `PT_LOAD` segments,
  non-executable `PT_GNU_STACK`, non-export of hidden symbols in `.dynsym`, `PF_X && !PF_W` code
  segments, 1-to-1 decoded instruction match (with exact per-instruction byte sizes and canonical
  NOP alignment padding) for every function in `spec.codeFns`, `PF_R && !PF_W` read-only `.rodata`
  segments with exact byte-for-byte contents, RELRO-protected `R_X86_64_RELATIVE` GOT slots for
  every symbol in `spec.gotSyms`, section non-overlap and non-wrap (`flatSecsOk`), and global
  label uniqueness (`allDistinct`).
- `x64ExtEdgesCheck`: with `X64ElfSpec.checkExtTargets` (off by default), each direct call, jump
  and conditional jump of the code to a label that `allowExt` leaves external must reach the
  address of the symbol of that name that `.symtab` defines once (`x64ExtTargets`), and each
  RIP-relative `lea` of such a label, but an assembler local (`.L…`), must compute it.
- `x64RelroPlaceCheck`: each relocated table of `spec.relroSecs` is at an address other than `0`, a multiple of
  its label's alignment (`spec.rodataAlign`), and does not wrap around.
- `x64Low31Check`: where a relocated table holds a relative word (`RelroItem.rel32`), each code function, read-only
  table and relocated table ends below the link-time address `2 ^ 31`.
- `x64DataAlignCheck`: each static of `spec.dataSecs` at an address other than `0`, a multiple of its label's alignment
  (`spec.dataAlign`).
- `x64StaticExtCheck`: each word of a static that names a symbol outside the checked sections, of which the spec lists
  the exact words (`X64ElfSpec.staticExtWords`), holds the address that `.symtab` gives the one symbol of that name.
- `x64ImageBaseCheck`: with `X64ElfSpec.headerAtZero`, the first `PT_LOAD` maps the file's start, its ELF header, at the
  link-time address `0`.
- `x64GotEvidenceCheck`: with a non-empty `X64ElfSpec.extGotSyms`, the slot of each of them is the
  one `GLOB_DAT` or `JUMP_SLOT` relocation of that undefined symbol, in `PT_GNU_RELRO`, under
  immediate binding (`File.loaderSlotCheck`), and every GOT slot of the layout is of `gotSyms` or
  of `extGotSyms`.
- `x64PltTable`: the label `sym@PLT` of each symbol of `X64ElfSpec.pltSyms` resolves, for the
  decoded instructions, to the one `jmp *disp32(%rip)` stub through that symbol's loader-filled GOT
  slot (`File.pltStubCheck`), so each call or jump to it must reach that stub exactly.
- `verifyX64Elf_layout`: a layout theorem. From the structural part of an accepted layout
  (`X64ElfLayout.structuralOk`) it proves that the `Host` built by `mkX64Host` holds every code
  function at its address in the layout (`Placed`), resolves every `.rodata` label to its address
  in the layout, and resolves each GOT slot's label (`gotLabel`) to its address in `lay.gotAddrs`.
  It does not use the ELF bytes:
  the byte checks of `verifyX64ElfBytes` are executable checks that no theorem uses.
- `checkLinkedElfX64`: self-discovering entry point that locates callees, `.rodata` tables, GOT
  slots, and exact per-instruction byte sizes directly from `.symtab` (or entry hints) and decoded
  RIP-relative instructions, then checks the discovered layout with `verifyX64Elf`.
-/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.X64
open NativeRustc.ElfWitness
open NativeRustcX64

@[expose] public section

/-! ## The thread-local layout of a linked x86-64 executable

The pinned assembly reaches its thread-locals local-dynamically (`leaq S@TLSLD(%rip), %rdi; callq
__tls_get_addr@PLT`, then `S@DTPOFF+a(%rax)`). The linker of an EXECUTABLE relaxes each access to the
local-exec form: the pair becomes the 12 bytes of `mov %fs:0, %rax` with three `data16` prefixes
(`x64RelaxedTlsBytes`, `Bridge.Elf.Binary.DecodeX64`), and the 32-bit displacement of each `S@DTPOFF+a`
operand in code becomes the thread-pointer offset of `S` plus `a`. In x86-64 variant II, for the TLS segment
of the executable (module 1), that offset is `st_value(S) - alignUp(p_memsz, p_align)`
(`x64TlsTpoff`), computed here in `Int`.

- `x64TlsSegment`: `(p_vaddr, p_memsz, p_align)` of the ONE `PT_TLS` program header.
- `x64TlsSymValue`: the module-relative `st_value` of the ONE `.symtab` symbol of that name, which must be
  `STT_TLS` and defined in a section.
- `x64TlsSupported`: the layouts the formula is claimed for. It rejects a file that is not an
  executable (`ET_EXEC`, or `ET_DYN` with `DF_1_PIE`: no claim for a shared object), a `p_align` that is
  not a power of two (`0` and `1` mean no alignment), a nonzero residue `p_vaddr % p_align` (for which the
  loader's block offset differs from the linker's), `p_filesz > p_memsz`, and a block of `2 ^ 31` bytes
  or more (so each offset fits a sign-extended `disp32`).
- `x64DtpoffWindows`: the address of the `@DTPOFF` label of each thread-local, its offset modulo `2 ^ 64`;
  `x64DtpoffWindows_sound` states what an accepted result gives.

TRUST (not checked here): the loader places the block of module 1 so that it ends at the thread pointer
`TP` and stores `TP` at `%fs:0` (the x86-64 variant II convention of the System V psABI), with `TP` aligned
to at least `p_align`. Equal displacements do NOT show that the relaxed instruction has the effects of the
modelled pair (registers, flags, the pushed return address): that simulation obligation is stated with the
model (`ProverAsm.Statement.X64`), not here.
-/


/-- `PT_TLS`, the program header of the thread-local storage template. -/
def PT_TLS : UInt32 := 7

/-- `(p_type, p_vaddr, p_memsz, p_align)` of program header `i` of `elfBytes`, read at the header table of
`f`; `none` past the file's end. (`Phdr` does not hold `p_align`.) -/
def x64PhdrTypeVaMemAlign (elfBytes : ByteArray) (f : File) (i : Nat) : Option (UInt32 × Nat × Nat × Nat) := do
  let base := f.ehdr.ePhoff + i * f.ehdr.ePhentsize
  let t ← readU32LE elfBytes base
  let va ← readU64LE elfBytes (base + 16)
  let msz ← readU64LE elfBytes (base + 40)
  let al ← readU64LE elfBytes (base + 48)
  pure (t, va.toNat, msz.toNat, al.toNat)

/-- **The TLS segment** of the ELF `elfBytes`: `(p_vaddr, p_memsz, p_align)` of its one `PT_TLS` program
header. `none` when the file does not parse, or has no `PT_TLS` header or several. -/
def x64TlsSegment (elfBytes : ByteArray) : Option (Nat × Nat × Nat) :=
  match parse elfBytes with
  | .error _ => none
  | .ok f =>
    let tls := (List.range f.ehdr.ePhnum).filterMap fun i =>
      match x64PhdrTypeVaMemAlign elfBytes f i with
      | some (t, va, msz, al) => if t == PT_TLS then some (va, msz, al) else none
      | none => none
    match tls with
    | [s] => some s
    | _ => none

/-- Whether the `.symtab` symbol `s` is a thread-local defined in a section (`STT_TLS`,
`0 < st_shndx < SHN_LORESERVE`). -/
def x64SymIsDefinedTls (s : Sym) : Bool :=
  (s.info &&& 0xF) == STT_TLS && s.shndx != SHN_UNDEF && s.shndx < SHN_LORESERVE

/-- **A thread-local's module-relative value**: the `st_value` of the one `.symtab` symbol named `sym`,
which must be a thread-local defined in a section (`x64SymIsDefinedTls`). `none` when the file does not
parse, when no symbol or several symbols have that name, or when the one symbol is not such a
thread-local. -/
def x64TlsSymValue (elfBytes : ByteArray) (sym : String) : Option Nat :=
  match parse elfBytes with
  | .error _ => none
  | .ok f =>
    let target := sym.toUTF8.data.toList
    match f.symtab.filter (·.nameBytes == target) with
    | [s] => if x64SymIsDefinedTls s then some s.value else none
    | _ => none

/-- `n` rounded up to the alignment `a` (`a ≤ 1`: `n` itself). -/
def x64TlsAlignUp (n a : Nat) : Nat := if a ≤ 1 then n else (n + a - 1) / a * a

/-- The thread-pointer offset (x86-64 variant II, local exec) of the thread-local whose module-relative
value is `v`, in the TLS segment of size `memsz` and alignment `al`, in `Int`. -/
def x64TlsTpoff (v memsz al : Nat) : Int := (v : Int) - (x64TlsAlignUp memsz al : Int)

/-- Whether `elfBytes` is an executable: `ET_EXEC`, or `ET_DYN` whose `DT_FLAGS_1` has `DF_1_PIE`. A
shared object fails. -/
def x64IsExecutable (f : File) : Bool :=
  f.ehdr.eType == ET_EXEC ||
    (f.ehdr.eType == ET_DYN &&
      match f.dynEntries with
      | some es => es.any fun (tag, val) => tag == DT_FLAGS_1 && (val &&& DF_1_PIE) != 0
      | none => false)

/-- `p_filesz` of the one `PT_TLS` program header of `f` (`Phdr` holds it); `none` with zero or several. -/
def x64TlsFilesz (f : File) : Option Nat :=
  match f.phdrs.filter (·.pType == PT_TLS) with
  | [p] => some p.pFilesz
  | _ => none

/-- **The TLS layouts the offset formula is claimed for** (the segment `(va, memsz, al)` of `elfBytes`):
an executable, `al` `0`, `1` or a power of two, residue `va % al = 0`, `p_filesz ≤ p_memsz`, and the
rounded block below `2 ^ 31` bytes. Every other layout is rejected. -/
def x64TlsSupported (elfBytes : ByteArray) (va memsz al : Nat) : Bool :=
  match parse elfBytes with
  | .error _ => false
  | .ok f =>
    x64IsExecutable f &&
      (decide (al ≤ 1) || al &&& (al - 1) == 0) &&
      (decide (al ≤ 1) || va % al == 0) &&
      (match x64TlsFilesz f with
        | some fsz => decide (fsz ≤ memsz)
        | none => false) &&
      decide (x64TlsAlignUp memsz al < 2 ^ 31)

/-- The `@DTPOFF` label of the thread-local `sym`. -/
def x64DtpoffLabel (sym : String) : String := sym ++ "@DTPOFF"

/-- The address of the `@DTPOFF` label of each thread-local of `syms` in the segment of size `memsz` and
alignment `al`: its thread-pointer offset modulo `2 ^ 64`. Each symbol must resolve (`x64TlsSymValue`) and
lie in the segment (`v ≤ memsz`). -/
def x64DtpoffWindowsAux (elfBytes : ByteArray) (memsz al : Nat) :
    List String → Except String (List (String × Nat))
  | [] => .ok []
  | s :: ss =>
    match x64TlsSymValue elfBytes s with
    | none => .error s!"TLS: `{s}` is not one defined STT_TLS symbol of .symtab"
    | some v =>
      if v ≤ memsz then
        match x64DtpoffWindowsAux elfBytes memsz al ss with
        | .error e => .error e
        | .ok rest => .ok ((x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) :: rest)
      else .error s!"TLS: `{s}` at {v} lies outside the TLS segment of {memsz} bytes"

/-- **The `@DTPOFF` windows** of the thread-locals `syms` in `elfBytes`: the one TLS segment, accepted by
`x64TlsSupported`, and the label `sym@DTPOFF` of each at `x64TlsTpoff v memsz al` modulo `2 ^ 64`. -/
def x64DtpoffWindows (elfBytes : ByteArray) (syms : List String) : Except String (List (String × Nat)) :=
  match x64TlsSegment elfBytes with
  | none => .error "TLS: no single PT_TLS program header"
  | some (va, memsz, al) =>
    if x64TlsSupported elfBytes va memsz al then x64DtpoffWindowsAux elfBytes memsz al syms
    else .error s!"TLS: unsupported TLS segment (p_vaddr {hexNat va}, p_memsz {memsz}, p_align {al}): \
      not an executable, p_align not 0, 1 or a power of two, a nonzero residue, p_filesz > p_memsz, or \
      a block of 2^31 bytes or more"

theorem x64DtpoffWindowsAux_sound {elfBytes : ByteArray} {memsz al : Nat} :
    ∀ {syms : List String} {ws : List (String × Nat)},
      x64DtpoffWindowsAux elfBytes memsz al syms = .ok ws →
      ∀ s ∈ syms, ∃ v, x64TlsSymValue elfBytes s = some v ∧ v ≤ memsz ∧
        (x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) ∈ ws
  | [], _, _, s, hs => by simp at hs
  | t :: ts, ws, h, s, hs => by
    cases hv : x64TlsSymValue elfBytes t with
    | none => exact absurd h (by simp [x64DtpoffWindowsAux, hv])
    | some v =>
      by_cases hle : v ≤ memsz
      · cases hr : x64DtpoffWindowsAux elfBytes memsz al ts with
        | error e => exact absurd h (by simp [x64DtpoffWindowsAux, hv, hle, hr])
        | ok rest =>
          simp only [x64DtpoffWindowsAux, hv, hle, hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨v, hv, hle, List.mem_cons_self⟩
          · obtain ⟨v', hv', hle', hm⟩ := x64DtpoffWindowsAux_sound hr s hs'
            exact ⟨v', hv', hle', List.mem_cons_of_mem _ hm⟩
      · exact absurd h (by simp [x64DtpoffWindowsAux, hv, hle])

theorem x64TlsSupported_residue {elfBytes : ByteArray} {va memsz al : Nat}
    (h : x64TlsSupported elfBytes va memsz al = true) : al ≤ 1 ∨ va % al = 0 := by
  unfold x64TlsSupported at h
  cases hp : parse elfBytes with
  | error e => rw [hp] at h; exact absurd h (by simp)
  | ok f =>
    rw [hp] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h.1.1.2

/-- **What accepted `@DTPOFF` windows give**: the one TLS segment `(va, memsz, al)`, its start aligned
(`al ≤ 1 ∨ va % al = 0`), and for each thread-local of `syms` its value `v` (the one defined `STT_TLS`
symbol of that name, inside the segment) with its label at `x64TlsTpoff v memsz al` modulo `2 ^ 64`. -/
theorem x64DtpoffWindows_sound {elfBytes : ByteArray} {syms : List String} {ws : List (String × Nat)}
    (h : x64DtpoffWindows elfBytes syms = .ok ws) :
    ∃ va memsz al, x64TlsSegment elfBytes = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧
      ∀ s ∈ syms, ∃ v, x64TlsSymValue elfBytes s = some v ∧ v ≤ memsz ∧
        (x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) ∈ ws := by
  cases hseg : x64TlsSegment elfBytes with
  | none => exact absurd h (by simp [x64DtpoffWindows, hseg])
  | some p =>
    obtain ⟨va, memsz, al⟩ := p
    by_cases hs : x64TlsSupported elfBytes va memsz al = true
    · simp only [x64DtpoffWindows, hseg, hs, ↓reduceIte] at h
      exact ⟨va, memsz, al, rfl, x64TlsSupported_residue hs, x64DtpoffWindowsAux_sound h⟩
    · exact absurd h (by simp [x64DtpoffWindows, hseg, hs])

/-- The window's address, read back as a 64-bit label value, is the offset modulo `2 ^ 64`. -/
theorem int64_ofNat_emod_toNat (t : Int) : Int64.ofNat ((t % (2 ^ 64 : Int)).toNat) = Int64.ofInt t := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
  have h0 : 0 ≤ t % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
  have h1 : t % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  norm_cast


/-- An item of a relocated read-only table (`X64ElfSpec.relroSecs`): bytes the file holds, an
8-byte word the loader fills with a label's address (`R_X86_64_RELATIVE`), or a 4-byte word the
linker fills with a label's address minus the table's (`.long l - table`, a relative switch table),
truncated to 32 bits, signed. -/
inductive RelroItem where
  | bytes (bs : List UInt8)
  | sym (l : Label)
  | rel32 (l : Label)
  deriving Repr, BEq, DecidableEq

/-- One word of a writable static that names a symbol outside the checked sections: the word at `offset` in the static
`static` holds the address of `target`.

What `x64StaticExtCheck` establishes of the file: `.symtab` has ONE entry named `target`, defined in a section, of the
type `symType` (`st_info & 0xF`), at an address in a `PT_LOAD` whose flags are exactly `segFlags`; and the word holds
that address when the program starts (`x64StaticWord`). In the statement's coordinates that is the label's address on a
host that binds `target` as `.symtab` does (`x64ExtTargets`, which `LinkedRuntimeInstance` asks).

What it does NOT establish: that the code or data at that address is what the source calls `target`. `.symtab` is what
the linker wrote, the bytes there are not compared with any program, and no contract of `target` follows. A `target`
that the dynamic loader binds, not this file, has no such entry: its word needs the assumption on the loader
(`SymbolsResolve` in the prover's statement), and this check refuses it. -/
structure X64StaticExtWord where
  static   : Label
  offset   : Nat
  target   : Label
  symType  : UInt8
  segFlags : UInt32
  deriving Repr, DecidableEq

/-- Specification of the x86-64 functions, `.rodata` tables, and GOT slots to verify in a linked ELF. -/
structure X64ElfSpec where
  /-- Code functions `(symbolName, provedProgram)`. -/
  codeFns    : List (String × Program)
  /-- Read-only data tables `(label, expectedBytes)`. -/
  rodataSecs : List (Label × List UInt8)
  /-- Symbols whose GOT slots must resolve via RELRO (`R_X86_64_RELATIVE` on `ET_DYN`) to their code label. -/
  gotSyms    : List Label
  /-- Symbol names that must not be exported as defined entries in `.dynsym`. -/
  hiddenSyms : List String
  /-- Predicate for dead unreachable panic/message labels allowed to remain external. -/
  allowExt   : Label → Bool := fun _ => false
  /-- Check each direct call, jump and conditional jump of the code to a label that `allowExt`
  leaves external, and each RIP-relative `lea` of such a label other than an assembler local,
  against the ELF (`x64ExtEdgesCheck`): its target or effective address must be the address of a
  symbol of that name that `.symtab` defines once (`File.definedSymAddr?`). Off by default. -/
  checkExtTargets : Bool := false
  /-- Symbols the code reads through GOT slots that the dynamic loader fills: the layout must put
  the slot of each at the one slot that `File.loaderSlotCheck` finds. When the list is not empty,
  every GOT slot of the layout must be of a symbol of `gotSyms` or of it (`x64GotEvidenceCheck`).
  Empty by default. -/
  extGotSyms : List Label := []
  /-- Symbols whose procedure linkage table stub the code calls or jumps to (`sym@PLT`,
  `x64PltLabel`): the label resolves to the stub that `File.pltStubCheck` finds, a checked
  `jmp *disp32(%rip)` through the slot that the loader fills with `sym`, and each call or jump to
  it must reach that stub exactly (`x64PltTable`). Empty by default. -/
  pltSyms : List Label := []
  /-- Read-only tables that hold relocated words, such as vtables `(label, items)`: each item bytes
  the file holds, or an 8-byte word the loader fills with a label's address (`RelroItem`). A label that `allowExt` leaves
  external must be at the one address `.symtab` gives it, where it gives one; where it gives none (an assembler local),
  the word is not compared with anything. -/
  relroSecs  : List (Label × List RelroItem) := []
  /-- Writable statics `(label, items)`, such as a `static` or a `.bss` counter: each in a writable
  `PT_LOAD` outside `PT_GNU_RELRO`, its items the bytes it holds when the program starts (a
  `.bss` static's zeros past `p_filesz`) or a word the loader fills with a label's address: the label is placed, or the
  word is one of `staticExtWords`. -/
  dataSecs   : List (Label × List RelroItem) := []
  /-- The words of statics that name a symbol outside the checked sections: these exact words and no others. `allowExt`
  allows none of them: it says only that the check leaves a label unresolved. `x64StaticExtCheck` checks each;
  `X64StaticExtWord` says what that establishes. Empty by default. -/
  staticExtWords : List X64StaticExtWord := []
  /-- Thread-locals the code reaches by local-dynamic accesses (`S`, the symbol of `S@TLSLD` and
  `S@DTPOFF`). When not empty, the layout must put the label `S@DTPOFF` of each at its thread-pointer
  offset in the ELF's one TLS segment, modulo `2 ^ 64` (`x64TlsLayoutCheck`, `x64DtpoffWindows`), so
  that the decoder compares each `S@DTPOFF+a` displacement with it. Empty by default. -/
  tlsSyms    : List Label := []
  /-- The alignment each read-only and each relocated table's address must have (`x64RodataCheck`,
  `x64RelroPlaceCheck`): positive and a divisor of 4096. `1` by default (no alignment). -/
  rodataAlign : Label → Nat := fun _ => 1
  /-- Each read-only table also in a segment that is not `PF_X`, and apart from every `PT_TLS`,
  `PT_GNU_RELRO`, `PT_DYNAMIC` and writable `PT_LOAD` range (`x64RodataCheck`). Off by default. -/
  rodataStrict : Bool := false
  /-- The file's first `PT_LOAD` maps its start, the ELF header, at the link-time address `0` (`x64ImageBaseCheck`): the
  image itself then occupies the byte at its load bias. Off by default. -/
  headerAtZero : Bool := false
  /-- The alignment each static's address must have (`x64DataAlignCheck`): positive and a divisor of 4096. `1` by default
  (no alignment). -/
  dataAlign : Label → Nat := fun _ => 1

/-- Concrete virtual-address and instruction-size layout of an x86-64 ELF binary. -/
structure X64ElfLayout where
  /-- Virtual address of each function in `spec.codeFns` (same order). -/
  codeAddrs   : List Nat
  /-- Per-instruction byte sizes of each function in `spec.codeFns` (same order). -/
  instrSizes  : List (List Nat)
  /-- Virtual address of each table in `spec.rodataSecs` (same order). -/
  rodataAddrs : List Nat
  /-- Verified `(symbol, gotSlotVaddr)` pairs. -/
  gotAddrs    : List (Label × Nat)
  /-- Virtual address of each table in `spec.relroSecs` (same order). -/
  relroAddrs  : List Nat := []
  /-- Virtual address of each static in `spec.dataSecs` (same order). -/
  dataAddrs   : List Nat := []
  /-- The `@DTPOFF` windows `(S@DTPOFF, address)` of `spec.tlsSyms` (same order): empty sections whose
  only directive is the label, at the thread-pointer offset modulo `2 ^ 64` (near `2 ^ 64`: the offsets
  are negative). Model-only: the process maps nothing there. -/
  dtpoffAddrs : List (Label × Nat) := []
  /-- The read-only tables may share bytes: the linker folds equal mergeable constants, so two labels
  can be at one address, or one table inside or across another. Set by the prover's check only
  (`checkLinkedElfX64`'s `foldRodata`). Then each table's section holds only its own bytes up to the
  next table's address (`x64RodataRun`), so the sections do not overlap, and `x64RodataCheck` checks
  that every byte of every table lies in some table's section (`x64Tiled`); its other checks of each
  table, its bytes at its own address against the ELF and against every other table, run on every
  layout. `false`: every table's section holds all its bytes, as before. -/
  rodataFold  : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Build a `FlatSec` for one x86-64 code function. -/
def x64CodeFlatSec (vaddr : Nat) (prog : Program) (szs : List Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := prog
  dirSizes := instrSizeList prog szs
  byteLen  := szs.foldl (· + ·) 0

/-- Build a `FlatSec` for one read-only data table `[.label lbl, .byteArray bs]`. -/
def x64RodataFlatSec (lbl : Label) (bs : List UInt8) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label lbl, .byteArray ⟨bs.toArray⟩]
  dirSizes := [1, 1]
  byteLen  := bs.length

/-! ## Folded read-only tables

In a folded layout (`X64ElfLayout.rodataFold`) the tables `ts` (each `((label, bytes), address)`, in
the order of `spec.rodataSecs`) may overlap. Table `j` keeps its own section, its label at its own
address, but the section holds only the bytes from that address up to the next table's address, or
up to the end of the tables that start at or before it (`x64RodataRun`). A table with a later table at
the same address holds no byte. So no two tables' sections overlap, every label stays at its address,
and the byte arrays are split at every label. The bytes come from a table that covers them, the
first in `ts` that starts at or before the address and ends last (`x64RodataCarrier`). Which table
holds a byte does not matter: `x64RodataCheck` requires every two tables to agree on every byte they
share. -/

/-- The end of the tables of `ts` that start at or before `a`: the largest `address + length`, at
least `a + n`. -/
def x64RodataCover (ts : List ((Label × List UInt8) × Nat)) (a n : Nat) : Nat :=
  ts.foldl (fun m t => if t.2 ≤ a then max m (t.2 + t.1.2.length) else m) (a + n)

/-- The first address of a table of `ts` after `a`, or `e` if it is less. -/
def x64RodataNext (ts : List ((Label × List UInt8) × Nat)) (a e : Nat) : Nat :=
  ts.foldl (fun m t => if a < t.2 then min m t.2 else m) e

/-- The first table of `ts` that starts at or before `a` and ends at `e`. -/
def x64RodataCarrier (ts : List ((Label × List UInt8) × Nat)) (a e : Nat) :
    Option ((Label × List UInt8) × Nat) :=
  ts.find? fun t => decide (t.2 ≤ a) && t.2 + t.1.2.length == e

/-- The bytes that table `j` of `ts` holds in a folded layout: none if a later table starts at its
address; otherwise those from its address up to the next table's address or the end of the tables
that start at or before it (`x64RodataCover`), whichever is first. -/
def x64RodataRun (ts : List ((Label × List UInt8) × Nat)) (j : Nat) : List UInt8 :=
  match ts[j]? with
  | none => []
  | some ((_, bs), a) =>
    if (ts.drop (j + 1)).any (fun t => t.2 == a) then [] else
    let cover := x64RodataCover ts a bs.length
    let e := x64RodataNext ts a cover
    match x64RodataCarrier ts a cover with
    | some ((_, cb), ca) => (cb.drop (a - ca)).take (e - a)
    | none => []

/-- The sections of the tables `ts` in a folded layout: table `j`'s label at its address, then its
bytes `x64RodataRun ts j`. -/
def x64RodataFoldSecs (ts : List ((Label × List UInt8) × Nat)) : List (FlatSec Instr ConstExpr) :=
  ts.mapIdx fun j t => x64RodataFlatSec t.1.1 (x64RodataRun ts j) t.2

/-- Build a `FlatSec` for the GOT slot of symbol `sym`: its label `sym@GOTPCREL` (`gotLabel`), where
Kraken resolves a `sym@GOTPCREL(%rip)` operand, and the 8-byte word that holds `sym`'s address. -/
def x64GotFlatSec (sym : Label) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label (gotLabel sym), .word 8 (.label sym)]
  dirSizes := [1, 1]
  byteLen  := 8

/-- The directive of an item of the relocated table `tbl`: its bytes, the 8-byte word of a label,
or the 4-byte word of a label minus `tbl`. -/
def RelroItem.directive (tbl : Label) : RelroItem → Directive
  | .bytes bs => .byteArray ⟨bs.toArray⟩
  | .sym l => .word 8 (.label l)
  | .rel32 l => .word 4 (.sub (.label l) (.label tbl))

/-- The bytes a relocated table's item takes. -/
def RelroItem.size : RelroItem → Nat
  | .bytes bs => bs.length
  | .sym _ => 8
  | .rel32 _ => 4

/-- The little-endian bytes of a 32-bit word. -/
def le32Bytes (w : BitVec 32) : List UInt8 :=
  (List.range 4).map fun i => (w.toNat / 256 ^ i % 256).toUInt8

/-- The flags of the `PT_LOAD` segment whose memory image covers `[vaddr, vaddr + size)`, and the
bytes it maps there when the program starts, before any relocation: the file's up to the segment's
`p_filesz`, zeros after it up to `p_memsz` (a `.bss`). -/
def loadedBytes (f : File) (vaddr size : Nat) : Option (UInt32 × List UInt8) := do
  let p ← f.loadSegments.find? fun p =>
    decide (p.pVaddr ≤ vaddr) && decide (vaddr + size ≤ p.pVaddr + p.pMemsz)
  let inFile := min size (p.pVaddr + p.pFilesz - vaddr)
  let fileBytes ← if inFile = 0 then some [] else
    (sliceBytes f.bytes (p.pOffset + (vaddr - p.pVaddr)) inFile).map (·.data.toList)
  pure (p.pFlags, fileBytes ++ List.replicate (size - inFile) 0)

/-- Build a `FlatSec` for one relocated read-only table: its label, then its items. -/
def x64RelroFlatSec (lbl : Label) (items : List RelroItem) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := .label lbl :: items.map (RelroItem.directive lbl)
  dirSizes := 1 :: items.map fun _ => 1
  byteLen  := (items.map RelroItem.size).sum

/-- Build the empty `FlatSec` of a `@DTPOFF` window: its label only, at `vaddr`. -/
def x64DtpoffFlatSec (lbl : Label) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label lbl]
  dirSizes := [1]
  byteLen  := 0

/-- The read-only tables' sections: one per table of `spec.rodataSecs`, its label at its address in
`lay`, then all its bytes, or in a folded layout its bytes `x64RodataRun`. -/
def X64ElfLayout.rodataSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  if lay.rodataFold then x64RodataFoldSecs (spec.rodataSecs.zip lay.rodataAddrs) else
    (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => x64RodataFlatSec rd.1 rd.2 va)

/-- Unsorted code, `.rodata`, GOT, relocated-table, static and `@DTPOFF` window sections from `spec` and
`lay`. A static's section is as a relocated table's: its label, then its items. -/
def X64ElfLayout.rawSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map
    (fun ((fn, va), szs) => x64CodeFlatSec va fn.2 szs) ++
  (lay.rodataSections spec ++
  (lay.gotAddrs.map (fun (sym, va) => x64GotFlatSec sym va) ++
  ((spec.relroSecs.zip lay.relroAddrs).map (fun (rt, va) => x64RelroFlatSec rt.1 rt.2 va) ++
  ((spec.dataSecs.zip lay.dataAddrs).map (fun (dt, va) => x64RelroFlatSec dt.1 dt.2 va) ++
  lay.dtpoffAddrs.map (fun (l, va) => x64DtpoffFlatSec l va)))))

/-- Address-sorted code and `.rodata` sections from `spec` and `lay`. -/
def X64ElfLayout.sortedSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSections spec)

/-- Single flattened Kraken `Program` with `.word` gap fillers between sorted sections. -/
def X64ElfLayout.flatProg (spec : X64ElfSpec) (lay : X64ElfLayout) : Program :=
  flattenProg (.int64 0) (lay.sortedSections spec)

/-- The sizes of Kraken's layout of `lay.flatProg spec`, backed by a balanced `NatTree`: an
instruction's and an alignment's size are both the directive's entry. -/
def X64ElfLayout.flatLayout (spec : X64ElfSpec) (lay : X64ElfLayout) : Sizes :=
  let secs := lay.sortedSections spec
  let tree := NatTree.ofList (flattenDirSizes secs)
  { start := flatStartAddr secs
    instrSize := fun i => max 1 (tree.get i)
    instrSize_pos := fun _ => by omega
    alignSize := fun i => max 1 (tree.get i) }

/-- Compute all `(label, vaddr)` pairs inside one x86-64 function from its verified instruction sizes. -/
def x64ProgramLabels (vaddr : Nat) : Program → List Nat → List (Label × Nat)
  | [], _ => []
  | .label l :: ds, szs => (l, vaddr) :: x64ProgramLabels vaddr ds szs
  | .instr _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .instr _ :: ds, [] => x64ProgramLabels vaddr ds []
  | .align _ _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .align _ _ :: ds, [] => x64ProgramLabels vaddr ds []
  | .byteArray arr :: ds, szs => x64ProgramLabels (vaddr + arr.size) ds szs
  | .word n _ :: ds, szs => x64ProgramLabels (vaddr + n) ds szs
  | .nops n :: ds, szs => x64ProgramLabels (vaddr + n) ds szs
  | .nop _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .nop _ :: ds, [] => x64ProgramLabels vaddr ds []

/-- Build the complete label-to-vaddr lookup table for `spec` and `lay`. -/
def X64ElfLayout.labelTable (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).flatMap
    (fun ((fn, va), szs) => x64ProgramLabels va fn.2 szs) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => (rd.1, va)) ++
  lay.gotAddrs.map (fun (sym, va) => (gotLabel sym, va)) ++
  (spec.relroSecs.zip lay.relroAddrs).map (fun (rt, va) => (rt.1, va)) ++
  (spec.dataSecs.zip lay.dataAddrs).map (fun (dt, va) => (dt.1, va)) ++
  lay.dtpoffAddrs

/-- The sections of `lay` that are not read-only tables: the code, the GOT slots, the relocated
tables, the statics and the `@DTPOFF` windows (`rawSections` without its `.rodata` part). -/
def X64ElfLayout.nonRodataSections (spec : X64ElfSpec) (lay : X64ElfLayout) :
    List (FlatSec Instr ConstExpr) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map
    (fun ((fn, va), szs) => x64CodeFlatSec va fn.2 szs) ++
  lay.gotAddrs.map (fun (sym, va) => x64GotFlatSec sym va) ++
  (spec.relroSecs.zip lay.relroAddrs).map (fun (rt, va) => x64RelroFlatSec rt.1 rt.2 va) ++
  (spec.dataSecs.zip lay.dataAddrs).map (fun (dt, va) => x64RelroFlatSec dt.1 dt.2 va) ++
  lay.dtpoffAddrs.map (fun (l, va) => x64DtpoffFlatSec l va)

/-- Lookup a GOT slot virtual address in `lay.gotAddrs`. -/
def X64ElfLayout.lookupGot (lay : X64ElfLayout) (l : Label) : Option Nat :=
  (lay.gotAddrs.find? (fun p => p.1 == l)).map (·.2)

/-- Structural `Host` checks (section lengths, `NatTree` bound, non-overlap/no-wrap, and global label uniqueness). -/
def X64ElfLayout.structuralOk (spec : X64ElfSpec) (lay : X64ElfLayout) : Bool :=
  let secs := lay.sortedSections spec
  let l := lay.flatLayout spec
  let prog := lay.flatProg spec
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  decide (lay.relroAddrs.length = spec.relroSecs.length) &&
  decide (lay.dataAddrs.length = spec.dataSecs.length) &&
  decide ((flattenDirSizes secs).length ≤ 1048576) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-! ## The extension host: the checked sections and further sections `X`

A linked ELF's checked code calls functions it does not contain (the C library, the loader's
`__tls_get_addr`, std's panic and stop functions). `X` is a list of further sections, the code and data
at those addresses: none of it is checked against `elfBytes`. With `X = []` these are `rawSections`,
`flatProg`, `flatLayout` and `structuralOk` (`structuralOkExt_nil`). -/

/-- `rawSections` with the further sections `X`. -/
def X64ElfLayout.rawSectionsExt (spec : X64ElfSpec) (lay : X64ElfLayout)
    (X : List (FlatSec Instr ConstExpr)) : List (FlatSec Instr ConstExpr) :=
  lay.rawSections spec ++ X

/-- The address-sorted sections of `rawSectionsExt`. -/
def X64ElfLayout.sortedSectionsExt (spec : X64ElfSpec) (lay : X64ElfLayout)
    (X : List (FlatSec Instr ConstExpr)) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSectionsExt spec X)

/-- The one flattened `Program` of the checked sections and `X`, with `.word` gap fillers. -/
def X64ElfLayout.flatProgExt (spec : X64ElfSpec) (lay : X64ElfLayout)
    (X : List (FlatSec Instr ConstExpr)) : Program :=
  flattenProg (.int64 0) (lay.sortedSectionsExt spec X)

/-- The sizes of Kraken's layout of `flatProgExt`, as `flatLayout`'s. -/
def X64ElfLayout.flatLayoutExt (spec : X64ElfSpec) (lay : X64ElfLayout)
    (X : List (FlatSec Instr ConstExpr)) : Sizes :=
  let secs := lay.sortedSectionsExt spec X
  let tree := NatTree.ofList (flattenDirSizes secs)
  { start := flatStartAddr secs
    instrSize := fun i => max 1 (tree.get i)
    instrSize_pos := fun _ => by omega
    alignSize := fun i => max 1 (tree.get i) }

/-- `structuralOk` over the checked sections and `X` together: the section lengths, each section of `X` with
one size per directive (so it shifts no later section's sizes in the `NatTree`, and the per-directive
addresses of the checked code are determined), the `NatTree` bound, no section overlapping or wrapping (so `X`
redefines no checked byte), and every label of the union distinct (so `X` redefines no checked label). -/
def X64ElfLayout.structuralOkExt (spec : X64ElfSpec) (lay : X64ElfLayout)
    (X : List (FlatSec Instr ConstExpr)) : Bool :=
  let secs := lay.sortedSectionsExt spec X
  let l := lay.flatLayoutExt spec X
  let prog := lay.flatProgExt spec X
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  decide (lay.relroAddrs.length = spec.relroSecs.length) &&
  decide (lay.dataAddrs.length = spec.dataSecs.length) &&
  X.all (fun s => s.dirSizes.length == s.prog.length) &&
  decide ((flattenDirSizes secs).length ≤ 1048576) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-- `instrSizeList` gives one size per directive. -/
theorem instrSizeList_length : ∀ (prog : Program) (szs : List Nat),
    (instrSizeList prog szs).length = prog.length
  | [], _ => rfl
  | d :: ds, s :: ss => by
    unfold instrSizeList
    split <;> simp [instrSizeList_length]
  | _ :: ds, [] => by simp [instrSizeList, instrSizeList_length]

/-- Every checked section has one size per directive: a code function's (`instrSizeList`), a table's, a GOT
slot's, a relocated table's and a static's. -/
theorem X64ElfLayout.rawSections_dirSizes (spec : X64ElfSpec) (lay : X64ElfLayout) :
    ∀ s ∈ lay.rawSections spec, s.dirSizes.length = s.prog.length := by
  intro s hs
  simp only [X64ElfLayout.rawSections, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩ | hro | ⟨⟨_, _⟩, -, rfl⟩ | ⟨⟨_, _⟩, -, rfl⟩ |
      ⟨⟨_, _⟩, -, rfl⟩ | ⟨⟨_, _⟩, -, rfl⟩
  · simp [x64CodeFlatSec, instrSizeList_length]
  · unfold X64ElfLayout.rodataSections at hro
    split at hro
    · obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp hro
      simp [x64RodataFlatSec]
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hro
      simp [x64RodataFlatSec]
  all_goals simp [x64GotFlatSec, x64RelroFlatSec, x64DtpoffFlatSec]

/-- **Acceptance gives one size per directive** in each section of `X` (`structuralOkExt`'s check), so no
transfer lemma takes it as a hypothesis. -/
theorem X64ElfLayout.structuralOkExt_dirSizes {spec : X64ElfSpec} {lay : X64ElfLayout}
    {X : List (FlatSec Instr ConstExpr)} (h : lay.structuralOkExt spec X = true) :
    ∀ s ∈ X, s.dirSizes.length = s.prog.length := by
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- **With no further section, `structuralOkExt` is `structuralOk`** (the length check on `X` is vacuous). -/
theorem X64ElfLayout.structuralOkExt_nil (spec : X64ElfSpec) (lay : X64ElfLayout) :
    lay.structuralOkExt spec [] = lay.structuralOk spec := by
  simp [X64ElfLayout.structuralOkExt, X64ElfLayout.structuralOk, X64ElfLayout.sortedSectionsExt,
    X64ElfLayout.rawSectionsExt, X64ElfLayout.flatLayoutExt, X64ElfLayout.flatLayout,
    X64ElfLayout.flatProgExt, X64ElfLayout.flatProg, X64ElfLayout.sortedSections]
  rfl

/-- Under `structuralOkExt`, every section of the union, checked or of `X`, has one size per directive. -/
theorem X64ElfLayout.sortedSectionsExt_dirSizes {spec : X64ElfSpec} {lay : X64ElfLayout}
    {X : List (FlatSec Instr ConstExpr)} (h : lay.structuralOkExt spec X = true) :
    ∀ s ∈ lay.sortedSectionsExt spec X, s.dirSizes.length = s.prog.length := by
  intro s hs
  have hs' : s ∈ lay.rawSectionsExt spec X := (mem_sortByVaddr _ s).mp hs
  rcases List.mem_append.mp hs' with hc | hx
  · exact lay.rawSections_dirSizes spec s hc
  · exact X64ElfLayout.structuralOkExt_dirSizes h s hx

/-- **Labels, alignments and gap fillers shift no section's sizes**: when every section has one size per
directive, the size of directive `i` of section `t` sits at that directive's own index in the flattened
program (`flatOffsetOf secs t + i`): a label or an alignment takes its own entry, and each gap filler the
one entry `flattenDirSizes` inserts for it. -/
theorem flattenDirSizes_getElem? {Instr Const : Type} :
    ∀ (secs : List (FlatSec Instr Const)), (∀ s ∈ secs, s.dirSizes.length = s.prog.length) →
    ∀ (t i : Nat) (sec : FlatSec Instr Const), secs[t]? = some sec → i < sec.prog.length →
      (flattenDirSizes secs)[flatOffsetOf secs t + i]? = sec.dirSizes[i]?
  | [], _, _, _, _, ht, _ => by simp at ht
  | [s], _, t, i, sec, ht, _ => by
    cases t with
    | zero => simp_all [flattenDirSizes, flatOffsetOf]
    | succ t => simp at ht
  | s₁ :: s₂ :: rest, h, t, i, sec, ht, hi => by
    have h₁ := h s₁ (by simp)
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      simp only [flattenDirSizes, flatOffsetOf, Nat.zero_add]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega)]
    | succ t =>
      have ih := flattenDirSizes_getElem? (s₂ :: rest) (fun s hs => h s (List.mem_cons_of_mem _ hs)) t i
        sec (by simpa using ht) hi
      have hlen : (s₁.dirSizes ++ [1]).length = s₁.prog.length + 1 := by simp [h₁]
      simp only [flattenDirSizes, flatOffsetOf]
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show s₁.prog.length + 1 + flatOffsetOf (s₂ :: rest) t + i - (s₁.prog.length + 1) =
          flatOffsetOf (s₂ :: rest) t + i by omega]
      exact ih

/-- The alignment of every function's entry: rustc's assembly aligns each function's section to it,
and the ingestion (`RustcIngest.Arch.zeroAligns`) drops an alignment directive inside a function that
pads zero bytes from there. -/
abbrev functionAlign : Nat := 16

/-- The label of the procedure linkage table stub of `sym`, as Kraken reads `callq sym@PLT`. -/
def x64PltLabel (sym : Label) : Label := sym ++ "@PLT"

/-- The labels of the stubs of `spec.pltSyms` in the ELF `elf`, each at the stub that
`File.pltStubCheck` finds; fails when one is missing or ambiguous. Empty for an empty list. -/
def x64PltTable (spec : X64ElfSpec) (elf : File) : Except String (List (Label × Nat)) :=
  spec.pltSyms.mapM fun sym => do pure (x64PltLabel sym, ← elf.pltStubCheck sym)

/-- The address of the procedure linkage table stub of `sym` in the ELF `elfBytes`
(`File.pltStubCheck`), in the coordinates of the layout's addresses; `none` when the file does not
parse or the check fails. The address that the stub jumps to is the loader's binding of `sym`, read
from `x64LoaderSlot`. -/
def x64PltStub (elfBytes : ByteArray) (sym : Label) : Option Nat :=
  match NativeRustc.Binary.Elf64.parse elfBytes >>= fun elf => elf.pltStubCheck sym with
  | .ok stub => some stub
  | .error _ => none

/-- The link-time address that the ELF `elfBytes` gives the label `l` outside the checked sections:
the one address of a symbol named `l` that `.symtab` defines (`File.definedSymAddr?`), in the
coordinates of the layout's code addresses. `none` when the file does not parse, or when `.symtab`
does not define `l` (a symbol of the C library, for one) or defines it at two addresses. -/
def x64ExtTargets (elfBytes : ByteArray) (l : Label) : Option Nat :=
  match NativeRustc.Binary.Elf64.parse elfBytes with
  | .ok elf => elf.definedSymAddr? l
  | .error _ => none

/-- The target of a direct call or jump `.rel t`, without Kraken's `- after_current_instruction`
(as `targetMatches` takes it). -/
def x64RelInner : ConstExpr → ConstExpr
  | .sub inner .after_current_instruction => inner
  | other => other

/-- The labels of a constant expression. -/
def x64ConstLabels : ConstExpr → List Label
  | .label l => [l]
  | .add a b | .sub a b => x64ConstLabels a ++ x64ConstLabels b
  | _ => []

/-- Check the external edge of the instruction `expected`, at `pc` with its next instruction at
`nextPc`, whose bytes start at offset `off` of `bytes`. A direct call or jump (`.rel`) or a
conditional jump whose target the layout's labels (`lookupLabel`) do not resolve must reach, from
`nextPc`, the address that `extTarget` gives its labels that `allowExt` leaves external (plus the
target's constant addend), and that address must be below `2 ^ 63`. A RIP-relative `lea` whose
displacement names such a label must compute, from `nextPc`, that address (plus the addend), below
`2 ^ 63`, unless every unresolved label it names is an assembler local (`.L…`, which `.symtab`
never holds: such a `lea` is not checked here). Every other instruction passes: `matchX64Program`
checks a resolved target or displacement exactly. -/
def x64InstrExtEdgeCheck (bytes : ByteArray) (off pc nextPc : Nat)
    (lookupLabel extTarget : Label → Option Nat) (allowExt : Label → Bool) (expected : Instr) :
    Except String Unit := do
  let lookupExt (l : Label) : Option Nat :=
    (lookupLabel l).orElse fun _ => if allowExt l then extTarget l else none
  match expected with
  | .regular _ _ (.call (.rel t)) | .regular _ _ (.jmp (.rel t)) =>
    let inner := x64RelInner t
    if (evalX64Const pc nextPc lookupLabel inner).isSome then return
    let (decoded, _) ← decodeX64Instr bytes off pc
    let target ← match decoded with
      | .regular _ _ (.call (.rel (.int64 v))) | .regular _ _ (.jmp (.rel (.int64 v))) => pure v
      | _ => throw s!"the external call or jump at {hexNat pc} does not decode to a direct one"
    let some v := evalX64Const pc nextPc lookupExt inner
      | throw s!"the external target of the call or jump at {hexNat pc} names a label that .symtab \
          does not define at one address"
    if v != target then
      throw s!"the call or jump at {hexNat pc} reaches {hexNat target.toBitVec.toNat}, but its \
        external target is at {hexNat v.toBitVec.toNat}"
    if v.toBitVec.toNat ≥ 2 ^ 63 then
      throw s!"the external target of the call or jump at {hexNat pc} is not below 2^63"
  | .regular _ _ (.jcc _ l) =>
    if (lookupLabel l).isSome then return
    let (decoded, _) ← decodeX64Instr bytes off pc
    let .regular _ _ (.jcc _ hex) := decoded
      | throw s!"the external conditional jump at {hexNat pc} does not decode to one"
    let some a := lookupExt l
      | throw s!"the conditional jump at {hexNat pc} names `{l}`, which .symtab does not define at \
          one address"
    if hexNat a != hex then
      throw s!"the conditional jump at {hexNat pc} reaches {hex}, but `{l}` is at {hexNat a}"
    if a ≥ 2 ^ 63 then
      throw s!"`{l}`, the target of the conditional jump at {hexNat pc}, is not below 2^63"
  | .regular _ _ (.lea _ a) =>
    if a.base != some .rip || (evalX64Const pc nextPc lookupLabel a.disp).isSome then return
    if (x64ConstLabels a.disp).all fun l => (lookupLabel l).isSome || l.startsWith ".L" then return
    let (decoded, _) ← decodeX64Instr bytes off pc
    let .regular _ _ (.lea _ a2) := decoded
      | throw s!"the external lea at {hexNat pc} does not decode to a lea"
    let .int64 d := a2.disp
      | throw s!"the external lea at {hexNat pc} does not decode to a displacement"
    if a2.base != some .rip then
      throw s!"the external lea at {hexNat pc} does not decode to a RIP-relative one"
    let some v := evalX64Const pc nextPc lookupExt a.disp
      | throw s!"the external lea at {hexNat pc} names a label that .symtab does not define at one \
          address"
    let ea := (Int64.ofNat nextPc + d).toBitVec.toNat
    if v != d then
      throw s!"the lea at {hexNat pc} computes {hexNat ea}, but its external operand is at \
        {hexNat (Int64.ofNat nextPc + v).toBitVec.toNat}"
    if ea ≥ 2 ^ 63 then
      throw s!"the external operand of the lea at {hexNat pc} is not below 2^63"
  | _ => pure ()

/-- Check the external edges (`x64InstrExtEdgeCheck`) of the function `prog` at `vaddr`, whose bytes
are `bytes` and whose directives take the sizes `szs` (`matchX64Program`'s). -/
def x64FuncExtEdgesCheck (bytes : ByteArray) (vaddr : Nat) (prog : Program) (szs : List Nat)
    (lookupLabel extTarget : Label → Option Nat) (allowExt : Label → Bool) : Except String Unit :=
  let rec go (off : Nat) : Program → List Nat → Except String Unit
    | [], _ => pure ()
    | .label _ :: ds, szs => go off ds szs
    | .align _ _ :: ds, s :: szs => go (off + s) ds szs
    | .instr e :: ds, s :: szs => do
      -- Half of a relaxed thread-local pair: no edge in the bytes (`x64RelaxedTlsSize?`).
      if (x64RelaxedTlsSize? bytes off e ds).isNone then
        x64InstrExtEdgeCheck bytes off (vaddr + off) (vaddr + off + s) lookupLabel extTarget allowExt e
      go (off + s) ds szs
    | _, _ => throw s!"the sizes of the function at {hexNat vaddr} do not follow its directives"
  go 0 prog szs

/-- Check every external edge of the code of `spec` (`x64FuncExtEdgesCheck`) placed by `lay` in the
ELF `elf`, against the symbols that `.symtab` defines (`File.definedSymAddr?`). -/
def x64ExtEdgesCheck (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) : Except String Unit := do
  let labels := lay.labelTable spec ++ (← x64PltTable spec elf)
  let lookupLabel (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  for (((name, prog), vaddr), szs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let some slice := elf.vaddrToSlice vaddr (szs.foldl (· + ·) 0)
      | throw s!"code section `{name}` at {hexNat vaddr} not in any PT_LOAD segment"
    match x64FuncExtEdgesCheck slice vaddr prog szs lookupLabel elf.definedSymAddr? spec.allowExt with
    | .ok () => pure ()
    | .error e => throw s!"`{name}`: {e}"

/-- Whether every external edge of the code of `spec` placed by `lay` in the ELF `elfBytes` reaches
its label's address (`x64ExtEdgesCheck`, `x64ExtTargets`). -/
def x64ExtEdgesOk (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Bool :=
  match NativeRustc.Binary.Elf64.parse elfBytes >>= fun elf => x64ExtEdgesCheck spec elf lay with
  | .ok () => true
  | .error _ => false

/-- The GOT slot that the dynamic loader fills with the address of `sym` in the ELF `elfBytes`
(`File.loaderSlotCheck`), in the coordinates of the layout's addresses; `none` when the file does
not parse or the check fails. -/
def x64LoaderSlot (elfBytes : ByteArray) (sym : Label) : Option Nat :=
  match NativeRustc.Binary.Elf64.parse elfBytes >>= fun elf => elf.loaderSlotCheck sym with
  | .ok slot => some slot
  | .error _ => none

/-- Check the GOT slots of `spec.extGotSyms` in the ELF `elf` against `lay`. With an empty list it
checks nothing. Otherwise every GOT slot of the layout must be of a symbol of `spec.gotSyms` or of
`spec.extGotSyms`, and the layout's slot of each symbol of `spec.extGotSyms` must be the one that
the loader fills (`File.loaderSlotCheck`). -/
def x64GotEvidenceCheck (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) : Except String Unit := do
  if spec.extGotSyms.isEmpty then return
  for (sym, slot) in lay.gotAddrs do
    if !(spec.gotSyms.contains sym || spec.extGotSyms.contains sym) then
      throw s!"GOT slot {hexNat slot} of `{sym}` is of no symbol of gotSyms or extGotSyms"
  for sym in spec.extGotSyms do
    let some slot := lay.lookupGot sym
      | throw s!"missing GOT slot address for `{sym}`"
    let loaded ← elf.loaderSlotCheck sym
    if slot != loaded then
      throw s!"the layout puts the GOT slot of `{sym}` at {hexNat slot}, but the loader fills {hexNat loaded}"

/-- Whether the GOT slots of `spec.extGotSyms` in the ELF `elfBytes` pass `x64GotEvidenceCheck`. -/
def x64GotEvidenceOk (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Bool :=
  match NativeRustc.Binary.Elf64.parse elfBytes >>= fun elf => x64GotEvidenceCheck spec elf lay with
  | .ok () => true
  | .error _ => false

/-- Check the ELF header's machine, the `PT_LOAD` segments, a non-executable stack, and that no
symbol of `spec.hiddenSyms` is exported. -/
def x64HeaderCheck (spec : X64ElfSpec) (elf : File) : Except String Unit := do
  if elf.ehdr.eMachine != EM_X86_64 then
    throw s!"expected EM_X86_64 (0x3E), got {hexNat elf.ehdr.eMachine.toNat}"
  if !elf.loadSegmentsDisjoint then
    throw "PT_LOAD segments are overlapping or out of bounds"
  if !elf.hasNonExecStack then
    throw "PT_GNU_STACK requests executable stack"
  for sym in spec.hiddenSyms do
    if !elf.notExportedInDynsym sym then
      throw s!"symbol `{sym}` is exported in .dynsym"

/-- Check the code function `name` with program `prog` at `vaddr`: aligned, in a `PF_X && !PF_W`
segment, untouched by dynamic relocations, and its bytes decoded and matched to `prog`
(`matchX64Program`, under the labels `lookupLabel`) with exactly the instruction sizes
`expectedSzs`. -/
def x64CodeSecCheck (spec : X64ElfSpec) (elf : File) (lookupLabel : Label → Option Nat)
    (name : String) (prog : Program) (vaddr : Nat) (expectedSzs : List Nat) : Except String Unit := do
  let totalSize := expectedSzs.foldl (· + ·) 0
  if vaddr % functionAlign != 0 then
    throw s!"code section `{name}` at {hexNat vaddr} is not {functionAlign}-byte aligned"
  if !elf.isExecNonWritable vaddr totalSize then
    throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) is not PF_X && !PF_W"
  if !elf.noRelasInRange vaddr totalSize then
    throw s!"dynamic relocation overlaps verified code section `{name}` at {hexNat vaddr}"
  let some slice := elf.vaddrToSlice vaddr totalSize
    | throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) not in any PT_LOAD segment"
  let decodedSzs ← matchX64Program slice vaddr prog lookupLabel spec.allowExt
  if decodedSzs != expectedSzs then
    throw s!"instruction-size mismatch in `{name}` at {hexNat vaddr}"

/-- Check each code function of `spec` at its address in `lay`, with its instruction sizes in `lay`
(`x64CodeSecCheck`). -/
def x64CodeSecsCheck (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout)
    (lookupLabel : Label → Option Nat) : Except String Unit := do
  for (((name, prog), vaddr), expectedSzs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    x64CodeSecCheck spec elf lookupLabel name prog vaddr expectedSzs

/-! ## The statics' words that name a symbol outside the checked sections -/

/-- The address of `w.target` in the ELF `elf`: `.symtab` has one entry of that name, and it is defined in a section,
has the type `w.symType` (not `STT_TLS`) and lies in a `PT_LOAD` with the flags `w.segFlags`. -/
def x64StaticExtTarget (elf : File) (w : X64StaticExtWord) : Except String Nat :=
  match elf.symtab.filter (·.nameBytes == w.target.toUTF8.data.toList) with
  | [s] =>
    if s.shndx == SHN_UNDEF || !decide (s.shndx < SHN_LORESERVE) then
      .error s!"`{w.target}` is not defined in a section of .symtab"
    else if s.info &&& 0xF != w.symType || w.symType == STT_TLS then
      .error s!"`{w.target}` has the symbol type {s.info &&& 0xF} in .symtab, not {w.symType}"
    else if elf.vaddrFlags s.value (max s.size 1) != some w.segFlags then
      .error s!"`{w.target}` at {hexNat s.value} is not in a PT_LOAD segment with the flags {w.segFlags}"
    else .ok s.value
  | ss => .error s!"`{w.target}` has {ss.length} entries in .symtab, not one"

/-- The address that the word at `offset` of the static `static` must hold for the symbol `target`, if
`spec.staticExtWords` has that word. -/
def x64StaticExtAddr (spec : X64ElfSpec) (elf : File) (static : Label) (offset : Nat) (target : Label) : Option Nat :=
  (spec.staticExtWords.find? fun w => w.static == static && w.offset == offset && w.target == target).bind fun w =>
    (x64StaticExtTarget elf w).toOption

/-- Check ELF bytes, segment permissions, decoded x86-64 instructions, `.rodata` bytes, and GOT slots. -/
def verifyX64ElfBytes (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) :
    Except String Unit := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  x64HeaderCheck spec elf
  let labels := lay.labelTable spec ++ (← x64PltTable spec elf)
  let lookupLabel (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  x64CodeSecsCheck spec elf lay lookupLabel
  if spec.checkExtTargets then
    x64ExtEdgesCheck spec elf lay
  for ((lbl, expectedBytes), vaddr) in spec.rodataSecs.zip lay.rodataAddrs do
    if !elf.isReadOnly vaddr expectedBytes.length then
      throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) is not PF_R && !PF_W"
    if !elf.noRelasInRange vaddr expectedBytes.length then
      throw s!"dynamic relocation overlaps verified rodata section `{lbl}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr expectedBytes.length
      | throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) not in any PT_LOAD segment"
    if slice.data.toList != expectedBytes then
      throw s!"rodata byte mismatch for `{lbl}` at {hexNat vaddr}"
  for ((lbl, items), vaddr) in spec.relroSecs.zip lay.relroAddrs do
    let size := (items.map RelroItem.size).sum
    let some flags := elf.vaddrFlags vaddr size
      | throw s!"relocated table `{lbl}` at {hexNat vaddr} ({size} B) not in any PT_LOAD segment"
    if (flags &&& PF_R) == 0 || (flags &&& PF_X) != 0 then
      throw s!"relocated table `{lbl}` at {hexNat vaddr} is not PF_R && !PF_X"
    if (flags &&& PF_W) != 0 then
      if elf.runsWithoutLoader then
        throw s!"relocated table `{lbl}` of an executable without PT_INTERP is in a writable PT_LOAD segment"
      if !elf.inRelro vaddr size then
        throw s!"writable relocated table `{lbl}` at {hexNat vaddr} is not covered by PT_GNU_RELRO"
      if elf.lazyBindWords.any fun w => !decide (w + 8 ≤ vaddr ∨ vaddr + size ≤ w) then
        throw s!"relocated table `{lbl}` at {hexNat vaddr} overlaps a word that lazy binding writes"
    let mut off := vaddr
    for item in items do
      match item with
      | .bytes bs =>
        if !elf.noRelasInRange off bs.length then
          throw s!"dynamic relocation overlaps the bytes of relocated table `{lbl}` at {hexNat off}"
        let some slice := elf.vaddrToSlice off bs.length
          | throw s!"failed to read relocated table `{lbl}` at {hexNat off}"
        if slice.data.toList != bs then
          throw s!"byte mismatch in relocated table `{lbl}` at {hexNat off}"
      | .sym sym =>
        let resolved ← elf.resolveGotSlot off
        match lookupLabel sym with
        | some target =>
          if resolved != target then
            throw s!"word {hexNat off} of relocated table `{lbl}` resolves to {hexNat resolved}, expected `{sym}` at {hexNat target}"
        | none =>
          if !spec.allowExt sym then
            throw s!"word {hexNat off} of relocated table `{lbl}` names `{sym}`, neither placed nor allowed external"
          if let some target := elf.definedSymAddr? sym then
            if resolved != target then
              throw s!"word {hexNat off} of relocated table `{lbl}` resolves to {hexNat resolved}, but .symtab has the \
                external `{sym}` at {hexNat target}"
      | .rel32 sym =>
        let some target := lookupLabel sym
          | throw s!"word {hexNat off} of relocated table `{lbl}` names `{sym}`, which is not placed"
        if !elf.noRelasInRange off 4 then
          throw s!"dynamic relocation overlaps word {hexNat off} of relocated table `{lbl}`"
        let some slice := elf.vaddrToSlice off 4
          | throw s!"failed to read relocated table `{lbl}` at {hexNat off}"
        if slice.data.toList != le32Bytes (BitVec.ofInt 32 ((target : Int) - vaddr)) then
          throw s!"word {hexNat off} of relocated table `{lbl}` is not `{sym}` at {hexNat target} minus the table at {hexNat vaddr}"
      off := off + item.size
  for ((lbl, items), vaddr) in spec.dataSecs.zip lay.dataAddrs do
    let size := (items.map RelroItem.size).sum
    let some (flags, loaded) := loadedBytes elf vaddr size
      | throw s!"static `{lbl}` at {hexNat vaddr} ({size} B) not in any PT_LOAD segment's memory image"
    if (flags &&& PF_R) == 0 || (flags &&& PF_W) == 0 || (flags &&& PF_X) != 0 then
      throw s!"static `{lbl}` at {hexNat vaddr} is not PF_R && PF_W && !PF_X"
    if elf.phdrs.any fun p => (p.pType == PT_GNU_RELRO || p.pType == PT_DYNAMIC) &&
        !decide (p.pVaddr + p.pMemsz ≤ vaddr ∨ vaddr + size ≤ p.pVaddr) then
      throw s!"static `{lbl}` at {hexNat vaddr} overlaps PT_GNU_RELRO or PT_DYNAMIC"
    if elf.lazyBindWords.any fun w => !decide (w + 8 ≤ vaddr ∨ vaddr + size ≤ w) then
      throw s!"static `{lbl}` at {hexNat vaddr} overlaps a word that lazy binding writes"
    let mut off := vaddr
    for item in items do
      let held := (loaded.drop (off - vaddr)).take item.size
      match item with
      | .bytes bs =>
        if !elf.noRelasInRange off bs.length then
          throw s!"dynamic relocation overlaps the bytes of static `{lbl}` at {hexNat off}"
        if held != bs then
          throw s!"byte mismatch in static `{lbl}` at {hexNat off}"
      | .sym sym =>
        let some target := lookupLabel sym <|> x64StaticExtAddr spec elf lbl (off - vaddr) sym
          | throw s!"word {hexNat off} of static `{lbl}` names `{sym}`, neither placed nor its word in `staticExtWords`"
        match elf.relas.filter (elf.relaTouches off 8) with
        | [r] =>
          if elf.runsWithoutLoader then
            throw s!"relocation at word {hexNat off} of static `{lbl}` of an executable without PT_INTERP"
          let resolved ← validateRelativeRela off r
          if resolved != target then
            throw s!"word {hexNat off} of static `{lbl}` resolves to {hexNat resolved}, expected `{sym}` at {hexNat target}"
        | [] =>
          if elf.ehdr.eType == ET_DYN || held != (List.range 8).map fun i => (target / 256 ^ i % 256).toUInt8 then
            throw s!"word {hexNat off} of static `{lbl}` is not `{sym}` at {hexNat target}"
        | _ => throw s!"multiple relocations touching word {hexNat off} of static `{lbl}`"
      | .rel32 sym =>
        let some target := lookupLabel sym
          | throw s!"word {hexNat off} of static `{lbl}` names `{sym}`, which is not placed"
        if !elf.noRelasInRange off 4 then
          throw s!"dynamic relocation overlaps word {hexNat off} of static `{lbl}`"
        if held != le32Bytes (BitVec.ofInt 32 ((target : Int) - vaddr)) then
          throw s!"word {hexNat off} of static `{lbl}` is not `{sym}` at {hexNat target} minus the static at {hexNat vaddr}"
      off := off + item.size
  for sym in spec.gotSyms do
    let some slotVaddr := lay.lookupGot sym
      | throw s!"missing GOT slot address for `{sym}`"
    let some targetVaddr := lookupLabel sym
      | throw s!"missing target label address for GOT symbol `{sym}`"
    let resolved ← elf.resolveGotSlot slotVaddr
    if resolved != targetVaddr then
      throw s!"GOT slot {hexNat slotVaddr} for `{sym}` resolves to {hexNat resolved}, expected {hexNat targetVaddr}"
  x64GotEvidenceCheck spec elf lay

/-- **The thread-local layout check.** With `spec.tlsSyms` empty, the layout has no `@DTPOFF` window.
Otherwise its windows are exactly `x64DtpoffWindows` of the ELF: one supported TLS segment
(`x64TlsSupported`) and each thread-local's label at its thread-pointer offset modulo `2 ^ 64`. The
code check then compares each `S@DTPOFF+a` displacement with the window plus `a` (the decoder's
sign-extended `disp32`, `x64ConstIsExternal` letting no `@DTPOFF` label through). -/
def x64TlsLayoutCheck (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) :
    Except String Unit :=
  if spec.tlsSyms.isEmpty then
    if lay.dtpoffAddrs.isEmpty then .ok () else .error "TLS: @DTPOFF windows without tlsSyms"
  else
    match x64DtpoffWindows elfBytes spec.tlsSyms with
    | .error e => .error e
    | .ok ws => if lay.dtpoffAddrs == ws then .ok () else .error "TLS: the layout's @DTPOFF windows are not the ELF's"

/-! ## The read-only tables' check

`x64RodataCheck` runs on every layout, table by table and pair by pair (no merged interval). With
`spec.rodataAlign` at its default and `spec.rodataStrict` false it accepts what `structuralOk` and
`verifyX64ElfBytes` accept already: their bytes, permissions and relocations are checked there too, and
tables whose sections do not overlap agree vacuously. -/

/-- The `n` bytes from `a` and the `n'` bytes from `a'` share no byte. -/
def x64RangesApart (a n a' n' : Nat) : Bool := decide (a + n ≤ a' ∨ a' + n' ≤ a)

/-- The table `bs` at `a` and the table `bs'` at `a'` hold the same bytes on every address both
cover. -/
def x64BytesAgree (a : Nat) (bs : List UInt8) (a' : Nat) (bs' : List UInt8) : Bool :=
  let lo := max a a'
  let hi := min (a + bs.length) (a' + bs'.length)
  (bs.drop (lo - a)).take (hi - lo) == (bs'.drop (lo - a')).take (hi - lo)

/-- The ELF maps the bytes `bs` at `a`. -/
def x64SliceIs (elf : File) (a : Nat) (bs : List UInt8) : Bool :=
  match elf.vaddrToSlice a bs.length with
  | some s => s.data.toList == bs
  | none => false

/-- The `n` bytes from `a` are in a `PF_R`, not `PF_W` segment, and not `PF_X` if `noExec`. -/
def x64FlagsRo (elf : File) (a n : Nat) (noExec : Bool) : Bool :=
  match elf.vaddrFlags a n with
  | some f => (f &&& PF_R) != 0 && (f &&& PF_W) == 0 && (!noExec || (f &&& PF_X) == 0)
  | none => false

/-- The program headers no read-only table may touch in a strict spec: the TLS template (`PT_TLS`),
the range made read-only after relocation (`PT_GNU_RELRO`), the dynamic section (`PT_DYNAMIC`) and
every writable `PT_LOAD` segment. -/
def x64RoForbidden (p : Phdr) : Bool :=
  p.pType == PT_TLS || p.pType == PT_GNU_RELRO || p.pType == PT_DYNAMIC ||
    (p.pType == PT_LOAD && (p.pFlags &&& PF_W) != 0)

/-- Every byte of the `n` bytes from `a` lies in a section of `secs`. -/
def x64Tiled (secs : List (FlatSec Instr ConstExpr)) (a n : Nat) : Bool :=
  (List.range n).all fun i => secs.any fun s => decide (s.vaddr ≤ a + i ∧ a + i < s.vaddr + s.byteLen)

/-- The checks of the table `bs` labelled `l` at `a`, against the ELF `elf`, all the tables `ts` and
the tables' sections `secs`: its alignment `spec.rodataAlign l` positive, a divisor of 4096 (the page,
so a page-aligned load bias keeps it) and of `a`; its own bytes at its own address; no dynamic
relocation over them; the segment `PF_R` and not `PF_W`; no wrap; the same bytes as every table of
`ts` on every address both cover. With `spec.rodataStrict`: the segment not `PF_X`, and no byte shared
with a range of `x64RoForbidden`. In a folded layout: every byte in some table's section (`x64Tiled`). -/
def x64RodataTableOk (spec : X64ElfSpec) (lay : X64ElfLayout) (elf : File)
    (ts : List ((Label × List UInt8) × Nat)) (secs : List (FlatSec Instr ConstExpr))
    (l : Label) (bs : List UInt8) (a : Nat) : Bool :=
  decide (0 < spec.rodataAlign l) && 4096 % spec.rodataAlign l == 0 && a % spec.rodataAlign l == 0 &&
  x64SliceIs elf a bs && elf.noRelasInRange a bs.length &&
  x64FlagsRo elf a bs.length spec.rodataStrict &&
  decide (a + bs.length < 2 ^ 64) &&
  ts.all (fun t => x64BytesAgree a bs t.2 t.1.2) &&
  (!spec.rodataStrict ||
    elf.phdrs.all (fun p => !x64RoForbidden p || x64RangesApart a bs.length p.pVaddr p.pMemsz)) &&
  (!lay.rodataFold || x64Tiled secs a bs.length)

/-- **The check of the read-only tables**: each table of `spec.rodataSecs` at its address in `lay`
passes `x64RodataTableOk`. -/
def x64RodataOk (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) : Bool :=
  let ts := spec.rodataSecs.zip lay.rodataAddrs
  let secs := lay.rodataSections spec
  ts.all fun t => x64RodataTableOk spec lay elf ts secs t.1.1 t.1.2 t.2

/-- `x64RodataOk`; the error names the first table that fails and why. -/
def x64RodataCheck (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) :
    Except String Unit :=
  match NativeRustc.Binary.Elf64.parse elfBytes with
  | .error e => .error e
  | .ok elf =>
    if x64RodataOk spec elf lay then .ok () else
    let ts := spec.rodataSecs.zip lay.rodataAddrs
    let secs := lay.rodataSections spec
    match ts.find? (fun t => !x64RodataTableOk spec lay elf ts secs t.1.1 t.1.2 t.2) with
    | some ((l, bs), a) =>
      let al := spec.rodataAlign l
      let why :=
        if !(decide (0 < al) && 4096 % al == 0) then s!"its alignment {al} does not divide 4096"
        else if a % al != 0 then s!"its address is not {al}-byte aligned"
        else if !x64SliceIs elf a bs then "its bytes are not at its address"
        else if !elf.noRelasInRange a bs.length then "a dynamic relocation overlaps it"
        else if !x64FlagsRo elf a bs.length spec.rodataStrict then
          (if spec.rodataStrict then "it is not in a PF_R && !PF_W && !PF_X segment"
           else "it is not in a PF_R && !PF_W segment")
        else if !decide (a + bs.length < 2 ^ 64) then "it wraps"
        else if let some ((l', _), a') := ts.find? (fun t => !x64BytesAgree a bs t.2 t.1.2) then
          s!"its bytes differ from `{l'}` at {hexNat a'} where both cover"
        else if let some p := elf.phdrs.find? (fun p =>
            spec.rodataStrict && x64RoForbidden p && !x64RangesApart a bs.length p.pVaddr p.pMemsz) then
          s!"it overlaps the program header of type {hexNat p.pType.toNat} at {hexNat p.pVaddr}"
        else "a byte is in no table's section"
      .error s!"rodata table `{l}` at {hexNat a} ({bs.length} B): {why}"
    | none => .error "rodata check failed"

/-! ## The relocated tables' place -/

/-- The relocated table `l` of `n` bytes at `a`: not at the address `0`, at its label's alignment
`spec.rodataAlign l` (positive, a divisor of 4096), not wrapping. Why a divisor of 4096: `a` is a link-time address, and
the loader adds one bias, a multiple of the page size 4096. An alignment that divides 4096 divides the bias too, so
the loaded table has it as well; with any other alignment the check of `a` would say nothing of the loaded table. -/
def x64RelroPlaceTableOk (spec : X64ElfSpec) (l : Label) (n a : Nat) : Bool :=
  decide (0 < a) && decide (0 < spec.rodataAlign l) && 4096 % spec.rodataAlign l == 0 &&
    a % spec.rodataAlign l == 0 && decide (a + n < 2 ^ 64)

/-- **The check of the relocated tables' place**: each table of `spec.relroSecs` at its address in `lay` passes
`x64RelroPlaceTableOk`; the error names the first that fails. A check of the layout alone: `verifyX64ElfBytes`
compares each table's items with the bytes at that address. -/
def x64RelroPlaceCheck (spec : X64ElfSpec) (lay : X64ElfLayout) : Except String Unit :=
  match (spec.relroSecs.zip lay.relroAddrs).find? fun t =>
      !x64RelroPlaceTableOk spec t.1.1 (t.1.2.map RelroItem.size).sum t.2 with
  | none => .ok ()
  | some ((l, _), a) => .error s!"relocated table `{l}` at {hexNat a}: at the address 0, not \
      {spec.rodataAlign l}-byte aligned (a divisor of 4096), or it wraps"

/-! ## Relative words within `2 ^ 31` -/

/-- The sections a relative word of `spec.relroSecs` names or lies in, each as its name, its address in `lay` and its
size: the code functions, the read-only tables, the relocated tables. -/
def x64Low31Sections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (String × Nat × Nat) :=
  (List.range spec.codeFns.length).map (fun i =>
    let f := spec.codeFns.getD i ("", [])
    (f.1, lay.codeAddrs.getD i 0, (lay.instrSizes.getD i []).foldl (· + ·) 0)) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun t => (t.1.1, t.2, t.1.2.length)) ++
  (spec.relroSecs.zip lay.relroAddrs).map fun t => (t.1.1, t.2, (t.1.2.map RelroItem.size).sum)

/-- A relocated table of `spec` holds a relative word. -/
def x64HasRel32 (spec : X64ElfSpec) : Bool :=
  spec.relroSecs.any fun t => t.2.any fun | .rel32 _ => true | _ => false

/-- **The check of the relative words' range**: where a table of `spec.relroSecs` holds a relative word, each section
of `x64Low31Sections` ends below the link-time address `2 ^ 31`; the error names the first that does not. A relative
word is the low 32 bits of an offset, which the code reads back sign-extended (`movslq`): between two addresses below
`2 ^ 31` that is the whole offset, and the loader's one bias does not change it. `verifyX64ElfBytes` compares the 32
bits alone. -/
def x64Low31Check (spec : X64ElfSpec) (lay : X64ElfLayout) : Except String Unit :=
  if !x64HasRel32 spec then .ok () else
  match (x64Low31Sections spec lay).find? fun t => !decide (t.2.1 + t.2.2 < 2 ^ 31) with
  | none => .ok ()
  | some (n, a, sz) => .error s!"section `{n}` at {hexNat a} ({sz} B): it must end below 2^31, for the relative words"

/-! ## The statics' alignment -/

/-- **The check of the statics' addresses**: each static of `spec.dataSecs` at its address in `lay` is off the address
`0` (a Rust reference to it is not null) and at a multiple of `spec.dataAlign` of its label, a positive divisor of 4096
(as in `x64RelroPlaceTableOk`); the error names the first that is not. -/
def x64DataAlignCheck (spec : X64ElfSpec) (lay : X64ElfLayout) : Except String Unit :=
  match (spec.dataSecs.zip lay.dataAddrs).find? fun t =>
      !(decide (0 < t.2) && decide (0 < spec.dataAlign t.1.1) && 4096 % spec.dataAlign t.1.1 == 0 &&
        t.2 % spec.dataAlign t.1.1 == 0) with
  | none => .ok ()
  | some ((l, _), a) => .error s!"static `{l}` at {hexNat a}: at the address 0, or not {spec.dataAlign l}-byte \
      aligned (a divisor of 4096)"

/-! ## The statics' words that name a symbol outside the checked sections: the check -/

/-- The word that the 8 bytes at `v` hold when the program starts. With a dynamic loader:
the value of the one `R_X86_64_RELATIVE` relocation there, or, in an `ET_EXEC` with none, the bytes of the file. Without
one (`File.runsWithoutLoader`) nothing applies a relocation: only the bytes of an `ET_EXEC`. -/
def x64StaticWord (elf : File) (v : Nat) : Except String Nat :=
  match elf.relas.filter (elf.relaTouches v 8) with
  | [r] =>
    if elf.runsWithoutLoader then .error s!"a relocation at {hexNat v} of an executable without PT_INTERP"
    else validateRelativeRela v r
  | [] =>
    if elf.ehdr.eType == ET_DYN then .error s!"no relocation at {hexNat v} of an ET_DYN"
    else match (elf.vaddrToSlice v 8).bind (readU64LE · 0) with
      | some x => .ok x.toNat
      | none => .error s!"no 8 bytes of the file at {hexNat v}"
  | _ => .error s!"several relocations at {hexNat v}"

/-- The item at the byte offset `n` of `items`. -/
def x64ItemAt : List RelroItem → Nat → Option RelroItem
  | [], _ => none
  | i :: _, 0 => some i
  | i :: is, n => if n < i.size then none else x64ItemAt is (n - i.size)

/-- The check of one word `w` of `spec.staticExtWords`: the static is checked and names `w.target` at `w.offset`, no
checked section defines `w.target`, and the word holds the target's address. -/
def x64StaticExtWordCheck (spec : X64ElfSpec) (elf : File) (lay : X64ElfLayout) (w : X64StaticExtWord) :
    Except String Unit :=
  match (spec.dataSecs.zip lay.dataAddrs).find? (·.1.1 == w.static) with
  | none => .error s!"`{w.static}` of `staticExtWords` is no checked static"
  | some ((_, items), a) =>
    if x64ItemAt items w.offset != some (.sym w.target) then
      .error s!"static `{w.static}` does not name `{w.target}` at its offset {w.offset}"
    else if (lay.labelTable spec).any (·.1 == w.target) then
      .error s!"`{w.target}` of `staticExtWords` is placed by a checked section"
    else match x64StaticExtTarget elf w, x64StaticWord elf (a + w.offset) with
      | .ok t, .ok v =>
        if v == t then .ok ()
        else .error s!"word {w.offset} of static `{w.static}` holds {hexNat v}, not `{w.target}` at {hexNat t}"
      | .error e, _ => .error s!"word {w.offset} of static `{w.static}`: {e}"
      | _, .error e => .error s!"word {w.offset} of static `{w.static}`: {e}"

/-- **The check of `spec.staticExtWords`**, each word by `x64StaticExtWordCheck`; the error is the first that fails. -/
def x64StaticExtCheck (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Except String Unit :=
  if spec.staticExtWords.isEmpty then .ok () else
  match NativeRustc.Binary.Elf64.parse elfBytes with
  | .error e => .error e
  | .ok elf =>
    match spec.staticExtWords.findSome? fun w =>
        match x64StaticExtWordCheck spec elf lay w with
        | .ok _ => none
        | .error e => some e with
    | none => .ok ()
    | some e => .error e

/-! ## The image's first byte -/

/-- **The link-time address `v` is in the image**: a `PT_LOAD` of the file covers it. -/
def x64InImage (elfBytes : ByteArray) (v : Nat) : Prop :=
  ∃ elf, NativeRustc.Binary.Elf64.parse elfBytes = .ok elf ∧
    ∃ p ∈ elf.phdrs, p.pType = PT_LOAD ∧ p.pVaddr ≤ v ∧ v < p.pVaddr + p.pMemsz

/-- The first `PT_LOAD` maps the file from its offset `0`, at the address `0`, the ELF header's 64 bytes at least. -/
def x64HeaderAtZero (elf : File) : Bool :=
  match elf.phdrs.find? (·.pType == PT_LOAD) with
  | some p => p.pOffset == 0 && p.pVaddr == 0 && decide (64 ≤ p.pFilesz) && decide (p.pFilesz ≤ p.pMemsz)
  | none => false

/-- With `spec.headerAtZero`, the check `x64HeaderAtZero` of the ELF `elfBytes`; without it, nothing. -/
def x64ImageBaseCheck (spec : X64ElfSpec) (elfBytes : ByteArray) : Except String Unit :=
  if !spec.headerAtZero then .ok () else
  match NativeRustc.Binary.Elf64.parse elfBytes with
  | .error e => .error e
  | .ok elf =>
    if x64HeaderAtZero elf then .ok ()
    else .error "the first PT_LOAD does not map the file's ELF header at the address 0"

/-- Complete pure validator for a linked x86-64 ELF binary against `spec` and `lay`. -/
def verifyX64Elf (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Except String Unit :=
  if !lay.structuralOk spec then
    .error "x86-64 ELF section bounds or label uniqueness check failed"
  else do
    x64TlsLayoutCheck spec elfBytes lay
    x64RodataCheck spec elfBytes lay
    x64RelroPlaceCheck spec lay
    x64ImageBaseCheck spec elfBytes
    x64DataAlignCheck spec lay
    x64StaticExtCheck spec elfBytes lay
    x64Low31Check spec lay
    verifyX64ElfBytes spec elfBytes lay

/-- Extract a single `(label, addend)` from an x86-64 `ConstExpr` if present. -/
def extractX64LabelAddend : ConstExpr → Option (Label × Int)
  | .label l => some (l, 0)
  | .add (.label l) (.int64 c) => some (l, c.toInt)
  | .sub (.label l) (.int64 c) => some (l, -c.toInt)
  | .sub e .after_current_instruction => extractX64LabelAddend e
  | _ => none

/-- Extract any RIP-relative `.rodata` label reference from a matched `(expected, decoded)` `AddrExpr` pair. -/
def extractRipAddrRef (nextPc : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a2.disp with
  | some .rip, some .rip, .int64 disp =>
    match extractX64LabelAddend a1.disp with
    | some (lbl, addend) =>
      let absAddr := (Int64.ofNat nextPc + disp).toBitVec.toNat
      some (lbl, ((absAddr : Int) - addend).toNat)
    | none => none
  | _, _, _ => none

/-- The symbol of a GOT slot's label `sym@GOTPCREL` (`gotLabel`). -/
def gotSymOf? (l : Label) : Option Label :=
  match l.splitOn "@GOTPCREL" with
  | [sym, ""] => some sym
  | _ => none

/-- Extract any GOT slot reference `sym@GOTPCREL(%rip)` from a matched `(expected, decoded)`
`AddrExpr` pair, as the symbol and the slot's address. -/
def extractGotAddrRef (nextPc : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a1.disp, a2.disp with
  | some .rip, some .rip, .sub (.label lbl) .after_current_instruction, .int64 disp
  | some .rip, some .rip, .label lbl, .int64 disp =>
    (gotSymOf? lbl).map fun sym => (sym, (Int64.ofNat nextPc + disp).toBitVec.toNat)
  | _, _, _, _ => none

/-- Extract any RIP-relative `.rodata` or GOT reference from a matched `(RegOrMem, RegOrMem)` pair. -/
def extractRmRefs {w1 w2 : Width} (nextPc : Nat) (x1 : RegOrMem w1) (x2 : RegOrMem w2) :
    Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .mem a1, .mem a2 => (extractGotAddrRef nextPc a1 a2, extractRipAddrRef nextPc a1 a2)
  | _, _ => (none, none)

/-- Extract any RIP-relative `.rodata` or GOT reference from a matched `(Operand, Operand)` pair. -/
def extractOpRefs {w1 w2 : Width} (nextPc : Nat) (x1 : Operand w1) (x2 : Operand w2) :
    Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .regOrMem rm1, .regOrMem rm2 => extractRmRefs nextPc rm1 rm2
  | _, _ => (none, none)

/-- The memory operands of an AVX operation. -/
def avxMemOperands {w : AvxWidth} (op : AvxOperation w) : List AddrExpr :=
  ((avxMapMem (m := StateM (List AddrExpr)) (fun a => do modify (a :: ·); pure a) op).run []).2

/-- Scan one x86-64 function directly from a `PT_LOAD` segment starting at `vaddr` (without needing
`sym.size`), returning exact per-instruction byte sizes plus discovered callees, GOT slots, and
`.rodata` references. -/
def scanX64Func (elf : File) (vaddr : Nat) (prog : Program) :
    Except String (List Nat × List (String × Nat) × List (Label × Nat) × List (Label × Nat)) := do
  let some seg := elf.findLoadSegment vaddr 1
    | throw s!"x86-64 function at {hexNat vaddr} not in any PT_LOAD segment"
  let fileOff := seg.pOffset + (vaddr - seg.pVaddr)
  let maxAvail := min (seg.pVaddr + seg.pFilesz - vaddr) (elf.bytes.size - fileOff)
  let cap := min maxAvail (prog.length * 16 + 64)
  let some slice := sliceBytes elf.bytes fileOff cap
    | throw s!"failed to slice x86-64 function at {hexNat vaddr}"
  let rec go (off : Nat) (sizesRev : List Nat)
      (calls : List (String × Nat)) (gots : List (Label × Nat)) (rodatas : List (Label × Nat)) :
      Program →
      Except String (List Nat × List (String × Nat) × List (Label × Nat) × List (Label × Nat))
    | [] => pure (sizesRev.reverse, calls, gots, rodatas)
    | .label _ :: ds => go off sizesRev calls gots rodatas ds
    | .align align (some 0x90) :: ds => do
      if align == 0 then throw "zero alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      if padLen == 0 || !checkNopPadding slice off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc}"
      go (off + padLen) (padLen :: sizesRev) calls gots rodatas ds
    | .instr expected :: ds => do
      if let some len := x64RelaxedTlsSize? slice off expected ds then
        return (← go (off + len) (len :: sizesRev) calls gots rodatas ds)
      let (decoded, len) ← decodeX64Instr slice off (vaddr + off)
      if len == 0 then throw s!"zero-length decoded x86-64 instruction at {hexNat (vaddr + off)}"
      let nextPc := vaddr + off + len
      let mut calls' := calls
      let mut gots' := gots
      let mut rodatas' := rodatas
      let recordGot (g : Option (Label × Nat)) (c : List (String × Nat)) (gs : List (Label × Nat)) :
          List (String × Nat) × List (Label × Nat) :=
        match g with
        | some (tgt, slotVa) =>
          let gs' := (tgt, slotVa) :: gs
          match elf.resolveGotSlot slotVa with
          | .ok tgtVa => ((tgt, tgtVa) :: c, gs')
          | .error _ => (c, gs')
        | none => (c, gs)
      match expected, decoded with
      | .regular _ _ (.call (.rel (.sub (.label tgt) .after_current_instruction))),
        .regular _ _ (.call (.rel (.int64 addr)))
      | .regular _ _ (.call (.rel (.label tgt))),
        .regular _ _ (.call (.rel (.int64 addr))) =>
        calls' := (tgt, addr.toBitVec.toNat) :: calls'
      | .regular _ _ (.call (.mem a1)), .regular _ _ (.call (.mem a2))
      | .regular _ _ (.jmp (.mem a1)), .regular _ _ (.jmp (.mem a2)) =>
        let (c', g') := recordGot (extractGotAddrRef nextPc a1 a2) calls' gots'
        calls' := c'; gots' := g'
      | .regular _ _ (.lea _ a1), .regular _ _ (.lea _ a2) =>
        if let some r := extractRipAddrRef nextPc a1 a2 then
          rodatas' := r :: rodatas'
      | .regular _ _ (.mov o1 o2), .regular _ _ (.mov d1 d2) =>
        let (g1, r1) := extractRmRefs nextPc o1 d1
        let (g2, r2) := extractOpRefs nextPc o2 d2
        let (c1, gs1) := recordGot g1 calls' gots'
        let (c2, gs2) := recordGot g2 c1 gs1
        calls' := c2; gots' := gs2
        if let some r := r1 then rodatas' := r :: rodatas'
        if let some r := r2 then rodatas' := r :: rodatas'
      | .regular _ _ (.add o1 o2), .regular _ _ (.add d1 d2)
      | .regular _ _ (.sub o1 o2), .regular _ _ (.sub d1 d2)
      | .regular _ _ (.xor o1 o2), .regular _ _ (.xor d1 d2)
      | .regular _ _ (.or o1 o2), .regular _ _ (.or d1 d2)
      | .regular _ _ (.and o1 o2), .regular _ _ (.and d1 d2)
      | .regular _ _ (.cmp o1 o2), .regular _ _ (.cmp d1 d2) =>
        let (g1, r1) := extractRmRefs nextPc o1 d1
        let (g2, r2) := extractOpRefs nextPc o2 d2
        let (c1, gs1) := recordGot g1 calls' gots'
        let (c2, gs2) := recordGot g2 c1 gs1
        calls' := c2; gots' := gs2
        if let some r := r1 then rodatas' := r :: rodatas'
        if let some r := r2 then rodatas' := r :: rodatas'
      | .regular _ _ (.movzx _ o2), .regular _ _ (.movzx _ d2)
      | .regular _ _ (.movsx _ o2), .regular _ _ (.movsx _ d2) =>
        let (_, r2) := extractRmRefs nextPc o2 d2
        if let some r := r2 then rodatas' := r :: rodatas'
      | .avx _ _ op1, .avx _ _ op2 =>
        for (a1, a2) in (avxMemOperands op1).zip (avxMemOperands op2) do
          if let some r := extractRipAddrRef nextPc a1 a2 then rodatas' := r :: rodatas'
      | _, _ => pure ()
      go (off + len) (len :: sizesRev) calls' gots' rodatas' ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 ref scan at {hexNat (vaddr + off)}"
  go 0 [] [] [] [] prog

/-- Extract the first `n` non-label `.instr` directives from a Kraken x86-64 `Program`. -/
def firstX64Instrs (n : Nat) : Program → List Instr
  | [] => []
  | .label _ :: ds => firstX64Instrs n ds
  | .instr ins :: ds =>
    match n with
    | 0 => []
    | m + 1 => ins :: firstX64Instrs m ds
  | _ :: _ => []

/-- Optional fast multi-byte prefix filter for common x86-64 prologues during stripped-ELF scan. -/
def x64QuickPrefix (insns : List Instr) : List UInt8 :=
  match insns with
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) ::
    (.regular _ .W64 (.push (.regOrMem (.reg (.low .r15 .W64))))) :: _ => [0x55, 0x41, 0x57]
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rax .W64))))) ::
    (.regular _ .W64 (.call (.mem _))) :: _ => [0x50, 0xFF, 0x15]
  | (.regular _ .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 3)))) :: _ =>
    [0xB8, 0x03, 0x00, 0x00, 0x00]
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) :: _ => [0x55]
  | _ => []

/-- Check whether `bs` at `pos` starts with every byte of `pfx`. -/
def bytesStartsWith (bs : ByteArray) (pos : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if pos < bs.size && bs.get! pos == b then bytesStartsWith bs (pos + 1) rest else false

/-- Every copy of the x86-64 function `prog` in the executable `PT_LOAD` segments (only those
without `PF_W` unless `writable`): each address where the full function decodes and matches `prog`
(internal branch targets and GOT slots included, any target for its calls to other functions) and
whose calls agree with the already-located functions in `fnMap`. -/
def x64FuncCopies (elf : File) (prog : Program) (fnMap : List (String × Nat))
    (writable : Bool := false) : List Nat := Id.run do
  let prefix2 := firstX64Instrs 2 prog
  let quickPfx := x64QuickPrefix prefix2
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    if writable || (seg.pFlags &&& PF_W) == 0 then
      let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
      for off in [:avail] do
        let filePos := seg.pOffset + off
        if bytesStartsWith elf.bytes filePos quickPfx then
          let va := seg.pVaddr + off
          let quickOk :=
            if !quickPfx.isEmpty then true
            else
              match prefix2.head?, decodeX64Instr elf.bytes filePos va with
              | some firstIns, .ok (dec0, len0) =>
                len0 > 0 && x64InstrMatches firstIns dec0 va (va + len0) (fun _ => none) (fun _ => true)
              | _, _ => false
          if quickOk then
            match scanX64Func elf va prog with
            | .ok (szs, calls, gots, _) =>
              let totalSz := szs.foldl (· + ·) 0
              if totalSz > 0 then
                let callsOk := calls.all fun (cname, cva) =>
                  match fnMap.find? (fun p => p.1 == cname) with
                  | some (_, knownVa) => knownVa == cva
                  | none => true
                if callsOk then
                  match elf.vaddrToSlice va totalSz with
                  | some slice =>
                    let localLabels := x64ProgramLabels va prog szs ++
                      gots.map fun (sym, slot) => (gotLabel sym, slot)
                    let lookupLocal (l : Label) : Option Nat :=
                      (localLabels.find? (fun p => p.1 == l)).map (·.2)
                    match matchX64Program slice va prog lookupLocal (fun _ => true) with
                    | .ok _ => hits := va :: hits
                    | .error _ => pure ()
                  | none => pure ()
            | .error _ => pure ()
  hits.reverse

/-- Locate a unique stripped x86-64 function `prog` by scanning `PF_X && !PF_W` `PT_LOAD` segments
when `.symtab` does not contain it (`x64FuncCopies`). -/
def findX64FuncInLoads (elf : File) (prog : Program) (fnMap : List (String × Nat)) : Option Nat :=
  match x64FuncCopies elf prog fnMap with
  | [va] => some va
  | _ => none

/-- The labels that an instruction of `spec.codeFns` or a word of a table of `spec.relroSecs` or `spec.dataSecs`
names. -/
def x64NamedLabels (spec : X64ElfSpec) : Std.HashSet Label := Id.run do
  let mut s : Std.HashSet Label := {}
  for (_, prog) in spec.codeFns do
    for d in prog do
      if let .instr i := d then
        for l in i.usedLabels do s := s.insert l
  for (_, items) in spec.relroSecs ++ spec.dataSecs do
    for item in items do
      match item with
      | .sym l | .rel32 l => s := s.insert l
      | .bytes _ => pure ()
  return s

/-- The read-only tables of `spec` that nothing checked names (`x64NamedLabels`). `discoverX64ElfLayout` places these,
and no others, by their bytes (`findX64BytesInLoads`). -/
def x64UnreadTables (spec : X64ElfSpec) : List Label :=
  let named := x64NamedLabels spec
  (spec.rodataSecs.map (·.1)).filter (!named.contains ·)

/-- The one address, a multiple of `align`, at which a `PT_LOAD` segment that is neither writable nor executable holds
`bs`, for a table of `x64UnreadTables`. -/
def findX64BytesInLoads (elf : File) (bs : List UInt8) (align : Nat) : Option Nat := Id.run do
  if align == 0 then return none
  let mut hit : Option Nat := none
  for seg in elf.loadSegments do
    if (seg.pFlags &&& PF_X) == 0 && (seg.pFlags &&& PF_W) == 0 then
      let start := (align - seg.pVaddr % align) % align
      for i in [0:(seg.pFilesz + align - start - bs.length) / align] do
        let off := start + i * align
        if bytesStartsWith elf.bytes (seg.pOffset + off) bs then
          if hit.isSome then return none
          hit := some (seg.pVaddr + off)
  return hit

/-- Discover candidate virtual addresses, instruction sizes, `.rodata` addresses, and GOT slots
directly from a linked x86-64 ELF binary (using `.symtab`, `entryHints`, call-graph decoding, and
`PF_X && !PF_W` segment scanning for stripped binaries). Unverified until passed to `verifyX64Elf`. -/
def discoverX64ElfLayout (spec : X64ElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) : Except String X64ElfLayout := do
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  let mut fnMap : List (String × Nat) := entryHints
  for (name, _) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some sym := elf.findSym ("__leanvm_proved_" ++ name) <|> elf.findSym name then
        fnMap := (name, sym.value) :: fnMap
  let mut sizeMap : List (String × List Nat) := []
  let mut gotMap : List (Label × Nat) := []
  let mut roMap : List (Label × Nat) := []
  let scanKnown (fnMap0 : List (String × Nat)) (sizeMap0 : List (String × List Nat))
      (gotMap0 : List (Label × Nat)) (roMap0 : List (Label × Nat)) :
      Except String (List (String × Nat) × List (String × List Nat) × List (Label × Nat) × List (Label × Nat)) := do
    let mut fMap := fnMap0
    let mut sMap := sizeMap0
    let mut gMap := gotMap0
    let mut rMap := roMap0
    for _ in List.range (spec.codeFns.length + 1) do
      for (name, prog) in spec.codeFns do
        if let some (_, va) := fMap.find? (fun p => p.1 == name) then
          if (sMap.find? (fun p => p.1 == name)).isNone then
            let (szs, calls, gots, rodatas) ← scanX64Func elf va prog
            sMap := (name, szs) :: sMap
            for (cname, cva) in calls do
              if (fMap.find? (fun p => p.1 == cname)).isNone then
                fMap := (cname, cva) :: fMap
            for (gname, gva) in gots do
              if (gMap.find? (fun p => p.1 == gname)).isNone then
                gMap := (gname, gva) :: gMap
            for (rlbl, rva) in rodatas do
              if (rMap.find? (fun p => p.1 == rlbl)).isNone then
                rMap := (rlbl, rva) :: rMap
    pure (fMap, sMap, gMap, rMap)
  (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  -- Stripped-binary fallback: scan `PF_X && !PF_W` `PT_LOAD` segments for any still-unlocated
  -- functions (largest functions first, e.g. `sphincs_verify`, so callees are resolved before wrappers).
  for (name, prog) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some va := findX64FuncInLoads elf prog fnMap then
        fnMap := (name, va) :: fnMap
        (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  let codeAddrs ← spec.codeFns.mapM fun (name, _) =>
    match fnMap.find? (fun p => p.1 == name) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 function `{name}`"
  let instrSizes ← spec.codeFns.mapM fun (name, _) =>
    match sizeMap.find? (fun p => p.1 == name) with
    | some (_, szs) => pure szs
    | none => throw s!"could not determine x86-64 instruction sizes for `{name}`"
  let dataAddrs ← spec.dataSecs.mapM fun (lbl, _) =>
    match roMap.find? (fun p => p.1 == lbl) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 static `{lbl}`"
  -- The relocated tables only a static names: at the address its word holds.
  for ((_, items), va) in spec.dataSecs.zip dataAddrs do
    let mut off := va
    for item in items do
      if let .sym sym := item then
        if (roMap.find? (fun p => p.1 == sym)).isNone && spec.relroSecs.any (·.1 == sym) then
          if let .ok target := x64StaticWord elf off then
            roMap := (sym, target) :: roMap
      off := off + item.size
  -- Those only another relocated table names: at the address the word resolves to, until no pass finds one more.
  for _ in spec.relroSecs do
    let known := roMap.length
    for (lbl, items) in spec.relroSecs do
      if let some (_, va) := roMap.find? (fun p => p.1 == lbl) then
        let mut off := va
        for item in items do
          if let .sym sym := item then
            if (roMap.find? (fun p => p.1 == sym)).isNone && spec.relroSecs.any (·.1 == sym) then
              if let .ok target := elf.resolveGotSlot off then
                roMap := (sym, target) :: roMap
          off := off + item.size
    if roMap.length == known then break
  let relroAddrs ← spec.relroSecs.mapM fun (lbl, _) =>
    match roMap.find? (fun p => p.1 == lbl) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 relocated table `{lbl}`"
  -- The labels only a relocated table names: a switch table's at the table's address plus its word, another's at the
  -- address the word resolves to.
  for ((_, items), va) in spec.relroSecs.zip relroAddrs do
    let mut off := va
    for item in items do
      if let .rel32 sym := item then
        if (roMap.find? (fun p => p.1 == sym)).isNone then
          if let some slice := elf.vaddrToSlice off 4 then
            let w := (slice.data.toList.zip (List.range 4)).foldl
              (fun acc (b, i) => acc + b.toNat * 256 ^ i) 0
            roMap := (sym, ((va : Int) + (BitVec.ofNat 32 w).toInt).toNat) :: roMap
      if let .sym sym := item then
        if (roMap.find? (fun p => p.1 == sym)).isNone && spec.rodataSecs.any (·.1 == sym) then
          if let .ok target := elf.resolveGotSlot off then
            roMap := (sym, target) :: roMap
      off := off + item.size
  let unread := x64UnreadTables spec
  let rodataAddrs ← spec.rodataSecs.mapM fun (lbl, bs) =>
    match roMap.find? (fun p => p.1 == lbl) with
    | some (_, va) => pure va
    | none =>
      if !unread.contains lbl then
        throw s!"could not locate x86-64 rodata section `{lbl}`, which checked code or a checked table names"
      else match findX64BytesInLoads elf bs (spec.rodataAlign lbl) with
        | some va => pure va
        | none => throw s!"could not locate x86-64 rodata section `{lbl}`: nothing checked names it, and its bytes are \
            not at exactly one aligned read-only place"
  let gotAddrs := gotMap.reverse
  let dtpoffAddrs ← if spec.tlsSyms.isEmpty then pure [] else x64DtpoffWindows elfBytes spec.tlsSyms
  pure { codeAddrs, instrSizes, rodataAddrs, gotAddrs, relroAddrs, dataAddrs, dtpoffAddrs }

/-- Discover and certify a linked x86-64 ELF binary against `spec`. With `foldRodata` (the prover's
check only) the layout's read-only tables may share bytes (`X64ElfLayout.rodataFold`). -/
def checkLinkedElfX64 (spec : X64ElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) (foldRodata : Bool := false) :
    Except String X64ElfLayout := do
  let lay ← discoverX64ElfLayout spec elfBytes entryHints
  let lay := { lay with rodataFold := foldRodata }
  verifyX64Elf spec elfBytes lay
  pure lay

/-- Whether the bytes at `va` decode to `prog`, with its own branch targets and GOT slots. -/
def x64ProgramAt (elf : File) (va : Nat) (prog : Program) : Bool :=
  match scanX64Func elf va prog with
  | .error _ => false
  | .ok (szs, _, gots, _) =>
    match elf.vaddrToSlice va (szs.foldl (· + ·) 0) with
    | none => false
    | some slice =>
      let localLabels := x64ProgramLabels va prog szs ++ gots.map fun (sym, slot) => (gotLabel sym, slot)
      match matchX64Program slice va prog (fun l => (localLabels.find? (fun p => p.1 == l)).map (·.2))
          (fun _ => true) with
      | .ok _ => true
      | .error _ => false

/-- Whether the bytes at `va` are the wrapper of another scheme: they decode to a program of
`others` (`x64ProgramAt`) that makes at least one call whose target the file fixes (a direct call,
or one through a GOT slot whose value the file fixes), and every such call reaches `verifier`. A
wrapper is a few instructions around one call, so one scheme's wrapper (`xmss_verify_bool` beside
`sphincs_verify_bool`) can match the other's program byte for byte and differ only in its callee.
Bytes that cannot be scanned are no wrapper. -/
def x64IsOtherWrapper (elf : File) (others : List Program) (verifier : Nat) (va : Nat) : Bool :=
  others.any fun oprog =>
    x64ProgramAt elf va oprog &&
      match scanX64Func elf va oprog with
      | .error _ => false
      | .ok (_, calls, _, _) => !calls.isEmpty && calls.all (·.2 == verifier)

/-- The functions of `fns` of which `elf` holds more than one copy, each with the addresses of its
copies. A copy does not count when it is the wrapper of another scheme: `otherVerifier` is the
address of that scheme's verifier in `elf`, from a check of the whole file against that scheme's
specification (`checkLinkedElfX64`), and `others` are that scheme's wrappers (`x64IsOtherWrapper`).
Without `otherVerifier` every copy counts, and so does every copy that calls anything else,
whatever it calls. It counts strict copies only (`x64FuncCopies` at every byte offset of every
executable segment, writable ones included): bytes that decode to the instructions of the
function, any target for its calls to other functions. A copy whose GOT loads or calls a linker
relaxed (`lea`, `addr32 call`) is not counted. Applied to the entry points a binding calls: a
second copy of one is code that `verifyX64Elf` checks against nothing, so a caller could reach it
in place of the checked one. A callee needs no such check, as the checked entry points call the
checked callee addresses; rustc can also emit a callee such as `keccak_f` again for unrelated Rust
code. -/
def x64DuplicateCopies (fns : List (String × Program)) (elf : File) (others : List Program := [])
    (otherVerifier : Option Nat := none) : List (String × List Nat) :=
  fns.filterMap fun (name, prog) =>
    let copies := x64FuncCopies elf prog [] (writable := true)
    let counted := match otherVerifier with
      | none => copies
      | some verifier => copies.filter (! x64IsOtherWrapper elf others verifier ·)
    match counted with
    | _ :: _ :: _ => some (name, counted)
    | _ => none

/-- The x86-64 call edges into `target` from outside the `excluded` ranges `(start, size)`: the
address of each `call` or `jmp` with a 32-bit displacement (`E8`, `E9`) to `target`, and of each
`call` or `jmp` through a RIP-relative slot (`FF 15`, `FF 25`) whose value, as the loader leaves it,
is `target` (`File.resolveGotSlot`: the `R_X86_64_RELATIVE` addend, or the file content of a slot
without a relocation in `ET_EXEC`), outside `PT_DYNAMIC`, on a page that is read-only at run time (a
segment without `PF_W`, or RELRO outside the words that lazy binding writes in a file that only a
dynamic loader runs, `File.runsWithoutLoader`). A byte scan of every executable `PT_LOAD` segment
finds them, so a match can also lie inside the bytes of another instruction. This is an accident
gate, not a proof: it shows that the binary holds such an edge, not that the edge ever runs. -/
def x64CallersOf (elf : File) (target : Nat) (excluded : List (Nat × Nat)) : List Nat := Id.run do
  let relSlots := elf.relas.filterMap fun r =>
    if r.rType == R_X86_64_RELATIVE && r.addend.toInt == (target : Int) then some r.offset else none
  -- A slot is resolved only if a relocation or its file content names `target`.
  let names (slot : Nat) : Bool :=
    relSlots.contains slot ||
      ((elf.vaddrToSlice slot 8).bind (readU64LE · 0)).any (·.toNat == target)
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
    for off in [:avail] do
      let va := seg.pVaddr + off
      let pos := seg.pOffset + off
      if !excluded.any (fun (s, n) => s ≤ va && va < s + n) then
        let b := elf.bytes.get! pos
        if (b == 0xE8 || b == 0xE9) && off + 5 ≤ avail then
          if let some rel := readI32LE elf.bytes (pos + 1) then
            if (va : Int) + 5 + rel == (target : Int) then hits := va :: hits
        else if b == 0xFF && off + 6 ≤ avail then
          let m := elf.bytes.get! (pos + 1)
          if m == 0x15 || m == 0x25 then
            if let some rel := readI32LE elf.bytes (pos + 2) then
              let slot := ((va : Int) + 6 + rel).toNat
              if names slot then
                if let .ok t := elf.resolveGotSlot slot then
                  if t == target then hits := va :: hits
  hits.reverse

end

public section

theorem verifyX64Elf_structuralOk {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    lay.structuralOk spec = true := by
  unfold verifyX64Elf at hok
  cases hs : lay.structuralOk spec with
  | true => rfl
  | false => simp [hs] at hok

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

/-- The eight checks after `structuralOk` each accept. -/
private theorem verifyX64Elf_parts {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    x64TlsLayoutCheck spec elfBytes lay = .ok () ∧ x64RodataCheck spec elfBytes lay = .ok () ∧
      x64RelroPlaceCheck spec lay = .ok () ∧ x64ImageBaseCheck spec elfBytes = .ok () ∧
      x64DataAlignCheck spec lay = .ok () ∧ x64StaticExtCheck spec elfBytes lay = .ok () ∧
      x64Low31Check spec lay = .ok () ∧ verifyX64ElfBytes spec elfBytes lay = .ok () := by
  unfold verifyX64Elf at hok
  rw [verifyX64Elf_structuralOk hok] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨u, h1, h2⟩ := except_bind_ok hok
  cases u
  obtain ⟨v, h3, h4⟩ := except_bind_ok h2
  cases v
  obtain ⟨w, h5, h6⟩ := except_bind_ok h4
  cases w
  obtain ⟨x, h7, h8⟩ := except_bind_ok h6
  cases x
  obtain ⟨y, h9, h10⟩ := except_bind_ok h8
  cases y
  obtain ⟨z, h11, h12⟩ := except_bind_ok h10
  cases z
  obtain ⟨z1, h13, h14⟩ := except_bind_ok h12
  cases z1
  exact ⟨h1, h3, h5, h7, h9, h11, h13, h14⟩

theorem verifyX64Elf_bytes {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    verifyX64ElfBytes spec elfBytes lay = .ok () :=
  (verifyX64Elf_parts hok).2.2.2.2.2.2.2

theorem verifyX64Elf_staticExtCheck {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    x64StaticExtCheck spec elfBytes lay = .ok () :=
  (verifyX64Elf_parts hok).2.2.2.2.2.1

theorem verifyX64Elf_tlsCheck {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    x64TlsLayoutCheck spec elfBytes lay = .ok () :=
  (verifyX64Elf_parts hok).1

theorem verifyX64Elf_rodataCheck {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    x64RodataCheck spec elfBytes lay = .ok () :=
  (verifyX64Elf_parts hok).2.1

theorem verifyX64Elf_relroPlaceCheck {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    x64RelroPlaceCheck spec lay = .ok () :=
  (verifyX64Elf_parts hok).2.2.1

/-- **An accepted ELF of a spec with `headerAtZero` occupies the byte at its load bias**: the address `0` is in it. -/
theorem verifyX64Elf_inImage_zero {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : spec.headerAtZero = true) : x64InImage elfBytes 0 := by
  have h := (verifyX64Elf_parts hok).2.2.2.1
  unfold x64ImageBaseCheck at h
  rw [hs] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact absurd h (by simp)
  · rename_i elf hp
    split at h
    · rename_i hz
      unfold x64HeaderAtZero at hz
      split at hz
      · rename_i p hf
        have ht := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz ht
        obtain ⟨⟨⟨-, hv⟩, h64⟩, hm⟩ := hz
        exact ⟨elf, hp, p, List.mem_of_find?_eq_some hf, ht, by omega, by omega⟩
      · exact absurd hz (by simp)
    · exact absurd h (by simp)

/-- **Each static of an accepted ELF is at its alignment**, in the layout. -/
theorem verifyX64Elf_dataAlign {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {t : (Label × List RelroItem) × Nat}
    (ht : t ∈ spec.dataSecs.zip lay.dataAddrs) :
    spec.dataAlign t.1.1 ∣ 4096 ∧ t.2 % spec.dataAlign t.1.1 = 0 := by
  have h := (verifyX64Elf_parts hok).2.2.2.2.1
  unfold x64DataAlignCheck at h
  split at h
  · rename_i hn
    have hok := List.find?_eq_none.mp hn t ht
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact ⟨Nat.dvd_of_mod_eq_zero hok.1.2, hok.2⟩
  · exact absurd h (by simp)

/-- **Each static of an accepted ELF is off the address `0`**, in the layout. -/
theorem verifyX64Elf_dataPos {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {t : (Label × List RelroItem) × Nat}
    (ht : t ∈ spec.dataSecs.zip lay.dataAddrs) : 0 < t.2 := by
  have h := (verifyX64Elf_parts hok).2.2.2.2.1
  unfold x64DataAlignCheck at h
  split at h
  · rename_i hn
    have hok := List.find?_eq_none.mp hn t ht
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1
  · exact absurd h (by simp)

/-- **The sections of an accepted ELF with a relative word end below `2 ^ 31`**, in the layout. -/
theorem verifyX64Elf_low31 {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : x64HasRel32 spec = true) {t : String × Nat × Nat}
    (ht : t ∈ x64Low31Sections spec lay) : t.2.1 + t.2.2 < 2 ^ 31 := by
  have h := (verifyX64Elf_parts hok).2.2.2.2.2.2.1
  unfold x64Low31Check at h
  rw [hs] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hn
    simpa using List.find?_eq_none.mp hn t ht
  · exact absurd h (by simp)

/-- **What the check gives of each relocated table's address.** -/
theorem x64RelroPlaceCheck_sound {spec : X64ElfSpec} {lay : X64ElfLayout}
    (h : x64RelroPlaceCheck spec lay = .ok ()) {t : (Label × List RelroItem) × Nat}
    (ht : t ∈ spec.relroSecs.zip lay.relroAddrs) :
    0 < t.2 ∧ spec.rodataAlign t.1.1 ∣ 4096 ∧ t.2 % spec.rodataAlign t.1.1 = 0 ∧ t.2 < 2 ^ 64 := by
  unfold x64RelroPlaceCheck at h
  split at h
  · rename_i hn
    have hok := List.find?_eq_none.mp hn t ht
    simp only [x64RelroPlaceTableOk, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨h0, -⟩, hd⟩, ha⟩, hw⟩ := hok
    exact ⟨h0, Nat.dvd_of_mod_eq_zero hd, ha, by omega⟩
  · exact absurd h (by simp)

/-- **The thread-local layout of an accepted ELF** (lane A's soundness lemma for `x64TlsLayoutCheck`).
If `verifyX64Elf` accepts `elfBytes` and `lay` against a `spec` with thread-locals, the ELF has one TLS
segment `(va, memsz, al)` with its start aligned (`al ≤ 1 ∨ va % al = 0`), and each thread-local `S` of
`spec.tlsSyms` has a value `v` (the one defined `STT_TLS` symbol `S` of `.symtab`, inside the segment)
with the window `(S@DTPOFF, x64TlsTpoff v memsz al mod 2 ^ 64)` in `lay.dtpoffAddrs`. -/
theorem verifyX64Elf_tls {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hne : spec.tlsSyms ≠ []) :
    ∃ va memsz al, x64TlsSegment elfBytes = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧
      ∀ s ∈ spec.tlsSyms, ∃ v, x64TlsSymValue elfBytes s = some v ∧ v ≤ memsz ∧
        (x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) ∈ lay.dtpoffAddrs := by
  have h := verifyX64Elf_tlsCheck hok
  have hne' : spec.tlsSyms.isEmpty = false := by simpa using hne
  cases hw : x64DtpoffWindows elfBytes spec.tlsSyms with
  | error e => exact absurd h (by simp [x64TlsLayoutCheck, hne', hw])
  | ok ws =>
    by_cases heq : lay.dtpoffAddrs = ws
    · rw [heq]
      exact x64DtpoffWindows_sound hw
    · exact absurd h (by simp [x64TlsLayoutCheck, hne', hw, heq])

/-- Construct a valid Kraken `Host` from any structurally certified x86-64 layout. -/
@[instance_reducible]
def mkX64Host (spec : X64ElfSpec) (lay : X64ElfLayout) (hst : lay.structuralOk spec = true) :
    Host where
  prog := lay.flatProg spec
  layout := (lay.flatLayout spec).toLayout _
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    by_cases hne : lay.sortedSections spec = []
    · intro j k _
      simp [X64ElfLayout.flatProg, hne, flattenProg, Sizes.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (Const := ConstExpr) (lay.flatLayout spec)
        (.int64 0) (lay.sortedSections spec) hne rfl hst'.1.2

/-- A `Host` from the checked sections of an x86-64 layout and the further sections `X`, certified
together (`structuralOkExt`). -/
@[instance_reducible]
def mkX64HostExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hst : lay.structuralOkExt spec X = true) : Host where
  prog := lay.flatProgExt spec X
  layout := (lay.flatLayoutExt spec X).toLayout _
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    by_cases hne : lay.sortedSectionsExt spec X = []
    · intro j k _
      simp [X64ElfLayout.flatProgExt, hne, flattenProg, Sizes.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (Const := ConstExpr) (lay.flatLayoutExt spec X)
        (.int64 0) (lay.sortedSectionsExt spec X) hne rfl hst'.1.2

private theorem mkX64Host_nodup (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    (progLabels (lay.flatProg spec)).Nodup := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst
  exact nodup_of_labelKeys (allDistinct_sound hst.2)

private theorem isInfixAt_getElem {α : Type _} {f p : List α} {k j : Nat}
    (hinf : f.IsInfixAt p k) (hj : j < f.length) :
    ∃ (hkj : k + j < p.length), p[k + j] = f[j] := by
  obtain ⟨t, ht⟩ := hinf
  have hlen : (p.drop k).length = f.length + t.length := by rw [← ht, List.length_append]
  rw [List.length_drop] at hlen
  have hkj : k + j < p.length := by omega
  refine ⟨hkj, ?_⟩
  have h1 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = p[k + j] := List.getElem_drop
  rw [← h1]
  have h2 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = (f ++ t)[j]'(by rw [List.length_append]; omega) := by
    grind
  rw [h2, List.getElem_append_left hj]

private theorem mem_rawSections_code (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenC : lay.codeAddrs.length = spec.codeFns.length)
    (hlenS : lay.instrSizes.length = spec.codeFns.length)
    {i : Nat} (hi : i < spec.codeFns.length) :
    x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ lay.rawSections spec := by
  apply List.mem_append_left
  have hi' : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
    simp [List.length_zip, hlenC, hlenS, hi]
  refine List.mem_map.mpr ⟨((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes)[i], List.getElem_mem hi', ?_⟩
  simp [List.getElem_zip]

/-- In a layout that is not folded, table `j`'s section holds all its bytes. -/
private theorem mem_rodataSections_unfolded (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length) (hf : ¬ lay.rodataFold = true)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈
      lay.rodataSections spec := by
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by
    simp [List.length_zip, hlenR, hj]
  unfold X64ElfLayout.rodataSections
  rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
  refine List.mem_map.mpr ⟨(spec.rodataSecs.zip lay.rodataAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

/-- Table `j`'s section: its label at its address, then its bytes, all of them or, in a folded layout,
`x64RodataRun`'s. -/
private theorem mem_rodataSections (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    ∃ bs, x64RodataFlatSec spec.rodataSecs[j].1 bs lay.rodataAddrs[j] ∈ lay.rodataSections spec := by
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by
    simp [List.length_zip, hlenR, hj]
  unfold X64ElfLayout.rodataSections
  by_cases hf : lay.rodataFold = true
  · refine ⟨x64RodataRun (spec.rodataSecs.zip lay.rodataAddrs) j, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    exact List.mem_mapIdx.mpr ⟨j, hj', by simp [List.getElem_zip]⟩
  · exact ⟨_, mem_rodataSections_unfolded spec lay hlenR hf hj⟩

private theorem mem_rawSections_rodata (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    ∃ bs, x64RodataFlatSec spec.rodataSecs[j].1 bs lay.rodataAddrs[j] ∈ lay.rawSections spec := by
  obtain ⟨bs, h⟩ := mem_rodataSections spec lay hlenR hj
  exact ⟨bs, List.mem_append_right _ (List.mem_append_left _ h)⟩

private theorem mem_rawSections_got (spec : X64ElfSpec) (lay : X64ElfLayout) {sym : Label}
    {va : Nat} (h : (sym, va) ∈ lay.gotAddrs) : x64GotFlatSec sym va ∈ lay.rawSections spec :=
  List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨(sym, va), h, rfl⟩)))

private theorem mem_rawSections_relro (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenT : lay.relroAddrs.length = spec.relroSecs.length)
    {j : Nat} (hj : j < spec.relroSecs.length) :
    x64RelroFlatSec spec.relroSecs[j].1 spec.relroSecs[j].2 lay.relroAddrs[j] ∈ lay.rawSections spec := by
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ ?_)))
  have hj' : j < (spec.relroSecs.zip lay.relroAddrs).length := by
    simp [List.length_zip, hlenT, hj]
  refine List.mem_map.mpr ⟨(spec.relroSecs.zip lay.relroAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

private theorem mem_rawSections_data (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenD : lay.dataAddrs.length = spec.dataSecs.length)
    {j : Nat} (hj : j < spec.dataSecs.length) :
    x64RelroFlatSec spec.dataSecs[j].1 spec.dataSecs[j].2 lay.dataAddrs[j] ∈ lay.rawSections spec := by
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ ?_))))
  have hj' : j < (spec.dataSecs.zip lay.dataAddrs).length := by
    simp [List.length_zip, hlenD, hj]
  refine List.mem_map.mpr ⟨(spec.dataSecs.zip lay.dataAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

private theorem mem_of_lookupGot {lay : X64ElfLayout} {l : Label} {a : Nat}
    (h : lay.lookupGot l = some a) : (l, a) ∈ lay.gotAddrs := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl := List.find?_some hp
  simp only [beq_iff_eq] at hl
  rw [← hl]
  exact List.mem_of_find?_eq_some hp

/-- A section `[.label l, …]` of the sorted sections puts `l` at the section's address. -/
private theorem label_of_headSec (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.sortedSections spec) {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay hst)) l = Int64.ofNat s.vaddr := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨_, hflatOk⟩, _⟩ := hst'
  have hnodup := mkX64Host_nodup spec lay hst
  let host := mkX64Host spec lay hst
  let secs := lay.sortedSections spec
  obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hs
  have hinf : secs[m].prog.IsInfixAt host.prog (flatOffsetOf secs m) :=
    flat_isInfixAt (ConstExpr.int64 0) secs m hm
  have hlen0 : 0 < secs[m].prog.length := by
    change 0 < (lay.sortedSections spec)[m].prog.length
    rw [hsec_eq, hp]; simp
  have hl0 : secs[m].prog[0] = .label l := by
    change (lay.sortedSections spec)[m].prog[0]'(by rw [hsec_eq, hp]; simp) = _
    simp only [hsec_eq, hp, List.getElem_cons_zero]
  obtain ⟨hk0, hget0⟩ := isInfixAt_getElem hinf hlen0
  have hfind : host.prog.findIdx? (· = .label l) = some (flatOffsetOf secs m) := by
    simpa [Nat.add_zero] using findIdx?_label_of_nodup host.prog hnodup hk0 (hget0.trans hl0)
  have hlbl : @Kraken.Labels.label! (@instLabelsOfHost host) l =
      @Host.addrOf host (flatOffsetOf secs m) :=
    @label_eq_addrOf host l (flatOffsetOf secs m) hfind
  have haddr : @Host.addrOf host (flatOffsetOf secs m) = Int64.ofNat secs[m].vaddr := by
    have h := flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) secs rfl hflatOk hm
    rw [← Sizes.toLayout_apply] at h
    exact h
  rw [hlbl, haddr]
  change Int64.ofNat (lay.sortedSections spec)[m].vaddr = _
  rw [hsec_eq]

/-- **Layout theorem for a structurally checked layout.** If `lay.structuralOk spec`, the `Host`
that `mkX64Host` builds from `spec` and `lay` holds every code function of `spec.codeFns`
(`Placed`), resolves every `.rodata` label to its address in `lay.rodataAddrs`, and resolves the
GOT slot label of each symbol of `lay.gotAddrs` (`gotLabel`) to its slot's address. -/
theorem X64ElfLayout.structuralOk_layout (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    let host := mkX64Host spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l a, lay.lookupGot l = some a →
      @Kraken.Labels.label! (@instLabelsOfHost host) (gotLabel l) = Int64.ofNat a) := by
  dsimp only
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, hlenR⟩, _⟩, _⟩, _⟩, hflatOk⟩, _⟩ := hst'
  have hnodup := mkX64Host_nodup spec lay hst
  let host := mkX64Host spec lay hst
  let secs := lay.sortedSections spec
  refine ⟨?_, ?_, fun l a hl => ?_⟩
  · intro i hi
    have hmem : x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_code spec lay hlenC hlenS hi)
    obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨flatOffsetOf secs m, ?_, fun j hj => ?_⟩
    · have hinf := flat_isInfixAt (.int64 0) secs m hm
      rw [hsec_eq] at hinf
      exact hinf
    · have hinf : spec.codeFns[i].2.IsInfixAt host.prog (flatOffsetOf secs m) := by
        have h := flat_isInfixAt (.int64 0) secs m hm
        rw [hsec_eq] at h
        exact h
      cases hd : spec.codeFns[i].2[j] with
      | label l =>
        obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
        exact findIdx?_label_of_nodup host.prog hnodup hkj (hget.trans hd)
      | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  · intro j hj
    have hgetD : lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] := by
      have hj' : j < lay.rodataAddrs.length := by omega
      simp [List.getD, hj']
    rw [hgetD]
    obtain ⟨bs, hmem⟩ := mem_rawSections_rodata spec lay hlenR hj
    exact label_of_headSec spec lay hst ((mem_sortByVaddr _ _).mpr hmem) (rest := [_]) rfl
  · exact label_of_headSec spec lay hst
      ((mem_sortByVaddr _ _).mpr (mem_rawSections_got spec lay (mem_of_lookupGot hl))) (rest := [_]) rfl

/-- **The relocated tables of a structurally checked layout.** If `lay.structuralOk spec`, the `Host`
that `mkX64Host` builds from `spec` and `lay` resolves the label of every table of `spec.relroSecs`
to its address in `lay.relroAddrs`. -/
theorem X64ElfLayout.structuralOk_relro (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    ∀ j (hj : j < spec.relroSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay hst)) spec.relroSecs[j].1 =
        Int64.ofNat (lay.relroAddrs.getD j 0) := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨_, hlenT⟩, _⟩, _⟩, _⟩, _⟩ := hst'
  intro j hj
  have hgetD : lay.relroAddrs.getD j 0 = lay.relroAddrs[j] := by
    have hj' : j < lay.relroAddrs.length := by omega
    simp [List.getD, hj']
  rw [hgetD]
  exact label_of_headSec spec lay hst ((mem_sortByVaddr _ _).mpr (mem_rawSections_relro spec lay hlenT hj))
    (rest := _) rfl

/-- **Every relocated table's label is off the address `0` and at its alignment** on the host of an accepted ELF. -/
theorem verifyX64Elf_relroPlace {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {j : Nat} (hj : j < spec.relroSecs.length) :
    letI : Host := mkX64Host spec lay (verifyX64Elf_structuralOk hok)
    0 < (Kraken.label! spec.relroSecs[j].1).toBitVec.toNat ∧
      (Kraken.label! spec.relroSecs[j].1).toBitVec.toNat % spec.rodataAlign spec.relroSecs[j].1 = 0 := by
  letI : Host := mkX64Host spec lay (verifyX64Elf_structuralOk hok)
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩ := hst
  have hj' : j < lay.relroAddrs.length := by rw [hlen]; exact hj
  have hz : (spec.relroSecs.zip lay.relroAddrs)[j]? = some (spec.relroSecs[j], lay.relroAddrs[j]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
  obtain ⟨h0, -, ha, hlt⟩ := x64RelroPlaceCheck_sound (verifyX64Elf_relroPlaceCheck hok) (List.mem_of_getElem? hz)
  have e : (Kraken.label! spec.relroSecs[j].1).toBitVec.toNat = lay.relroAddrs[j] := by
    rw [X64ElfLayout.structuralOk_relro spec lay (verifyX64Elf_structuralOk hok) j hj,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, Int64.toBitVec_ofNat',
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  rw [e]
  exact ⟨h0, ha⟩

/-- **The statics of a structurally checked layout.** If `lay.structuralOk spec`, the `Host` that
`mkX64Host` builds from `spec` and `lay` resolves the label of every static of `spec.dataSecs` to its
address in `lay.dataAddrs`. -/
theorem X64ElfLayout.structuralOk_data (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    ∀ j (hj : j < spec.dataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay hst)) spec.dataSecs[j].1 =
        Int64.ofNat (lay.dataAddrs.getD j 0) := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨_, hlenD⟩, _⟩, _⟩, _⟩ := hst'
  intro j hj
  have hgetD : lay.dataAddrs.getD j 0 = lay.dataAddrs[j] := by
    have hj' : j < lay.dataAddrs.length := by omega
    simp [List.getD, hj']
  rw [hgetD]
  exact label_of_headSec spec lay hst ((mem_sortByVaddr _ _).mpr (mem_rawSections_data spec lay hlenD hj))
    (rest := _) rfl

theorem mem_rawSections_dtpoff (spec : X64ElfSpec) (lay : X64ElfLayout) {l : Label} {va : Nat}
    (h : (l, va) ∈ lay.dtpoffAddrs) : x64DtpoffFlatSec l va ∈ lay.rawSections spec :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(l, va), h, rfl⟩)))))

/-- **The `@DTPOFF` windows of a structurally checked layout.** The `Host` that `mkX64Host` builds resolves
the label of each window of `lay.dtpoffAddrs` to its address. -/
theorem X64ElfLayout.structuralOk_dtpoff (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {l : Label} {va : Nat} (h : (l, va) ∈ lay.dtpoffAddrs) :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay hst)) l = Int64.ofNat va :=
  label_of_headSec spec lay hst ((mem_sortByVaddr _ _).mpr (mem_rawSections_dtpoff spec lay h))
    (rest := []) rfl

/-- **The statics of an accepted layout** (`X64ElfLayout.structuralOk_data`). Their bytes when the
program starts are `verifyX64ElfBytes`' executable check, which no theorem reads. -/
theorem verifyX64Elf_data (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    ∀ j (hj : j < spec.dataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay (verifyX64Elf_structuralOk hok)))
        spec.dataSecs[j].1 = Int64.ofNat (lay.dataAddrs.getD j 0) :=
  X64ElfLayout.structuralOk_data spec lay (verifyX64Elf_structuralOk hok)

private theorem setWidth_ofNat_sub (a b : Nat) :
    (Int64.ofNat a - Int64.ofNat b).toBitVec.setWidth 32 = BitVec.ofInt 32 ((a : Int) - b) := by
  have h (n : Nat) : (Int64.ofNat n).toBitVec.toNat = n % 2 ^ 64 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Int64.toBitVec_sub, BitVec.toNat_sub, BitVec.toNat_ofInt, h]
  omega

/-- **The relative words of the relocated tables of an accepted layout.** If `verifyX64Elf` accepts
`lay`, then for every table `t` of `spec.relroSecs` and every `.rodata` table `s` that a 4-byte word
`.rel32 s` of `t` names, the `Host` that `mkX64Host` builds has `label! s − label! t`, truncated to
32 bits (signed, as `movslq` reads it back), equal to the layout's addresses' difference truncated
the same way. That is the word `verifyX64ElfBytes` compares with the file's 4 bytes at that item
(`le32Bytes`), after checking that no dynamic relocation touches them: the file's word is
`label! s − label! t`, truncated to 32 bits, signed. -/
theorem verifyX64Elf_rel32 (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    ∀ j (hj : j < spec.relroSecs.length) k (hk : k < spec.rodataSecs.length),
      RelroItem.rel32 spec.rodataSecs[k].1 ∈ spec.relroSecs[j].2 →
      (@Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay (verifyX64Elf_structuralOk hok)))
          spec.rodataSecs[k].1 -
        @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay (verifyX64Elf_structuralOk hok)))
          spec.relroSecs[j].1).toBitVec.setWidth 32 =
        BitVec.ofInt 32 ((lay.rodataAddrs.getD k 0 : Int) - lay.relroAddrs.getD j 0) := by
  intro j hj k hk _
  rw [(X64ElfLayout.structuralOk_layout spec lay (verifyX64Elf_structuralOk hok)).2.1 k hk,
    X64ElfLayout.structuralOk_relro spec lay (verifyX64Elf_structuralOk hok) j hj]
  exact setWidth_ofNat_sub _ _

/-- **The relocated tables of an accepted layout** (`X64ElfLayout.structuralOk_relro`). -/
theorem verifyX64Elf_relro (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    ∀ j (hj : j < spec.relroSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host spec lay (verifyX64Elf_structuralOk hok)))
        spec.relroSecs[j].1 = Int64.ofNat (lay.relroAddrs.getD j 0) :=
  X64ElfLayout.structuralOk_relro spec lay (verifyX64Elf_structuralOk hok)

/-- **Layout theorem for `verifyX64Elf`.** If `verifyX64Elf` accepts `lay`, the `Host` that
`mkX64Host` builds from `spec` and `lay` holds every code function of `spec.codeFns` (`Placed`),
resolves every `.rodata` label to its address in `lay.rodataAddrs`, and resolves the GOT slot label
of each symbol of `lay.gotAddrs` to its slot's address. The proof uses only `lay.structuralOk spec` (`X64ElfLayout.structuralOk_layout`),
so the theorem is a fact about the layout `lay` and says nothing about `elfBytes`: the byte checks
of `verifyX64ElfBytes` (decoded instructions, `.rodata` contents, GOT relocations, segment
permissions) are executable checks that no theorem uses. -/
theorem verifyX64Elf_layout (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    let hst := verifyX64Elf_structuralOk hok
    let host := mkX64Host spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l a, lay.lookupGot l = some a →
      @Kraken.Labels.label! (@instLabelsOfHost host) (gotLabel l) = Int64.ofNat a) :=
  X64ElfLayout.structuralOk_layout spec lay (verifyX64Elf_structuralOk hok)

/-- Soundness of the self-discovering entry point `checkLinkedElfX64`. -/
theorem checkLinkedElfX64_verify {spec : X64ElfSpec} {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {foldRodata : Bool} {lay : X64ElfLayout}
    (hok : checkLinkedElfX64 spec elfBytes entryHints foldRodata = .ok lay) :
    verifyX64Elf spec elfBytes lay = .ok () := by
  unfold checkLinkedElfX64 at hok
  cases hd : discoverX64ElfLayout spec elfBytes entryHints with
  | error e => simp [hd, bind, Except.bind] at hok
  | ok lay' =>
    simp only [hd, bind, Except.bind] at hok
    cases hv : verifyX64Elf spec elfBytes { lay' with rodataFold := foldRodata } with
    | error e => simp [hv] at hok
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      cases u
      exact hv

/-! ## The read-only tables of an accepted layout -/

/-- `insertByVaddr` is a permutation. -/
theorem insertByVaddr_perm {I C : Type} (s : FlatSec I C) :
    ∀ xs : List (FlatSec I C), (insertByVaddr s xs).Perm (s :: xs)
  | [] => .refl _
  | x :: xs => by
    unfold insertByVaddr
    split
    · exact .refl _
    · exact ((insertByVaddr_perm s xs).cons x).trans (.swap s x xs)

/-- `sortByVaddr` is a permutation. -/
theorem sortByVaddr_perm {I C : Type} : ∀ xs : List (FlatSec I C), (sortByVaddr xs).Perm xs
  | [] => .nil
  | s :: ss => (insertByVaddr_perm s _).trans ((sortByVaddr_perm ss).cons s)

private theorem insertByVaddr_filter {I C : Type} (s : FlatSec I C) (v : Nat) :
    ∀ xs : List (FlatSec I C),
      (insertByVaddr s xs).filter (fun t => t.vaddr == v) = (s :: xs).filter (fun t => t.vaddr == v)
  | [] => rfl
  | x :: xs => by
    unfold insertByVaddr
    split
    · rfl
    · rename_i hlt
      have ih := insertByVaddr_filter s v xs
      by_cases hs : s.vaddr = v
      · have hx : ¬ x.vaddr = v := by omega
        simp only [List.filter_cons, hs, hx, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at ih ⊢
        exact ih
      · simp only [List.filter_cons, beq_iff_eq, hs, ↓reduceIte] at ih ⊢
        rw [ih]

/-- **`sortByVaddr` is stable**: among the sections at one address it keeps their order in the input.
So in a folded layout, where of the tables at one address every one but the last in `spec.rodataSecs`
holds no byte (`x64RodataRun_eq_nil`), these empty sections come first in the sorted sections, before
the one that holds the bytes, and `flatSecsOk` accepts them. -/
theorem sortByVaddr_filter_vaddr {I C : Type} (v : Nat) :
    ∀ xs : List (FlatSec I C),
      (sortByVaddr xs).filter (fun t => t.vaddr == v) = xs.filter (fun t => t.vaddr == v)
  | [] => rfl
  | s :: ss => by
    rw [sortByVaddr, insertByVaddr_filter]
    simp only [List.filter_cons, sortByVaddr_filter_vaddr v ss]

/-- **A table with a later table at its address holds no byte** in a folded layout. -/
theorem x64RodataRun_eq_nil (ts : List ((Label × List UInt8) × Nat)) {j k : Nat} (hjk : j < k)
    (hk : k < ts.length) (ha : ts[k].2 = (ts[j]'(by omega)).2) : x64RodataRun ts j = [] := by
  have hj : j < ts.length := by omega
  have hany : (ts.drop (j + 1)).any (fun t => t.2 == (ts[j]'hj).2) = true := by
    refine List.any_eq_true.mpr ⟨ts[k], List.mem_iff_getElem.mpr ⟨k - (j + 1), by simp; omega, ?_⟩, by simp [ha]⟩
    simp only [List.getElem_drop]
    congr 1
    omega
  unfold x64RodataRun
  rw [List.getElem?_eq_getElem hj]
  generalize ts[j]'hj = t at hany
  obtain ⟨⟨l, bs⟩, a⟩ := t
  simp only at hany
  simp [hany]

/-- `flatSecsOk`'s sections are in order, each ending at or before the start of every later one. -/
theorem flatSecsOk_pairwise {I C : Type} (l : Sizes) :
    ∀ (secs : List (FlatSec I C)) (k : Nat), flatSecsOk l secs k = true →
      secs.Pairwise (fun s t => s.vaddr + s.byteLen ≤ t.vaddr)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | s₁ :: s₂ :: rest, k, h => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hle⟩, hr⟩ := h
    have ih := flatSecsOk_pairwise l (s₂ :: rest) _ hr
    refine List.Pairwise.cons (fun t ht => ?_) ih
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hle
    · have := List.rel_of_pairwise_cons ih ht
      omega

/-- The sections of `rawSectionsExt`, checked by `structuralOkExt`, are pairwise apart. -/
theorem X64ElfLayout.structuralOkExt_pairwise {spec : X64ElfSpec} {lay : X64ElfLayout}
    {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true) :
    (lay.rawSectionsExt spec X).Pairwise
      (fun s t => s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr) := by
  have hst := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hst
  obtain ⟨⟨_, hflat⟩, _⟩ := hst
  exact ((flatSecsOk_pairwise _ _ _ hflat).imp Or.inl).perm (sortByVaddr_perm _) Or.symm

theorem x64SliceIs_sound {elf : File} {a : Nat} {bs : List UInt8} (h : x64SliceIs elf a bs = true) :
    ∃ s, elf.vaddrToSlice a bs.length = some s ∧ s.data.toList = bs := by
  unfold x64SliceIs at h
  cases hs : elf.vaddrToSlice a bs.length with
  | none => rw [hs] at h; cases h
  | some s => rw [hs] at h; exact ⟨s, rfl, by simpa using h⟩

theorem x64FlagsRo_sound {elf : File} {a n : Nat} {noExec : Bool} (h : x64FlagsRo elf a n noExec = true) :
    ∃ f, elf.vaddrFlags a n = some f ∧ f &&& PF_R ≠ 0 ∧ f &&& PF_W = 0 ∧
      (noExec = true → f &&& PF_X = 0) := by
  unfold x64FlagsRo at h
  cases hf : elf.vaddrFlags a n with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hr, hw⟩, hx⟩ := h
    refine ⟨f, rfl, hr, hw, fun hne => ?_⟩
    subst hne
    simpa using hx

theorem x64BytesAgree_sound {a a' : Nat} {bs bs' : List UInt8} (h : x64BytesAgree a bs a' bs' = true)
    {x : Nat} (h1 : a ≤ x) (h2 : x < a + bs.length) (h3 : a' ≤ x) (h4 : x < a' + bs'.length) :
    bs[x - a]? = bs'[x - a']? := by
  unfold x64BytesAgree at h
  simp only [beq_iff_eq] at h
  have hx := congrArg (fun l => l[x - max a a']?) h
  simp only [List.getElem?_take, List.getElem?_drop] at hx
  have hlt : x - max a a' < min (a + bs.length) (a' + bs'.length) - max a a' := by omega
  simp only [hlt, ↓reduceIte] at hx
  have e1 : max a a' - a + (x - max a a') = x - a := by omega
  have e2 : max a a' - a' + (x - max a a') = x - a' := by omega
  rwa [e1, e2] at hx

theorem x64Tiled_sound {secs : List (FlatSec Instr ConstExpr)} {a n : Nat} (h : x64Tiled secs a n = true)
    {x : Nat} (h1 : a ≤ x) (h2 : x < a + n) : ∃ s ∈ secs, s.vaddr ≤ x ∧ x < s.vaddr + s.byteLen := by
  unfold x64Tiled at h
  obtain ⟨s, hs, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp h (x - a) (List.mem_range.mpr (by omega)))
  have hx : a + (x - a) = x := by omega
  rw [hx] at hd
  exact ⟨s, hs, of_decide_eq_true hd⟩

private theorem mem_zip_getElem {α β : Type} {l : List α} {m : List β} {j : Nat}
    (hj : j < l.length) (hm : j < m.length) : (l[j], m[j]) ∈ l.zip m := by
  have h : j < (l.zip m).length := by simp only [List.length_zip]; omega
  simpa [List.getElem_zip] using List.getElem_mem h

private theorem structuralOk_lenR {spec : X64ElfSpec} {lay : X64ElfLayout} (hst : lay.structuralOk spec = true) :
    lay.rodataAddrs.length = spec.rodataSecs.length := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  exact hst.1.1.1.1.1.2

private theorem x64RodataOk_of_check {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (h : x64RodataCheck spec elfBytes lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse elfBytes = .ok elf ∧ x64RodataOk spec elf lay = true := by
  unfold x64RodataCheck at h
  cases hp : NativeRustc.Binary.Elf64.parse elfBytes with
  | error e => rw [hp] at h; cases h
  | ok elf =>
    simp only [hp] at h
    refine ⟨elf, rfl, ?_⟩
    cases hr : x64RodataOk spec elf lay
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> simp at h
    · rfl

/-- Table `j`'s checks of `x64RodataTableOk`, from an accepted layout. -/
private theorem rodataTableOk_of_verify {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse elfBytes = .ok elf ∧
      ∀ j (hj : j < spec.rodataSecs.length) (hj' : j < lay.rodataAddrs.length),
        x64RodataTableOk spec lay elf (spec.rodataSecs.zip lay.rodataAddrs) (lay.rodataSections spec)
          spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] = true := by
  obtain ⟨elf, hp, hall⟩ := x64RodataOk_of_check (verifyX64Elf_rodataCheck hok)
  exact ⟨elf, hp, fun j hj hj' => List.all_eq_true.mp hall _ (mem_zip_getElem hj hj')⟩

/-- **The read-only tables of an accepted layout** (lane A's soundness lemma for `x64RodataCheck`), for
every layout, folded or not. For each table `t` of `spec.rodataSecs`, at `a`, its address in `lay`:
- its alignment `spec.rodataAlign t.1` is positive, divides 4096 and divides `a`;
- the ELF maps its OWN bytes `t.2` at its OWN address `a` (whatever other table shares them), no
  dynamic relocation touches them, and their segment is `PF_R`, not `PF_W` and, in a strict spec
  (`spec.rodataStrict`), not `PF_X`;
- `a + t.2.length < 2 ^ 64`;
- it holds the same byte as every other table `k` on every address both cover: checked per PAIR OF
  LABELS, never on merged intervals, so a table inside or across another cannot hide a difference;
- in a strict spec, it shares no byte with any `PT_TLS`, `PT_GNU_RELRO`, `PT_DYNAMIC` or writable
  `PT_LOAD` range (`x64RoForbidden`).
In a folded layout the check also proves that every byte of every table lies in a table's section (the
tiling, `x64Tiled`), which `verifyX64Elf_rodata_apart` uses. -/
theorem verifyX64Elf_rodata {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse elfBytes = .ok elf ∧
      ∀ j (hj : j < spec.rodataSecs.length),
        0 < spec.rodataAlign spec.rodataSecs[j].1 ∧ 4096 % spec.rodataAlign spec.rodataSecs[j].1 = 0 ∧
        lay.rodataAddrs.getD j 0 % spec.rodataAlign spec.rodataSecs[j].1 = 0 ∧
        (∃ s, elf.vaddrToSlice (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = some s ∧
          s.data.toList = spec.rodataSecs[j].2) ∧
        elf.noRelasInRange (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = true ∧
        (∃ f, elf.vaddrFlags (lay.rodataAddrs.getD j 0) spec.rodataSecs[j].2.length = some f ∧
          f &&& PF_R ≠ 0 ∧ f &&& PF_W = 0 ∧ (spec.rodataStrict = true → f &&& PF_X = 0)) ∧
        lay.rodataAddrs.getD j 0 + spec.rodataSecs[j].2.length < 2 ^ 64 ∧
        (∀ k (hk : k < spec.rodataSecs.length) x, lay.rodataAddrs.getD j 0 ≤ x →
          x < lay.rodataAddrs.getD j 0 + spec.rodataSecs[j].2.length → lay.rodataAddrs.getD k 0 ≤ x →
          x < lay.rodataAddrs.getD k 0 + spec.rodataSecs[k].2.length →
          spec.rodataSecs[j].2[x - lay.rodataAddrs.getD j 0]? =
            spec.rodataSecs[k].2[x - lay.rodataAddrs.getD k 0]?) ∧
        (spec.rodataStrict = true → ∀ p ∈ elf.phdrs, x64RoForbidden p = true →
          lay.rodataAddrs.getD j 0 + spec.rodataSecs[j].2.length ≤ p.pVaddr ∨
            p.pVaddr + p.pMemsz ≤ lay.rodataAddrs.getD j 0) := by
  have hlen := structuralOk_lenR (verifyX64Elf_structuralOk hok)
  obtain ⟨elf, hp, hall⟩ := rodataTableOk_of_verify hok
  refine ⟨elf, hp, fun j hj => ?_⟩
  have hj' : j < lay.rodataAddrs.length := hlen ▸ hj
  have hgetD : ∀ k (hk : k < lay.rodataAddrs.length), lay.rodataAddrs.getD k 0 = lay.rodataAddrs[k] :=
    fun k hk => by simp [List.getD, hk]
  have ht := hall j hj hj'
  simp only [x64RodataTableOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, h4096⟩, hal⟩, hsl⟩, hrel⟩, hfl⟩, hwrap⟩, hagree⟩, hstrict⟩, _⟩ := ht
  rw [hgetD j hj']
  refine ⟨hpos, h4096, hal, x64SliceIs_sound hsl, hrel, x64FlagsRo_sound hfl, hwrap, ?_, ?_⟩
  · intro k hk x h1 h2 h3 h4
    have hk' : k < lay.rodataAddrs.length := hlen ▸ hk
    rw [hgetD k hk'] at h3 h4 ⊢
    exact x64BytesAgree_sound (List.all_eq_true.mp hagree _ (mem_zip_getElem hk hk')) h1 h2 h3 h4
  · intro hs p hp hf
    rw [hs] at hstrict
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hstrict
    rcases hstrict p hp with h | h
    · rw [hf] at h; cases h
    · simpa [x64RangesApart] using h

/-- **Every byte of every table lies in a table's section** of an accepted layout: in a folded layout by
the tiling check (`x64Tiled`), otherwise in the table's own section. -/
theorem verifyX64Elf_rodata_tiled {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (j : Nat) (hj : j < spec.rodataSecs.length) (x : Nat)
    (h1 : lay.rodataAddrs.getD j 0 ≤ x) (h2 : x < lay.rodataAddrs.getD j 0 + spec.rodataSecs[j].2.length) :
    ∃ s ∈ lay.rodataSections spec, s.vaddr ≤ x ∧ x < s.vaddr + s.byteLen := by
  have hlen := structuralOk_lenR (verifyX64Elf_structuralOk hok)
  have hj' : j < lay.rodataAddrs.length := hlen ▸ hj
  have hgetD : lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] := by simp [List.getD, hj']
  rw [hgetD] at h1 h2
  by_cases hf : lay.rodataFold = true
  · obtain ⟨elf, _, hall⟩ := rodataTableOk_of_verify hok
    have ht := hall j hj hj'
    simp only [x64RodataTableOk, Bool.and_eq_true, Bool.or_eq_true, hf, Bool.not_true,
      Bool.false_or] at ht
    exact x64Tiled_sound ht.2 h1 h2
  · exact ⟨_, mem_rodataSections_unfolded spec lay hlen hf hj, h1, by simpa [x64RodataFlatSec] using h2⟩

/-- **The read-only tables are apart from every other section** of an accepted layout, and from every
further section `X` that `structuralOkExt` accepts beside it (`X = []`: the checked sections alone,
`structuralOkExt_nil`), folded or not: no byte of a table lies in a code, GOT, relocated-table, static
or `@DTPOFF` section, or in a section of `X`. Pointwise, as `flatSecsOk` allows an EMPTY section at the
start of a section inside a table. From the tiling (`verifyX64Elf_rodata_tiled`) and `flatSecsOk` over
the sorted sections (`X64ElfLayout.structuralOkExt_pairwise`). -/
theorem verifyX64Elf_rodata_apart {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt spec X = true) :
    ∀ j (hj : j < spec.rodataSecs.length), ∀ s ∈ lay.nonRodataSections spec ++ X, ∀ x,
      lay.rodataAddrs.getD j 0 ≤ x → x < lay.rodataAddrs.getD j 0 + spec.rodataSecs[j].2.length →
      ¬ (s.vaddr ≤ x ∧ x < s.vaddr + s.byteLen) := by
  intro j hj s hs x h1 h2 ⟨h3, h4⟩
  obtain ⟨P, hP, h5, h6⟩ := verifyX64Elf_rodata_tiled hok j hj x h1 h2
  have hpw := X64ElfLayout.structuralOkExt_pairwise hX
  simp only [X64ElfLayout.rawSectionsExt, X64ElfLayout.rawSections, List.pairwise_append] at hpw
  obtain ⟨⟨_, ⟨_, _, hRR⟩, hCR⟩, _, hRX⟩ := hpw
  have key : P.vaddr + P.byteLen ≤ s.vaddr ∨ s.vaddr + s.byteLen ≤ P.vaddr := by
    simp only [X64ElfLayout.nonRodataSections, List.mem_append] at hs
    rcases hs with ((((hc | hg) | hr) | hd) | hw) | hx
    · exact (hCR s hc P (List.mem_append_left _ hP)).symm
    · exact hRR P hP s (List.mem_append_left _ hg)
    · exact hRR P hP s (List.mem_append_right _ (List.mem_append_left _ hr))
    · exact hRR P hP s (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hd)))
    · exact hRR P hP s (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hw)))
    · exact hRX P (List.mem_append_right _ (List.mem_append_left _ hP)) s hx
  omega

end

end NativeRustcX64.BinaryBridge
