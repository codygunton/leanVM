module

public import ProverAsm.P02CertSrc.OldElf
public import ProverAsm.P02CertSrc.OldMatch
public import ProverAsm.P02CertSrc.PinnedRelro
public import Bridge.Elf.X64.BinaryBridge

/-!
# The old checker

`X64ElfSpec`, `X64ElfLayout`, `checkLinkedElfX64`, `verifyX64Elf`, `x64ExtEdgesOk`, `x64GotEvidenceOk`, `mkX64HostExt` and what they need: the definitions that the frozen `P02` names, copied word for word
from `formal/Bridge/Elf/X64/BinaryBridge.lean` of the held checker tree `e584b425c5`. They are in the namespace `OldElf`, since main has other definitions with these names.
Only this differs: `RelroItem` is `PItem` (the same type, `PinnedRelro.lean`), the matcher is that of `OldMatch.lean`, and what main has word for word (the `open` below) is main's. Nothing in the proofs of the prover uses this file: it gives the frozen text its meaning.
-/

namespace OldElf

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64
open ProverAsm.P02CertSrc (PItem)
open NativeRustcX64.BinaryBridge (x64CodeFlatSec x64RodataFlatSec x64GotFlatSec x64ProgramLabels extractX64LabelAddend extractRipAddrRef gotSymOf? extractGotAddrRef extractRmRefs extractOpRefs firstX64Instrs x64QuickPrefix bytesStartsWith functionAlign)

@[expose] public section

/-- An item of a relocated table. -/
abbrev RelroItem := PItem

deriving instance Repr, BEq, DecidableEq for PItem

abbrev RelroItem.size : RelroItem → Nat := PItem.size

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

/-- The directive of an item of the relocated table `tbl`: its bytes, the 8-byte word of a label,
or the 4-byte word of a label minus `tbl`. -/
def RelroItem.directive (tbl : Label) : RelroItem → Directive
  | .bytes bs => .byteArray ⟨bs.toArray⟩
  | .sym l => .word 8 (.label l)
  | .rel32 l => .word 4 (.sub (.label l) (.label tbl))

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

/-- The read-only tables of `spec` that nothing checked names: no instruction of `spec.codeFns` and no word of a table of
`spec.relroSecs` or `spec.dataSecs`. `discoverX64ElfLayout` places these, and no others, by their bytes
(`findX64BytesInLoads`). -/
def x64UnreadTables (spec : X64ElfSpec) : List Label := Id.run do
  let mut unread := spec.rodataSecs.map (·.1)
  for (_, prog) in spec.codeFns do
    for d in prog do
      if let .instr i := d then
        for l in i.usedLabels do
          if unread.contains l then unread := unread.filter (· != l)
  for (_, items) in spec.relroSecs ++ spec.dataSecs do
    for item in items do
      match item with
      | .sym l | .rel32 l => if unread.contains l then unread := unread.filter (· != l)
      | .bytes _ => pure ()
  return unread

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

/-- A `Host` from the checked sections of an x86-64 layout and the further sections `X`, certified
together (`structuralOkExt`). -/
@[instance_reducible]
def mkX64HostExt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hst : lay.structuralOkExt spec X = true) : Host where
  prog := lay.flatProgExt spec X
  tp := 0
  layout := (lay.flatLayoutExt spec X).toLayout _
  library := .none _ _
  refuses := True
  addr_determines_offset := by
    rw [Sizes.toLayout_apply]
    by_cases hne : lay.sortedSectionsExt spec X = []
    · intro j k _
      simp [X64ElfLayout.flatProgExt, hne, flattenProg, Sizes.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (Const := ConstExpr) (lay.flatLayoutExt spec X)
        (.int64 0) (lay.sortedSectionsExt spec X) hne rfl hst'.1.2
  secs := flatSecRanges (lay.sortedSectionsExt spec X)
  secs_law := by
    rw [Sizes.toLayout_apply]
    have hst' := hst
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hst'
    exact flatSecRanges_law (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl hst'.1.2

end

end OldElf
