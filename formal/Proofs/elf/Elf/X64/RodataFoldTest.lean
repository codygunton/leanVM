module

public import Bridge.Elf.X64.BinaryBridge

/-!
# Kernel-checked tests of the read-only tables' check (`x64RodataCheck`, folded layouts)

A synthetic x86-64 `ET_EXEC` ELF64 file: one function `leaq ro_tbl(%rip), %rax; retq` at `0x10200`, and
one read-only segment of 32 bytes `[1, 2, …, 32]` at `0x20300` (its flags a parameter), with further
program headers as needed. The layouts put `ro_tbl` (the bytes `1` to `8`) at `0x20300` and further
tables `extra`, in the order given.

Accepted, folded (`rodataFold`): an EXACT alias (a second label at `0x20300`, the same 8 bytes), a
table CONTAINED in `ro_tbl`, a table that crosses its end (PARTIAL), and a longer table that starts inside
`ro_tbl` and ends after it. Rejected: the same overlaps without folding; different bytes in an overlap;
a table overlapping the code, a GOT slot, a relocated table, a `PT_TLS` or `PT_GNU_RELRO` range (strict),
an executable segment (strict); a relocated table at the address `0`, misaligned, or that wraps; a table at
`2 ^ 31` beside a relative word (accepted below it); a misaligned
table, a misaligned FOLDED alias, a table past its segment, a table that wraps, a writable segment. Unit
tests: `x64BytesAgree` on a containment and on a conflict.
-/

namespace NativeRustcX64.RodataFoldTest

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open NativeRustcX64

private def u16le (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n &&& 0xFF), UInt8.ofNat ((n >>> 8) &&& 0xFF)]

private def u32le (n : Nat) : List UInt8 :=
  u16le (n &&& 0xFFFF) ++ u16le ((n >>> 16) &&& 0xFFFF)

private def u64le (n : Nat) : List UInt8 :=
  u32le (n &&& 0xFFFFFFFF) ++ u32le ((n >>> 32) &&& 0xFFFFFFFF)

/-- A program header `(type, flags, vaddr, size)` with file offset `off`. -/
private def phdr (pType pFlags pOff pVaddr pSz : Nat) : List UInt8 :=
  u32le pType ++ u32le pFlags ++ u64le pOff ++ u64le pVaddr ++ u64le pVaddr ++
  u64le pSz ++ u64le pSz ++ u64le 0x1000

/-- The code at file offset `0x200` (`0x10200`), the read-only bytes at `0x300` (`0x20300`), then the
headers `extra` `(type, flags, vaddr, size)`, offset 0; before them all, the headers `front`
`(type, flags, offset, vaddr, size)`. -/
private def mkElf (codeBytes roBytes : List UInt8) (roFlags : Nat := 4)
    (extra : List (Nat × Nat × Nat × Nat) := []) (front : List (Nat × Nat × Nat × Nat × Nat) := []) : ByteArray :=
  let n := 3 + extra.length + front.length
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
    u16le 2 ++ u16le 0x3E ++ u32le 1 ++ u64le 0x10200 ++ u64le 64 ++ u64le 0 ++ u32le 0 ++
    u16le 64 ++ u16le 56 ++ u16le n ++ u16le 64 ++ u16le 0 ++ u16le 0
  let phs := (front.map fun (t, f, o, v, s) => phdr t f o v s).flatten ++
    phdr 1 5 0x200 0x10200 codeBytes.length ++ phdr 1 roFlags 0x300 0x20300 roBytes.length ++
    phdr 0x6474e551 6 0 0 0 ++ (extra.map fun (t, f, v, s) => phdr t f 0 v s).flatten
  let pad1 := List.replicate (0x200 - (64 + 56 * n)) (0 : UInt8)
  let pad2 := List.replicate (0x100 - codeBytes.length) (0 : UInt8)
  ⟨(ehdr ++ phs ++ pad1 ++ codeBytes ++ pad2 ++ roBytes).toArray⟩

/-- `leaq 0x100f9(%rip), %rax` at `0x10200` (`0x10207 + 0x100f9 = 0x20300`), then `retq`. -/
private def prog : Program :=
  [ .label "f",
    .instr (.regular .W64 .W64 (.lea .rax
      { base := some .rip, idx := none, disp := .sub (.label "ro_tbl") .after_current_instruction })),
    .instr (.regular .W64 .W64 .ret) ]

private def codeBytes : List UInt8 := [0x48, 0x8d, 0x05, 0xf9, 0x00, 0x01, 0x00, 0xc3]

/-- The read-only segment's bytes: `1` to `32`. -/
private def ro : List UInt8 := (List.range 32).map fun i => (i + 1).toUInt8

/-- `ro`'s bytes from offset `o`, `n` of them. -/
private def roAt (o n : Nat) : List UInt8 := (ro.drop o).take n

private def elf : ByteArray := mkElf codeBytes ro

/-- `ro_tbl` at `0x20300` and the tables `extra` `(label, bytes, address)`. -/
private def spec (extra : List (Label × List UInt8 × Nat)) (align : Label → Nat := fun _ => 1)
    (strict : Bool := false) (relro : List (Label × List RelroItem) := []) (header : Bool := false) :
    X64ElfSpec where
  codeFns := [("f", prog)]
  rodataSecs := ("ro_tbl", roAt 0 8) :: extra.map fun (l, bs, _) => (l, bs)
  gotSyms := []
  hiddenSyms := []
  rodataAlign := align
  rodataStrict := strict
  relroSecs := relro
  headerAtZero := header

private def lay (extra : List (Label × List UInt8 × Nat)) (fold : Bool := true)
    (got : List (Label × Nat) := []) (relro : List Nat := []) : X64ElfLayout where
  codeAddrs := [0x10200]
  instrSizes := [[7, 1]]
  rodataAddrs := 0x20300 :: extra.map (·.2.2)
  gotAddrs := got
  relroAddrs := relro
  rodataFold := fold

private def accepts (s : X64ElfSpec) (l : X64ElfLayout) (e : ByteArray := elf) : Bool :=
  (verifyX64Elf s e l).isOk

/-- The good cases, folded: exact alias, containment, crossing overlap, a longer table from inside. -/
private def exact : List (Label × List UInt8 × Nat) := [("alias", roAt 0 8, 0x20300)]
private def contained : List (Label × List UInt8 × Nat) := [("inner", roAt 2 4, 0x20302)]
private def crossing : List (Label × List UInt8 × Nat) := [("cross", roAt 4 8, 0x20304)]
private def longer : List (Label × List UInt8 × Nat) := [("long", roAt 6 20, 0x20306)]
/-- All of them at once, with a table contained in the longer one and an exact alias of it. -/
private def all : List (Label × List UInt8 × Nat) :=
  exact ++ contained ++ crossing ++ longer ++ [("deep", roAt 20 2, 0x20314), ("long2", roAt 6 20, 0x20306)]

theorem accepts_folded :
    accepts (spec exact) (lay exact) = true ∧ accepts (spec contained) (lay contained) = true ∧
    accepts (spec crossing) (lay crossing) = true ∧ accepts (spec longer) (lay longer) = true ∧
    accepts (spec all) (lay all) = true := by
  decide +kernel

/-- Without folding, every overlap is rejected, as before; a disjoint table is accepted. -/
theorem unfolded :
    accepts (spec exact) (lay exact (fold := false)) = false ∧
    accepts (spec contained) (lay contained (fold := false)) = false ∧
    accepts (spec crossing) (lay crossing (fold := false)) = false ∧
    accepts (spec [("apart", roAt 8 8, 0x20308)]) (lay [("apart", roAt 8 8, 0x20308)] (fold := false)) = true := by
  decide +kernel

/-- Different bytes in an overlap: a contained table and a crossing table whose bytes are not the
segment's (and so differ from `ro_tbl`'s where they overlap). -/
theorem rejects_conflict :
    accepts (spec [("inner", [3, 4, 5, 99], 0x20302)]) (lay [("inner", [3, 4, 5, 99], 0x20302)]) = false ∧
    accepts (spec [("cross", 99 :: roAt 5 7, 0x20304)]) (lay [("cross", 99 :: roAt 5 7, 0x20304)]) = false := by
  decide +kernel

/-- A table overlapping the code, a GOT slot or a relocated table is rejected, folded or not. -/
theorem rejects_overlap_other :
    accepts (spec [("t", codeBytes.take 4, 0x10200)]) (lay [("t", codeBytes.take 4, 0x10200)]) = false ∧
    accepts (spec []) (lay [] (got := [("g", 0x20300)])) = false ∧
    accepts (spec [] (relro := [("rt", [.bytes (roAt 4 4)])])) (lay [] (relro := [0x20304])) = false := by
  decide +kernel

/-- A strict spec rejects a table under a `PT_TLS` (type 7) or `PT_GNU_RELRO` range, and in an
executable segment; a spec that is not strict accepts them, as before. -/
theorem strict :
    accepts (spec [] (strict := true)) (lay []) (mkElf codeBytes ro (extra := [(7, 4, 0x20300, 8)])) = false ∧
    accepts (spec [] (strict := true)) (lay [])
      (mkElf codeBytes ro (extra := [(0x6474e552, 4, 0x20300, 8)])) = false ∧
    accepts (spec [] (strict := true)) (lay []) (mkElf codeBytes ro (roFlags := 5)) = false ∧
    accepts (spec []) (lay []) (mkElf codeBytes ro (extra := [(7, 4, 0x20300, 8)])) = true ∧
    accepts (spec []) (lay []) (mkElf codeBytes ro (roFlags := 5)) = true ∧
    accepts (spec all (strict := true)) (lay all) = true := by
  decide +kernel

/-- Alignment: 8 accepts `ro_tbl` at `0x20300`; a table at `0x20304`, and a FOLDED alias there of a
table at the same address, are rejected; an alignment that does not divide 4096, or zero, is rejected. -/
theorem alignment :
    accepts (spec [] (align := fun _ => 8)) (lay []) = true ∧
    accepts (spec crossing (align := fun _ => 8)) (lay crossing) = false ∧
    accepts (spec [("a", roAt 4 4, 0x20304), ("b", roAt 4 4, 0x20304)] (align := fun l => if l = "b" then 8 else 1))
      (lay [("a", roAt 4 4, 0x20304), ("b", roAt 4 4, 0x20304)]) = false ∧
    accepts (spec [("a", roAt 4 4, 0x20304), ("b", roAt 4 4, 0x20304)] (align := fun l => if l = "b" then 4 else 1))
      (lay [("a", roAt 4 4, 0x20304), ("b", roAt 4 4, 0x20304)]) = true ∧
    accepts (spec [] (align := fun _ => 3)) (lay []) = false ∧
    accepts (spec [] (align := fun _ => 0)) (lay []) = false := by
  decide +kernel

/-- The place of a relocated table (`x64RelroPlaceCheck`), `rt` with the segment's bytes at `0x20308`, `ro_tbl` aligned
to `1`: accepted at the alignment 8; refused where its alignment is 16 (misaligned); refused at the address `0`, in a
file that maps the same bytes there, which every other check accepts: with the table at `0` as a read-only one, the same
file passes. -/
private def relroAlign (n : Nat) : Label → Nat := fun l => if l = "rt" then n else 1

/-- The read-only segment at `0x20300` and, at the address `0`, the file's own start: `off` the offset of the bytes. -/
private def elf0 : ByteArray := mkElf codeBytes ro (extra := [(1, 4, 0, 64)])

theorem relroPlace :
    accepts (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [0x20308])) = true ∧
    accepts (spec [] (align := relroAlign 16) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [0x20308])) = false ∧
    accepts (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (elf0.data.toList.take 8)])]))
      (lay [] (relro := [0])) elf0 = false ∧
    accepts (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [2 ^ 64 - 8])) = false ∧
    accepts (spec [("t", elf0.data.toList.take 8, 0)]) (lay [("t", elf0.data.toList.take 8, 0)]) elf0 = true := by
  decide +kernel

/-- The refusals are `x64RelroPlaceCheck`'s: it accepts the first layout and refuses the two others.
The last two: an aligned table of 8 bytes that reaches `2 ^ 64` is refused, one that ends 8 bytes before it is not. -/
theorem relroPlace_check :
    (x64RelroPlaceCheck (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [0x20308]))).isOk = true ∧
    (x64RelroPlaceCheck (spec [] (align := relroAlign 16) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [0x20308]))).isOk = false ∧
    (x64RelroPlaceCheck (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [0]))).isOk = false ∧
    (x64RelroPlaceCheck (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [2 ^ 64 - 8]))).isOk = false ∧
    (x64RelroPlaceCheck (spec [] (align := relroAlign 8) (relro := [("rt", [.bytes (roAt 8 8)])]))
      (lay [] (relro := [2 ^ 64 - 16]))).isOk = true := by
  decide +kernel

/-- The segment's bytes with the relative word `ro_tbl - rt` (`-8`) at `0x20308`, and 8 bytes at `far` (the file's own
start). -/
private def elfRel (far : Nat) : ByteArray :=
  mkElf codeBytes (roAt 0 8 ++ [0xf8, 0xff, 0xff, 0xff] ++ ro.drop 12) (extra := [(1, 4, far, 8)])

/-- The read-only table `far` of 8 bytes at `a`, the file's start. -/
private def farTbl (a : Nat) : List (Label × List UInt8 × Nat) := [("far", (elfRel a).data.toList.take 8, a)]

private def relWord : List (Label × List RelroItem) := [("rt", [.rel32 "ro_tbl"])]

private def relBytes : List (Label × List RelroItem) := [("rt", [.bytes [0xf8, 0xff, 0xff, 0xff]])]

/-- The relative words' range (`x64Low31Check`): a file with a relative word is accepted where its last table is in the
page before `2 ^ 31`, and refused where it is at `2 ^ 31`. The second file passes where the word is stated as bytes, so
the refusal is this check's. -/
theorem low31 :
    accepts (spec (farTbl 0x7ffff000) (relro := relWord)) (lay (farTbl 0x7ffff000) (relro := [0x20308]))
      (elfRel 0x7ffff000) = true ∧
    accepts (spec (farTbl 0x80000000) (relro := relWord)) (lay (farTbl 0x80000000) (relro := [0x20308]))
      (elfRel 0x80000000) = false ∧
    accepts (spec (farTbl 0x80000000) (relro := relBytes)) (lay (farTbl 0x80000000) (relro := [0x20308]))
      (elfRel 0x80000000) = true := by
  decide +kernel

/-- The bound of `x64Low31Check` is on a section's end: 8 bytes that end at `2 ^ 31 - 1` pass, at `2 ^ 31` they do not.
The section that its error names is the first of `x64Low31Sections` past the bound, here `far`. -/
theorem low31_bound :
    (x64Low31Check (spec (farTbl 0x7ffffff7) (relro := relWord))
      (lay (farTbl 0x7ffffff7) (relro := [0x20308]))).isOk = true ∧
    (x64Low31Check (spec (farTbl 0x7ffffff8) (relro := relWord))
      (lay (farTbl 0x7ffffff8) (relro := [0x20308]))).isOk = false ∧
    ((x64Low31Sections (spec (farTbl 0x80000000) (relro := relWord))
      (lay (farTbl 0x80000000) (relro := [0x20308]))).find? fun t => !decide (t.2.1 + t.2.2 < 2 ^ 31)) =
      some ("far", 0x80000000, 8) := by
  decide +kernel

/-- The image's first byte (`x64ImageBaseCheck`): with `headerAtZero`, a file whose first `PT_LOAD` maps its start, the 64
bytes of the ELF header, at the address `0` is accepted. Refused: no `PT_LOAD` at `0`; one there that is not the first;
one of 63 bytes; one at `0x1000`. Without the flag, the first of these passes. -/
theorem header :
    accepts (spec [] (header := true)) (lay []) (mkElf codeBytes ro (front := [(1, 4, 0, 0, 64)])) = true ∧
    accepts (spec [] (header := true)) (lay []) = false ∧
    accepts (spec [] (header := true)) (lay []) elf0 = false ∧
    accepts (spec [] (header := true)) (lay []) (mkElf codeBytes ro (front := [(1, 4, 0, 0, 63)])) = false ∧
    accepts (spec [] (header := true)) (lay []) (mkElf codeBytes ro (front := [(1, 4, 0, 0x1000, 64)])) = false ∧
    accepts (spec []) (lay []) = true := by
  decide +kernel

/-- Each of the three other files passes without the flag, so the refusals are `x64ImageBaseCheck`'s. -/
theorem header_only :
    accepts (spec []) (lay []) elf0 = true ∧
    accepts (spec []) (lay []) (mkElf codeBytes ro (front := [(1, 4, 0, 0, 63)])) = true ∧
    accepts (spec []) (lay []) (mkElf codeBytes ro (front := [(1, 4, 0, 0x1000, 64)])) = true := by
  decide +kernel

/-- `x64HeaderAtZero` with the program headers `ps`. -/
private def headerAt (ps : List Phdr) : Bool :=
  match parse elf with
  | .ok f => x64HeaderAtZero { f with phdrs := ps }
  | .error _ => false

/-- The first `PT_LOAD` must map the file from its offset `0` (another check refuses such a file already). -/
theorem header_offset :
    headerAt [⟨PT_LOAD, 4, 0, 0, 64, 64⟩] = true ∧ headerAt [⟨PT_LOAD, 4, 8, 0, 64, 64⟩] = false ∧
    headerAt [] = false := by
  decide +kernel

/-- One static of 4 bytes, `s`, with the alignment `n`. -/
private def dataSpec (n : Nat) : X64ElfSpec :=
  { spec [] with dataSecs := [("s", [.bytes [2, 1, 1, 0]])], dataAlign := fun l => if l = "s" then n else 1 }

/-- The alignment of a static (`x64DataAlignCheck`): one at `0x40004` passes at the alignments 1 and 4, and one at
`0x40008` at 8; refused at 8 (misaligned), 3 (no divisor of 4096) and 0. One at the address `0` is
refused too. On the check itself: `parse` takes no writable segment in this file, an `ET_EXEC` without section headers.
That an accepted file passes it is `verifyX64Elf_dataAlign` and `verifyX64Elf_dataPos`. -/
theorem dataAlign :
    (x64DataAlignCheck (dataSpec 1) { lay [] with dataAddrs := [0x40004] }).isOk = true ∧
    (x64DataAlignCheck (dataSpec 4) { lay [] with dataAddrs := [0x40004] }).isOk = true ∧
    (x64DataAlignCheck (dataSpec 8) { lay [] with dataAddrs := [0x40008] }).isOk = true ∧
    (x64DataAlignCheck (dataSpec 8) { lay [] with dataAddrs := [0x40004] }).isOk = false ∧
    (x64DataAlignCheck (dataSpec 3) { lay [] with dataAddrs := [0x40002] }).isOk = false ∧
    (x64DataAlignCheck (dataSpec 0) { lay [] with dataAddrs := [0x40004] }).isOk = false ∧
    (x64DataAlignCheck (dataSpec 1) { lay [] with dataAddrs := [0] }).isOk = false := by
  decide +kernel

/-- A table past its segment's end, a table that wraps, and a writable segment are rejected. -/
theorem bounds :
    accepts (spec [("past", roAt 28 4 ++ [0], 0x2031c)]) (lay [("past", roAt 28 4 ++ [0], 0x2031c)]) = false ∧
    accepts (spec [("wrap", [1, 2, 3, 4], 2 ^ 64 - 2)]) (lay [("wrap", [1, 2, 3, 4], 2 ^ 64 - 2)]) = false ∧
    accepts (spec all) (lay all) (mkElf codeBytes ro (roFlags := 6)) = false := by
  decide +kernel

/-- `x64BytesAgree` on a containment that agrees, and on one that does not. -/
theorem bytesAgree :
    x64BytesAgree 0 [1, 2, 3, 4] 1 [2, 3] = true ∧ x64BytesAgree 0 [1, 2, 3, 4] 1 [2, 9] = false ∧
    x64BytesAgree 2 [3, 4, 5] 0 [1, 2, 3, 4] = true ∧ x64BytesAgree 0 [1] 5 [7] = true := by
  decide +kernel

end NativeRustcX64.RodataFoldTest
