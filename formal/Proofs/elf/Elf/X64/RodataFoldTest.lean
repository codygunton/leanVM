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
an executable segment (strict); a misaligned table, a misaligned FOLDED alias, a table past its segment,
a table that wraps, a writable segment. Unit tests: `x64BytesAgree` on a containment and on a conflict.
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
headers `extra` `(type, flags, vaddr, size)`, offset 0. -/
private def mkElf (codeBytes roBytes : List UInt8) (roFlags : Nat := 4)
    (extra : List (Nat × Nat × Nat × Nat) := []) : ByteArray :=
  let n := 3 + extra.length
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
    u16le 2 ++ u16le 0x3E ++ u32le 1 ++ u64le 0x10200 ++ u64le 64 ++ u64le 0 ++ u32le 0 ++
    u16le 64 ++ u16le 56 ++ u16le n ++ u16le 64 ++ u16le 0 ++ u16le 0
  let phs := phdr 1 5 0x200 0x10200 codeBytes.length ++ phdr 1 roFlags 0x300 0x20300 roBytes.length ++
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
    (strict : Bool := false) (relro : List (Label × List RelroItem) := []) : X64ElfSpec where
  codeFns := [("f", prog)]
  rodataSecs := ("ro_tbl", roAt 0 8) :: extra.map fun (l, bs, _) => (l, bs)
  gotSyms := []
  hiddenSyms := []
  rodataAlign := align
  rodataStrict := strict
  relroSecs := relro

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
