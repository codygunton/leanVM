module

public import Bridge.Elf.X64.BinaryBridge

/-!
# Kernel-checked tests of read-only tables that share bytes (`X64ElfSpec.shareRodata`)

A synthetic x86-64 `ET_EXEC` ELF64 file: one function `leaq ro_tbl(%rip), %rax; retq` at `0x10200`, and one read-only
segment of 32 bytes `[1, 2, …, 32]` at `0x20300`. The layouts put `ro_tbl` (the bytes `1` to `8`) at `0x20300` and
further tables, in the order given.

With the flag, a table may equal `ro_tbl`, lie in it, cross its end, or go on after it. Refused: the same layouts
without the flag; one byte that differs in the shared part; a table that shares a byte with the function or with a GOT
slot; tables in a writable segment.
-/

namespace NativeRustcX64.SharedTablesTest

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

/-- The code at file offset `0x200` (`0x10200`) and the read-only bytes at `0x300` (`0x20300`). -/
private def mkElf (codeBytes roBytes : List UInt8) (roFlags : Nat := 4) : ByteArray :=
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
    u16le 2 ++ u16le 0x3E ++ u32le 1 ++ u64le 0x10200 ++ u64le 64 ++ u64le 0 ++ u32le 0 ++
    u16le 64 ++ u16le 56 ++ u16le 3 ++ u16le 64 ++ u16le 0 ++ u16le 0
  let phs := phdr 1 5 0x200 0x10200 codeBytes.length ++ phdr 1 roFlags 0x300 0x20300 roBytes.length ++
    phdr 0x6474e551 6 0 0 0
  let pad1 := List.replicate (0x200 - (64 + 56 * 3)) (0 : UInt8)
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
private def spec (extra : List (Label × List UInt8 × Nat)) (share : Bool := true) : X64ElfSpec where
  codeFns := [("f", prog)]
  rodataSecs := ("ro_tbl", roAt 0 8) :: extra.map fun (l, bs, _) => (l, bs)
  gotSyms := []
  hiddenSyms := []
  shareRodata := share

private def lay (extra : List (Label × List UInt8 × Nat)) (got : List (Label × Nat) := []) : X64ElfLayout where
  codeAddrs := [0x10200]
  instrSizes := [[7, 1]]
  rodataAddrs := 0x20300 :: extra.map (·.2.2)
  gotAddrs := got

/-- A table of no bytes at `ro_tbl`'s address, before it in the list. -/
private def specFirst (share : Bool) : X64ElfSpec :=
  { spec [] share with rodataSecs := [("first", []), ("ro_tbl", roAt 0 8)] }

private def layFirst : X64ElfLayout := { lay [] with rodataAddrs := [0x20300, 0x20300] }

private def structural (extra : List (Label × List UInt8 × Nat)) (share : Bool := true)
    (got : List (Label × Nat) := []) : Bool :=
  (lay extra got).structuralOk (spec extra share)

private def accepts (extra : List (Label × List UInt8 × Nat)) (share : Bool := true) (e : ByteArray := elf) : Bool :=
  (verifyX64Elf (spec extra share) e (lay extra)).isOk

private def exact : List (Label × List UInt8 × Nat) := [("alias", roAt 0 8, 0x20300)]
private def contained : List (Label × List UInt8 × Nat) := [("inner", roAt 2 4, 0x20302)]
private def crossing : List (Label × List UInt8 × Nat) := [("cross", roAt 4 8, 0x20304)]
private def longer : List (Label × List UInt8 × Nat) := [("long", roAt 0 20, 0x20300)]
private def apart : List (Label × List UInt8 × Nat) := [("apart", roAt 8 8, 0x20308)]

/-- All of them at once, with a table in the longer one and a second label of it. -/
private def all : List (Label × List UInt8 × Nat) :=
  exact ++ contained ++ crossing ++ longer ++ [("deep", roAt 17 2, 0x20311), ("long2", roAt 0 20, 0x20300)]

theorem accepts_shared :
    accepts exact = true ∧ accepts contained = true ∧ accepts crossing = true ∧ accepts longer = true ∧
    accepts all = true ∧ accepts apart = true := by
  decide +kernel

/-- Without the flag, each layout with a shared byte is refused and the disjoint one accepted. -/
theorem refuses_without_flag :
    accepts exact false = false ∧ accepts contained false = false ∧ accepts crossing false = false ∧
    accepts longer false = false ∧ accepts all false = false ∧ accepts apart false = true := by
  decide +kernel

/-- Tables of no bytes and tables that touch: before `ro_tbl` in the list at its address, at its end, two at one
address, and a table from its end. Accepted without the flag and with it. -/
theorem accepts_empty_touching :
    ∀ share, (layFirst.structuralOk (specFirst share) = true) ∧
      accepts [("end", [], 0x20308)] share = true ∧
      accepts [("end", [], 0x20308), ("end2", [], 0x20308), ("next", roAt 8 8, 0x20308)] share = true ∧
      accepts apart share = true := by
  decide +kernel

/-- A table of no bytes after `ro_tbl` in the list at its address, or inside it: accepted only with the flag. -/
theorem empty_inside :
    (accepts [("same", [], 0x20300)] false = false ∧ accepts [("same", [], 0x20300)] = true) ∧
    accepts [("in", [], 0x20304)] false = false ∧ accepts [("in", [], 0x20304)] = true := by
  decide +kernel

/-- One byte that differs in the shared part: at the same address, inside, and across the end. The structural check
refuses it, before a byte of the file is read; the same tables without the changed byte pass it. -/
theorem refuses_conflict :
    structural [("alias", [1, 2, 3, 4, 5, 6, 7, 99], 0x20300)] = false ∧
    structural [("inner", [3, 99, 5, 6], 0x20302)] = false ∧
    structural [("cross", 99 :: roAt 5 7, 0x20304)] = false ∧
    structural [("long", roAt 0 7 ++ 99 :: roAt 8 12, 0x20300)] = false ∧
    structural (contained ++ [("late", [7, 99, 9], 0x20306)]) = false ∧
    structural exact = true ∧ structural contained = true ∧ structural crossing = true ∧ structural longer = true ∧
    structural (contained ++ [("late", [7, 8, 9], 0x20306)]) = true := by
  decide +kernel

/-- A table that shares a byte with the function is refused, though the bytes are the file's: at its start, at its end,
and as the end of a table that starts before it. -/
theorem refuses_code :
    accepts [("t", codeBytes.take 4, 0x10200)] = false ∧
    accepts [("t", codeBytes.drop 7, 0x10207)] = false ∧
    structural [("t", 0 :: codeBytes.take 1, 0x101ff)] = false ∧
    structural [("t", [0], 0x101ff)] = true := by
  decide +kernel

/-- A GOT slot that shares a byte with a table is refused: with `ro_tbl`, and with the part of a longer table that lies
after a table inside it. -/
theorem refuses_got :
    structural [] (got := [("g", 0x20300)]) = false ∧ structural contained (got := [("g", 0x20306)]) = false ∧
    structural (longer ++ [("deep", roAt 2 2, 0x20302)]) (got := [("g", 0x2030c)]) = false ∧
    structural (longer ++ [("deep", roAt 2 2, 0x20302)]) (got := [("g", 0x20314)]) = true := by
  decide +kernel

/-- In a writable segment, tables are refused, shared or not. -/
theorem refuses_writable :
    accepts exact (e := mkElf codeBytes ro (roFlags := 6)) = false ∧
    accepts apart (e := mkElf codeBytes ro (roFlags := 6)) = false := by
  decide +kernel

end NativeRustcX64.SharedTablesTest
