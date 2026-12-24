module

public import Bridge.ProverAsm.Statement.Tables

/-!
# `skip_sums`' claim closure: its read-only constants (x86-64)

Closure1's constants `.LCPI236_1` to `.LCPI236_15`, which its contract states (`SkipConstsAt`,
`Contract.lean`), apart from the contract so that `dump-tables` (`cli/DumpTables.lean`) prints them
for `rodata.sh --check` without the code's ingestion.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

/-- The label `.LCPI236_<n>` (`n` from `1` to `15`): Closure1's read-only constants. -/
def lcpi : Nat → Label
  | 1 => ".LCPI236_1" | 2 => ".LCPI236_2" | 3 => ".LCPI236_3" | 4 => ".LCPI236_4"
  | 5 => ".LCPI236_5" | 6 => ".LCPI236_6" | 7 => ".LCPI236_7" | 8 => ".LCPI236_8"
  | 9 => ".LCPI236_9" | 10 => ".LCPI236_10" | 11 => ".LCPI236_11" | 12 => ".LCPI236_12"
  | 13 => ".LCPI236_13" | 14 => ".LCPI236_14" | _ => ".LCPI236_15"

/-- The bytes of `.LCPI236_<n>` (`n` from `1` to `15`): the 32-byte nibble tables, two copies of
16 bytes, and the broadcast constants `5`, `10` (two bytes) and `15` (one). -/
def lcpiBytes : Nat → List UInt8
  | 1 => let h : List UInt8 := [0, 11, 242, 249, 10, 1, 248, 243, 12, 7, 254, 245, 6, 13, 244, 255]; h ++ h
  | 2 => let h : List UInt8 := [0, 218, 158, 68, 110, 180, 240, 42, 70, 156, 216, 2, 40, 242, 182, 108]; h ++ h
  | 3 => let h : List UInt8 := [0, 220, 126, 162, 84, 136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10]; h ++ h
  | 4 => let h : List UInt8 := [0, 200, 112, 184, 134, 78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40]; h ++ h
  | 5 => [255, 0]
  | 6 => let h : List UInt8 := [0, 197, 121, 188, 78, 139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134]; h ++ h
  | 7 => let h : List UInt8 := [0, 87, 28, 75, 190, 233, 162, 245, 82, 5, 78, 25, 236, 187, 240, 167]; h ++ h
  | 8 => let h : List UInt8 := [0, 124, 158, 226, 20, 104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202]; h ++ h
  | 9 => let h : List UInt8 := [0, 252, 87, 171, 115, 143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82]; h ++ h
  | 10 => [0, 255]
  | 11 => let h : List UInt8 := [0, 64, 127, 63, 75, 11, 52, 116, 114, 50, 13, 77, 57, 121, 70, 6]; h ++ h
  | 12 => let h : List UInt8 := [0, 83, 29, 78, 4, 87, 25, 74, 120, 43, 101, 54, 124, 47, 97, 50]; h ++ h
  | 13 => let h : List UInt8 := [0, 9, 16, 25, 31, 22, 15, 6, 33, 40, 49, 56, 62, 55, 46, 39]; h ++ h
  | 14 => let h : List UInt8 := [0, 76, 119, 59, 24, 84, 111, 35, 129, 205, 246, 186, 153, 213, 238, 162]; h ++ h
  | 15 => [15]
  | _ => []

/-- The constants' numbers. -/
def lcpiNs : List Nat := List.range' 1 15

/-- The constants as a table list (`TablesAt`'s form), which `rodata.sh --check` compares with the
assembly's `.LCPI236_*`. -/
def skipTables : List (Label × List UInt8) := lcpiNs.map fun n ↦ (lcpi n, lcpiBytes n)

/-- The alignment `SkipConstsAt` states of a constant: `32` for the 32-byte ones (`vmovdqa`), else
`1`. `dump-tables` prints it in place of `tableAlign`. -/
def skipTableAlign (l : Label) : Nat :=
  if ((skipTables.lookup l).map List.length) = some 32 then 32 else 1

end

end ProverX64V3Clmul.KeccakGkr.Skip
