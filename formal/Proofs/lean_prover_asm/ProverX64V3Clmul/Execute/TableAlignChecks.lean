module

public import Bridge.ProverAsm.Statement.Tables

/-!
# `tableAlign` at the constants of the combined alignment patch

Each new alignment is the one the pinned assembly gives the label (`.p2align` of its `.rodata.cst16` or
`.rodata.cst32` section) and the one its aligned move needs, and the linked address is a multiple of it. The
Execute line's: `segments::run`'s `.LCPI485_0` to `.LCPI485_2` (`.rodata.cst16`, `.p2align 4`, `vmovdqa` into an
`xmm` register; linked at `0x1731e0`, `0x173300`, `0x173110`) and `isa::keccak::place_value`'s `.LCPI195_0`
(`.rodata.cst32`, `.p2align 5`, `vmovdqa` into a `ymm` register; linked at `0x173900`); `clmul`'s `.LCPI1155_1` to
`.LCPI1155_3` stay in the 16-byte list once. The others are lane A's (the combined patch).
-/

namespace ProverAsm.Statement

example : tableAlign ".LCPI327_2" = 32 := by decide
example : tableAlign ".LCPI469_0" = 32 := by decide
example : tableAlign ".LCPI228_0" = 32 := by decide
example : tableAlign ".LCPI228_22" = 32 := by decide
example : tableAlign ".LCPI228_23" = 32 := by decide
example : tableAlign ".LCPI1159_8" = 32 := by decide
example : tableAlign ".LCPI195_0" = 32 := by decide
example : tableAlign ".LCPI327_5" = 16 := by decide
example : tableAlign ".LCPI228_3" = 16 := by decide
example : tableAlign ".LCPI1159_0" = 16 := by decide
example : tableAlign ".LCPI1159_1" = 16 := by decide
example : tableAlign ".LCPI1159_2" = 16 := by decide
example : tableAlign ".LCPI1159_3" = 16 := by decide
example : tableAlign ".LCPI1159_4" = 16 := by decide
example : tableAlign ".LCPI334_0" = 16 := by decide
example : tableAlign ".LCPI485_0" = 16 := by decide
example : tableAlign ".LCPI485_1" = 16 := by decide
example : tableAlign ".LCPI485_2" = 16 := by decide
-- unchanged neighbours (no reordering effect): the omitted vpand-only constants stay at 1, clmul's stay at 16
example : tableAlign ".LCPI1159_5" = 1 := by decide
example : tableAlign ".LCPI1159_6" = 1 := by decide
example : tableAlign ".LCPI1159_7" = 1 := by decide
example : tableAlign ".LCPI1159_9" = 1 := by decide
example : tableAlign ".LCPI1155_1" = 16 := by decide
example : tableAlign ".LCPI1155_2" = 16 := by decide
example : tableAlign ".LCPI1155_3" = 16 := by decide

end ProverAsm.Statement
