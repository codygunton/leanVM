module

public import Bridge.ProverAsm.Statement.Tables

/-!
# `tableAlign` at the Execute line's constants

Each alignment is the one the pinned assembly gives the label (`.p2align` of its `.rodata.cst16` or
`.rodata.cst32` section) and the one its aligned move needs, and the linked address is a multiple of it:

- `segments::run`'s `.LCPI485_0` to `.LCPI485_2`: `.rodata.cst16`, `.p2align 4`, read by `vmovdqa` into
  an `xmm` register; linked at `0x1731e0`, `0x173300`, `0x173110`.
- `isa::keccak::place_value`'s `.LCPI195_0`: `.rodata.cst32`, `.p2align 5`, read by `vmovdqa` into a
  `ymm` register; linked at `0x173900`.
- `clmul`'s `.LCPI1155_1` to `.LCPI1155_3`: `.rodata.cst16`, read by `vmovdqa` into an `xmm` register;
  linked at `0x173280`, `0x173290`, `0x1732a0`. They are in `tableAlign`'s 16-byte list once.
-/

namespace ProverAsm.Statement

example : tableAlign ".LCPI485_0" = 16 := by decide
example : tableAlign ".LCPI485_1" = 16 := by decide
example : tableAlign ".LCPI485_2" = 16 := by decide
example : tableAlign ".LCPI195_0" = 32 := by decide
example : tableAlign ".LCPI1155_1" = 16 := by decide
example : tableAlign ".LCPI1155_2" = 16 := by decide
example : tableAlign ".LCPI1155_3" = 16 := by decide

end ProverAsm.Statement
