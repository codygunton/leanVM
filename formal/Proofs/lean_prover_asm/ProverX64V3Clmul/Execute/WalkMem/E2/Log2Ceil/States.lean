module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): the walks' states

`RHint::Log2Ceil { bits, dst, nbits, floor }` (`execute.rs:1138`):
`b = bits_base(m, fp, bits, nbits)?`, the word of the `nbits` cells' bits from `b` (bit `j` set when
`m.get(b + j)` is not zero), `cl = u128::BITS - (word - 1).leading_zeros()` (`0` for a word below
`2`), `m.put(at(fp, dst)?, g^max(cl, floor))`, `g_pow` and `Machine::put` inlined. Directives of
`ExecuteMem.code`:

| directive | what |
|---|---|
| `1086` (`.LBB484_183`) | the entry: `bits_base`'s tag; a frame run (`1233`), or a heap run: `cell_at`'s check, `heap_base::<Mem>` (back at `1100`) |
| `7094` (`.LBB484_1042`) | `OutOfMemory`: `.LBB484_1090`, `ExecError::new` (back at `7529`), then `7658` |
| `7510` (`.LBB484_1085`) | `heap_base`'s error staged at `464(%rsp)`: `ExecError::new` |
| `1241` (`.LBB484_204`) | the word's loop's setup: `used` in RDI, the pages in R8, `nbits` in R9, `b` in R10 |
| `1259` (`.LBB484_206`) | the loop's head, `j` in RCX, the word in RDX (low) and RAX (high): the cell `b + j` against `used` |
| `1263`, `1275` | the cell's page entry and address, or `Cell::UNWRITTEN` (both to `1282` with R11 the word's address) |
| `1282` (`.LBB484_211`) | bit `j` set if the word is not zero; `j + 1`, back at `1259` or on at `1116` |
| `1116` (`.LBB484_190`) | `cl` and `max(cl, floor)` in EBX; the destination's cell `fp + dst`: past `MAX_CELLS`, `1138`; else `1150` |
| `1150` (`.LBB484_194`) | `g_pow`'s loop (`1183`, `1159`), or `g^0` (`2357`); the word at `1024(%rsp)` (`2359`) |
| `2367` | the put (`putL`), its continuation the hint loop (`242`) |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The cell `b + j` (R11) as the loop computes it: `u32`. -/
def cellR : Sym := .un .trunc .W32 (.reg .r11)

/-- The cell's page entry: the pages' pointer (R8) plus `8 (cell >> 16)`. -/
def ptL : Sym := .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.bin .shr .W32 cellR (.lit 16)) (.lit 8))

/-- The cell's address in its page (region `5`). -/
def cellL : Sym := .bin .add .W64 (.load 5 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .r11)) (.lit 5))

/-- At the hit (`1263`): region `5` the page entry, `6` the cell's 32 bytes (`E3.cellEx`), both
read-only. -/
def sHitL : SState := handlerS [8, 32] [5, 6] [] [] [(ptL, 5, 0)]

/-- At the word's test (`1282`): region `5` the word's 24 bytes (R11), read-only. -/
def sCell : SState := handlerS [24] [5] [(.r11, .ptr 5 0)] []

/-- RBP the `Mem` (`1241`, `2359`). -/
def sMem : SState := handlerS [] [] [(.rbp, .ptr 2 0)] []

/-! ## The word's bit and `max(cl, floor)` -/

/-- Bit `6` of the bit's index `j` (RCX) is set: `j ≥ 64` below `128`. -/
def hiC : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 64)) (.lit 0)).not

/-- `1 << j`'s low word (`shlx`, the count masked to `6` bits). -/
def bitLo : Sym := .ite hiC (.lit 0) (.bin .shl .W64 (.lit 1) (.reg .rcx))

/-- `1 << j`'s high word (`shld`). -/
def bitHi : Sym :=
  .ite hiC (.bin .shl .W64 (.lit 1) (.reg .rcx)) (.tern .shld .W64 (.lit 0) (.lit 1) (.reg .rcx))

/-- `word - 1`'s low word (RDX the word's). -/
def loM1 : Sym := .bin .add .W64 (.lit 18446744073709551615) (.reg .rdx)

/-- `word - 1`'s high word (RAX the word's): its borrow from the low word. -/
def hiM1 : Sym :=
  .bin .add .W64 (.bin .add .W64 (.lit 18446744073709551615) (.reg .rax))
    (.ite (.cmp .addC .W64 (.lit 18446744073709551615) (.reg .rdx)) (.lit 1) (.lit 0))

/-- `(word - 1).leading_zeros()` of the `u128`. -/
def clzS : Sym :=
  .ite (SBool.cmp .eq .W64 (.bin .and .W64 hiM1 hiM1) (.lit 0)).not
    (.un .trunc .W32 (.un .clz .W64 hiM1)) (.bin .add .W32 (.lit 64) (.un .clz .W64 loM1))

/-- `cl = 128 - clz`. -/
def clS : Sym := .bin .sub .W32 (.lit 128) clzS

/-- `floor` (the hint's `12`, region `5`). -/
def flS : Sym := .load 5 12 4

/-- `floor > cl` (`cmova`). -/
def flGtC : SBool := (SBool.cmp .ult .W32 flS clS).not.and (SBool.cmp .eq .W32 flS clS).not

/-- The word is below `2` (`cmp $2, %rdx; sbb $0, %rax`). -/
def smallC : SBool :=
  (SBool.cmp .ult .W64 (.reg .rdx) (.lit 2)).ite (.cmp (.sbbC true) .W64 (.reg .rax) (.lit 0))
    (.cmp (.sbbC false) .W64 (.reg .rax) (.lit 0))

/-- **`max(cl, floor)`** in EBX at `1150`. -/
def muS : Sym := .ite smallC flS (.un .trunc .W32 (.ite flGtC flS clS))

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil
