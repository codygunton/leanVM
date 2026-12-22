module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the walks' states

`RHint::BitDecompose { value, bits, nbits }` (`execute.rs:1159`): `assert!(nbits <= 192)`,
`v = m.get(at(fp, value)?)`, `bb = bits_base(m, fp, bits, nbits)?`, then
`m.put(bb + j, word_bit(v, j))` for `j < nbits`, `Machine::put` inlined in the loop. Directives
of `ExecuteMem.code`:

| directive | what |
|---|---|
| `484` (`.LBB484_71`) | the entry: the assert (`8061`, `panic_fmt`), the value's cell `fp + value` |
| `491` | past `MAX_CELLS`: `ExecError::new`, back at `498`, then the error exit `7658` |
| `503` (`.LBB484_76`) | `Mem::get`: below `used`, `507`, the page's lookup; else `1720` |
| `507`, `1720` | the word (the cell's, or `Cell::UNWRITTEN`'s) to `112`/`96(%rsp)`; `bits_base` |
| `1743` | back from `heap_base::<Mem>` (`1742`): its error (`7551`) or the run's check |
| `7096`, `7551` | the run's `OutOfMemory`, `heap_base`'s error: `ExecError::new`, back at `7571` |
| `2100` (`.LBB484_345`) | the bits' base at `1408(%rsp)`, `nbits` at `720(%rsp)`; `nbits = 0`: `242` |
| `2109` (`.LBB484_347`) | the loop's head, `j` in RBP: the bit; `Mem::grow` (`2189`, back at `2190`) |
| `2130` (`.LBB484_349`) | the cell's lookup, its state: `Mem::conflict` (`2172`, back at `2173`), the store, `Mem::spread` (`2197`, back at `2198`), then `2109` or `242` |

Every walk's state is `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then
the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- At the entry (`484`, and `503`): region `5` the hint (R14, read-only), RBP the `Mem`. -/
def sEnt : SState := handlerS [40] [5] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)] []

/-- The fixed regions alone. -/
def sNone : SState := handlerS [] [] [] []

/-- The hint alone (region `5`, R14). -/
def sHint : SState := handlerS [40] [5] [(.r14, .ptr 5 0)] []

/-- A cell `r`'s page, `r >> 16` in 32 bits. -/
def pageS (r : Reg64) : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)

/-- The page table's entry of the cell in `r`: the table's pointer (`8` of the `Mem`) plus
`8 (r >> 16)`. -/
def entryA (r : Reg64) : Sym := .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (pageS r) (.lit 8))

/-- The cell `r`'s address in its page (region `pr`): `32 (r & 0xFFFF)` past the page. -/
def cellA (pr : Nat) (r : Reg64) : Sym :=
  .bin .add .W64 (.load pr 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg r)) (.lit 5))

/-- The `vmovdqa` slots: `112(%rsp)` and `144(%rsp)` (region `0`'s `120` and `152`) are
16-aligned, RSP `R` being so. -/
def alignW : List (Sym × Nat) := [alignFactAt 0 120 16, alignFactAt 0 152 16]

/-- At `507`, the value's cell below `used`: region `5` the page's entry, `6` the cell's 32 bytes
(`E3.cellEx`), `7` the hint, `8` `Cell::UNWRITTEN`'s 24 bytes (the `cmove`'s other side), all
read-only. -/
def s507 : SState :=
  handlerS [8, 32, 40, 24] [5, 6, 7, 8] [(.r14, .ptr 7 0), (.rbp, .ptr 2 0)] []
    [(entryA .rax, 5, 0), (cellA 5 .rax, 6, 0)] [(WalkMem.zeroWordLabel, 8)] alignW

/-- At `1720`, the value's cell past `used`: region `5` the hint, `6` `Cell::UNWRITTEN`'s 24
bytes. -/
def s1720 : SState :=
  handlerS [40, 24] [5, 6] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)] [] [] [(WalkMem.zeroWordLabel, 6)]
    alignW

/-- The bit's lane, `j >> 6` in 32 bits (`j` in RBP). -/
def laneS : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .rbp)) (.lit 6)

/-- At the loop's head (`2109`): the lane below `3`, the `vmovdqa` slots aligned. -/
def s2109 : SState := handlerS [] [] [] [] [] [] ((laneS, 3) :: alignW)

/-- At the lookup (`2130`): R13 the `Mem`, R15 the cell; region `5` the page's entry (read-only),
`6` the cell's 32 bytes. -/
def s2130 : SState :=
  handlerS [8, 32] [5] [(.r13, .ptr 2 0)] [] [(entryA .r15, 5, 0), (cellA 5 .r15, 6, 0)]

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
