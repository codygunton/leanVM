module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): the walks' states

`RHint::WindowsExp { value, dest, at, start, width, count }` (`execute.rs:1179`):
`assert!(start + width · count <= 192)`, `v = m.get(at(fp, value)?)`,
`bb = bits_base(m, fp, dest, at.saturating_add(count))?`, then for `i < count` the window
`n = Σ_{j < width} word_bit(v, start + i · width + j) << j` and `m.put(bb + at + i, g^n)`, with
`g_pow` and `Machine::put` inlined. Directives of `ExecuteMem.code`:

| directive | what |
|---|---|
| `446` (`.LBB484_63`) | the entry: the assert (`8071`, `panic_fmt`), the value's cell `fp + value` |
| `458` | past `MAX_CELLS`: `ExecError::new`, back at `465`, then the error exit `7658` |
| `470` (`.LBB484_68`) | `Mem::get`: below `used`, `474`, the page's lookup; else `1683` |
| `1689` | past the `cmove`: the word's lanes `0`, `1` to `112(%rsp)`, lane `2` in RBX; `bits_base` of `at + count` (saturated): a heap run (`1701`) or a frame run (`7099` past `MAX_CELLS`, else `1921`) |
| `1701` | a heap run: `cell_at`'s check (`7099`), `heap_base::<Mem>` (back at `1710`) |
| `1710` | `heap_base`'s error (`.LBB484_1087`, `7530`), `run_at`'s check (`7099`), or `1921` |
| `7099` (`.LBB484_1044`) | `OutOfMemory`: `ExecError::new` (back at `7550`), then `7658` |
| `1921` (`.LBB484_315`) | `count = 0`: `242`; else `count` to `424(%rsp)`, `bb` to `720(%rsp)`, R14 `0` |
| `1927` (`.LBB484_317`) | the windows' head, `i` in R14: `width = 0`, `2007`; else `1938` |
| `1938` (`.LBB484_319`) | the window's bits' head, `j` in ESI: the bit `start + i · width + j` (its bound's panic `8079`) |
| `1988` (`.LBB484_324`), `1964` (`.LBB484_323`) | `g^n`: square-and-multiply, the result in RBP |
| `2007` (`.LBB484_328`) | the cell `bb + at + i` in R15, the word `g^n` at `1024(%rsp)`: the put (`putW`) |
| `2050`, `2088` | the put's continuations: `i + 1`; below `count`, `1927`; else `242` |

Every walk's state is `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then
the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Past the `cmove` (`1689`): region `5` the word's 24 bytes (RAX), `6` the hint (R14), both
read-only, RBP the `Mem`; the `vmovdqa` slots aligned. -/
def sWord : SState :=
  handlerS [24, 40] [5, 6] [(.rax, .ptr 5 0), (.r14, .ptr 6 0), (.rbp, .ptr 2 0)] [] [] []
    BitDecompose.alignW

/-- The hint through slot `96` (region `5`, read-only), the `vmovdqa` slots aligned. -/
def sLoop : SState :=
  handlerS [40] [5] [] [⟨0, 104, 8, .ptr 5 0⟩] [] [] BitDecompose.alignW

/-- The window's bit `start + i · width + j` (R9 `start + i · width`, ESI `j`), `u32`. -/
def idxS : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r9) (.reg .rsi))

/-- The bit's lane, `idx >> 6`. -/
def laneW : Sym := .bin .shr .W32 idxS (.lit 6)

/-- At the window's bits' head (`1938`): as `sLoop`, the lane below `3`. -/
def sBit : SState :=
  handlerS [40] [5] [] [⟨0, 104, 8, .ptr 5 0⟩] [] [] ((laneW, 3) :: BitDecompose.alignW)

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
