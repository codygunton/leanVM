module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): the walks' states

`RHint::BitDecomposeExp { value, bits, nbits }` (`execute.rs:1167`):
`x = in_k(m.get(at(fp, value)?))?`, `n = bounded_dlog(x, nbits)?`,
`bb = bits_base(m, fp, bits, nbits)?`, then `m.put(bb + j, (n >> j) & 1)` for `j < nbits`,
`Machine::put` inlined in the loop. Directives of `ExecuteMem.code`:

| directive | what |
|---|---|
| `1055` (`.LBB484_176`) | the entry: the value's cell `fp + value` |
| `1060` | past `MAX_CELLS`: `ExecError::new`, back at `1067`, then the error exit `7658` |
| `1072` (`.LBB484_180`) | `Mem::get`: below `used`, `1076`, the page's lookup; else `1639` |
| `1076`, `1639` | the word (the cell's, or `Cell::UNWRITTEN`'s): its high lanes not `0`, `7138`; else `bounded_dlog` into `752(%rsp)` (`1655`, back at `1656`) |
| `7138` (`.LBB484_1050`) | `NotInK`: `ExecError::new` (`7151`), then `.LBB484_1092` to `7658` |
| `1656` | `bounded_dlog`'s `None`: `7217`; else `n` to `112`/`96(%rsp)`, `bits_base`: a frame run's check, or `1666` |
| `7217` (`.LBB484_1057`) | `NotAGPower`: `ExecError::new` (`7227`), then `.LBB484_1098` to `7658` |
| `1666` | a heap run: `cell_at`'s check, `heap_base::<Mem>` (`1673`) |
| `7103` | the run's `OutOfMemory`: `.LBB484_1096`, `ExecError::new` (`7628`), `.LBB484_1028` to `7658` |
| `2211` (`.LBB484_364`) | the bits' base at `1400(%rsp)`; `nbits = 0`: `242` |
| `2220` (`.LBB484_366`) | the loop's head, `j` in R14: the bit; `Mem::grow` (`2295`, back at `2296`) |
| `2236` (`.LBB484_367`) | the cell's lookup, its state: `Mem::conflict` (`2278`), the store, `Mem::spread`, then `2220` or `242` |

Every walk's state is `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then
the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (ptA cellA sLook)

@[expose] public section

/-- At `1645`, past `Mem::get`'s `cmove`: region `5` the word's 24 bytes (RAX: the cell's, or
`Cell::UNWRITTEN`'s), `6` the hint, both read-only. -/
def sWord : SState :=
  handlerS [24, 40] [5, 6] [(.rax, .ptr 5 0), (.r14, .ptr 6 0), (.rbp, .ptr 2 0)] []

/-- The fixed regions, the `vmovdqa`/`vmovaps` slots aligned (`BitDecompose.alignW`). -/
def sAlign : SState := handlerS [] [] [] [] [] [] BitDecompose.alignW

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
