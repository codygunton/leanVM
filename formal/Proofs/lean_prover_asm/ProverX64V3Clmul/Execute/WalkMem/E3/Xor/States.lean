module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the walks' states

`Op::Xor { a, b, c }` and `Op::Mul { a, b, c }` share one handler (`execute.rs:1262`): the three
cells `at(fp, a)?`, `at(fp, b)?`, `at(fp, c)?`, a `Mul`'s back-solve, the reads of `a` and `b`, the
result's `put_counted`, the `Xrow` push on the `Xor` or `Mul` table. Directives of
`ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `3290` (`.LBB484_548`) | the entry: RSI the program, EDX the pc; `aa = fp + a` (R9) in R14, its check against `MAX_CELLS` |
| `3297` | `aa ≥ MAX_CELLS`: `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`, back at `3303` |
| `3303` | the error's `Ok` niche test; `.LBB484_1068` copies the error to the result, then `7658` |
| `3311` (`.LBB484_552`) | `ab = fp + b` (EBX) in R13, its check |
| `3316` | `ab ≥ MAX_CELLS`: `ExecError::new`, back at `3322`; `.LBB484_1041`, `_1066` copy, `7658` |
| `3329` (`.LBB484_556`) | `ac = fp + c` (R8) in R8, its check |
| `3333` | `ac ≥ MAX_CELLS`: `ExecError::new`, back at `3338`; `.LBB484_1070` copies, `7658` |
| `3342` (`.LBB484_559`) | the three in range: `used`, the op's tag (R15B: `Xor` `0`), a `Mul`'s back-solve tests |

Every walk's states are `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then
the extra ones.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- No extra region. -/
def sNone : SState := handlerS [] [] [] []

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
