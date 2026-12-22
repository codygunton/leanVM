module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the walks' states

`Op::Jump { oc, od, of }` (`execute.rs:1365`): the three cells `at(fp, oc)?`, `at(fp, od)?`,
`at(fp, of)?`, their reads (each word in `K`), the `Jrow` push, then a taken jump's logarithms.
Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `3590` (`.LBB484_595`) | the entry: RSI the program, EDX the pc; `ac = fp + oc` (R9) in R14, its check against `MAX_CELLS` |
| `3597` | `ac ≥ MAX_CELLS`: `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`, back at `3603` |
| `3603` | the error's `Ok` niche test; `.LBB484_1038` copies the error to the result, then `7658` |
| `3610` (`.LBB484_599`) | `ad = fp + od` (EBX) in RBX, its check |
| `3615` | `ad ≥ MAX_CELLS`: `ExecError::new`, back at `3621`; `.LBB484_1153` copies, `7658` |
| `3628` (`.LBB484_603`) | `af = fp + of` (R8) in R8, its check; in range: `112(%rsp)` `af`, then `3806` |
| `3795` (`.LBB484_635`) | `af ≥ MAX_CELLS`: `ExecError::new`, back at `3801`; `.LBB484_1048` copies, `7658` |
| `3806` (`.LBB484_638`) | the three in range: the reads |

Every walk's states are `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then
the extra ones.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- No extra region. -/
def sNone : SState := handlerS [] [] [] []

/-- No extra region, RDI the `Mem` (after a read, at its `K` test). -/
def sMa : SState := handlerS [] [] [(.rdi, .ptr 2 0)] []

/-- No extra region, the error's slot `144` 16-aligned (`vmovaps`, after `ExecError::new`); as
`E4.Deref.errRetS true`. -/
def sAl : SState := handlerS [] [] [] [] [] [] [alignFactAt 0 152 16]

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
