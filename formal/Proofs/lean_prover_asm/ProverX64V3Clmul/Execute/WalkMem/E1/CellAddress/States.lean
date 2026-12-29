module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Note

/-!
# `walk::<Mem>`'s `CellAddress` handler (x86-64): the walks' states

`RHint::CellAddress { ptr, cell }` (`execute.rs:1018`): `m.g_grow(cell)`, `m.g_pow(cell)` and
`m.put(ptr, g^cell)`, `Machine::g_grow`, `GPow::pow` and `Machine::put` inlined. Directives of
`ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `779` (`.LBB484_128`) | the entry: `cell = fp + cell` (`48(%rsp)` plus the hint's `u32` at `8`) in R12, its check |
| `784` | `cell ≥ MAX_CELLS`: `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`, back at `791` |
| `3107` (`.LBB484_522`) | `cell`'s stride not covered: `GPow::extend(704(%rsp), cell)`, back at `3112`, then `804` |
| `804` (`.LBB484_134`) | `g^cell = strides[cell / 64] · first[cell % 64]`; `ptr = fp + ptr` (the hint's `4`) and its check; `g^cell` staged at `1024(%rsp)` |
| `815` | `ptr ≥ MAX_CELLS`: `ExecError::new`, back at `822` |
| `845`, `3117` | the inlined put of `g^cell` at `ptr` (`putC`): its lookup, `Mem::grow`'s block |
| `242` (`.LBB484_26`) | the hint loop's next hint |

The panics (`panic_bounds_check`, back at `8090`) are stops. Every walk's states are `handlerS`
(`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- At a call or at a cut where nothing else is needed: the fixed regions alone. -/
def sNone : SState := handlerS [] [] [] []

/-- `cell % 64`, the first power's index (EBX `cell`). -/
def kLo : Sym := E4.Deref.kLoOf (.reg .rbx)

/-- At the product (`804`): RBP the `Mem`, R12 `cell / 64`, EBX `cell`; region `7` the hint (R14);
the error's `vmovdqa` slots `96(%rsp)` and `112(%rsp)` (region `0`'s `104`, `120`) 16-aligned. -/
def sProd : SState :=
  E1.sPowG .rbp .r12 kLo [40] [(.r14, .ptr 7 0)] [alignFactAt 0 104 16, alignFactAt 0 120 16]

end

end ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress
