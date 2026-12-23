module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Note

/-!
# `walk::<Mem>`'s `FrameAddress` handler (x86-64): the walks' states

`RHint::FrameAddress { offset }` (`execute.rs:1015`): `m.g_note(at(fp, offset)?)`, `Machine::g_note`
and `GPow::note` (`hints.rs:171`) inlined. Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `374` (`.LBB484_50`) | the entry: `K = fp + offset` (`48(%rsp)` plus the hint's `u32` at `4`) in R15, its check |
| `379` | `K ≥ MAX_CELLS`: `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`, back at `386` |
| `386` | the error's `Ok` niche test; `.LBB484_1040` copies the error to the result, then `7658` |
| `3095` (`.LBB484_520`) | `K`'s stride not covered: `GPow::extend(704(%rsp), K)`, back at `3101` |
| `3101` | the cover's bounds check again, then `399` |
| `399` (`.LBB484_56`) | `g^K = strides[K / 64] · first[K % 64]` (the product inlined), its home slot |
| `427` | the home slot's tag bit; clear: `Index::insert`'s block (`1197`) |
| `435` (`.LBB484_60`) | the probe loop: an empty slot, the insert; `g^K`'s slot, `242` |
| `1197` (`.LBB484_25`) | `Index::insert(1360(%rsp), g^K, K)`, back at `1202`, then `242` |
| `242` (`.LBB484_26`) | the hint loop's next hint |

The panics (`panic_bounds_check`, back at `8290`) are stops. Every walk's states are `handlerS`
(`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- At a call or at a cut where nothing else is needed: the fixed regions alone. -/
def sNone : SState := handlerS [] [] [] []

/-- `K % 64`, the first power's index (EDX `K`). -/
def kLo : Sym := E4.Deref.kLoOf (.un .trunc .W32 (.reg .rdx))

/-- At the product (`399`): RBP the `Mem`, R15 `K / 64`, EDX `K`. -/
def sProd : SState := E1.sPowG .rbp .r15 kLo

/-- At the tag test (`427`): RSI the tags, R15 the home slot, RBP the `Mem`. -/
def sTagF : SState := E4.Deref.sTag .rsi .r15 [(.rbp, .ptr 2 0)]

/-- At the probe loop's head (`435`): RSI the slots, R15 the slot. -/
def sLoopF : SState := E4.Deref.sSlot .rsi .r15

end

end ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress
