module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Field.Inv.Ops
public import Elf.X64.Sym.Cfg.Cut2

/-!
# `walk::<Mem>`'s `FrameAddress` handler (x86-64): the walks' states

`RHint::FrameAddress { offset }` (`execute.rs:1015`): `m.g_note(at(fp, offset)?)`, with
`GPow::note` (`hints.rs:171`) inlined. Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `374` (`.LBB484_50`) | the entry: `k = fp + offset` (`48(%rsp)` plus the hint's `u32` at `4`), its check |
| `379` | `k ≥ MAX_CELLS`: `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`, back at `386` |
| `386` | the error's `Ok` niche test; `.LBB484_1040` copies the error to the result, then `7658` |
| `3095` (`.LBB484_520`) | `k`'s stride not covered: `GPow::extend(ma + 48, k)`, back at `3101` |
| `3101` | the cover's bounds check again, then `399` |
| `399` (`.LBB484_56`) | `g^k = strides[k / 64] · first[k % 64]` (the product inlined), its home slot |
| `427` | the home slot's tag bit; not set: `1197` (`.LBB484_25`) |
| `435` (`.LBB484_60`) | the probe loop: an empty slot, `1197`; `g^k`'s slot, `242` |
| `1197` | `Index::insert(ma + 72, g^k, k)`, back at `1202`, then `242` |
| `242` (`.LBB484_26`) | the hint loop's next hint |

The panics (`panic_bounds_check`, back at `8290`) are stops. Every walk's states are `handlerS`
(`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- At the entry: region `5` the hint (R14, read-only), RBP the `Mem`. -/
def sEnt : SState := handlerS [40] [5] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)] []

/-- After a call or at a cut where nothing else is needed: the fixed regions alone. -/
def sNone : SState := handlerS [] [] [] []

/-- The stride's address: the strides' pointer (`56(%rbp)`) plus `8 (k / 64)` (R15). -/
def strideA : Sym := .bin .add .W64 (.load 2 56 8) (.bin .mul .W64 (.reg .r15) (.lit 8))

/-- `k % 64`, the first power's index (EDX `k`). -/
def kLo : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 63)

/-- The product's lookup. -/
def lcpiLabel : Label := ".LCPI484_1"

/-- At the product (`399`): RBP the `Mem`; region `5` the stride, `6` the lookup `.LCPI484_1`
(16-aligned, its words `G_SPILL`'s); `k % 64` below `64`. -/
def s399 : SState :=
  { handlerS [8, 16] [5, 6] [(.rbp, .ptr 2 0)]
      [⟨6, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
        ⟨6, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩] [(strideA, 5, 0)] with
    labels := [(lcpiLabel, 6)], bounds := [(kLo, 64), alignFact 6 16] }

/-- `first[k % 64]` as the code reads it, `184(%rbp,%rax,8)` (EDX `k`). -/
def firstS : Sym :=
  .loadx 2 184 (.bin .mul .W64 (.bin .and .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 63)) (.lit 8)) 8

/-- **`g^k`**, the inlined product of the stride (region `5`) and the first power. -/
def prodS : Sym := ProverX64V3Clmul.Field.Inv.mulT (.load 5 0 8) firstS

/-- The index's slot count (`88(%rbp)`, `g.index.slots.len()`). -/
def nS : Sym := .load 2 88 8

/-- `Index`'s mix of `g^k`: `(x · 0x9E3779B97F4A7C15) >> 32`. -/
def mixS : Sym := .bin .shr .W64 (.bin .mul .W64 prodS (.lit 11400714819323198485)) (.lit 32)

/-- The home slot: the mix masked by `n - 1`, in 32 bits. -/
def homeS : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 nS (.lit 18446744073709551615))) mixS

/-- The mix past the slot's bits (`shrx` by `tzcnt n`): its low 3 bits the tag bit. -/
def tagShS : Sym := .bin .shr .W64 mixS (.un .ctz .W64 nS)

/-- The home slot's tag byte: the tags' pointer (RSI) plus the slot (R15). -/
def tagA : Sym := .bin .add .W64 (.reg .rsi) (.reg .r15)

/-- At the tag test (`427`): region `5` the tag byte. -/
def s427 : SState := handlerS [1] [5] [(.rbp, .ptr 2 0)] [] [(tagA, 5, 0)]

/-- The probe's slot: the slots' pointer (RSI) plus `16` times the slot (R15). -/
def slotA : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .r15) (.lit 4))

/-- At the probe loop's head (`435`): region `5` the slot's 16 bytes. -/
def s435 : SState := handlerS [16] [5] [] [] [(slotA, 5, 0)]

end

end ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress
