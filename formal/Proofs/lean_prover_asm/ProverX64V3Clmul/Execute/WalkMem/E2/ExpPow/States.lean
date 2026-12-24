module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Mem>`'s inlined `g_pow` (x86-64): the walks' state

`Log2Ceil`, `DigitDecomposeExp` and `WindowsExp` put `g^n` (`primitives::field::g_pow`),
square-and-multiply inlined: the exponent a `u128` in RAX (low word) and RCX (high word, `0`), the
base in a register from `2`, the result in another from `1`; at the bit's test (`testb $1, %al`)
a set bit multiplies the result by the base (`Field.Inv.mulT`: `vpclmulqdq` with the reduction
constant `27` at `128(%rsp)` and the lookup `.LCPI484_1`), then the square block squares the base
(`Field.Inv.sqT`) and halves the exponent (`shrd`, `shr`), to the end when it is `0`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The loop's walks' state: the fixed regions, region `5` the lookup `.LCPI484_1` (read-only,
16-aligned, `G_SPILL`'s two words), the product's constant `27` at slot `128`. -/
def powS : SState :=
  handlerS [16] [5] []
    (c27Words ++ [⟨5, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
      ⟨5, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]) [] [(lcpi1Label, 5)] [alignFact 5 16]

end

end ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow
