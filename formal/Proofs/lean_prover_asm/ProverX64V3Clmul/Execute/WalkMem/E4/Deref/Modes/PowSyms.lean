module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Pc`/`Fp`'s values, as the walks write them

`g^k` is `strides[k / 64] · first[k % 64]` (`GPow::pow`): R12 the stride's index, `i` the first
power's (`kLo`), the stride at region `5`, the first powers at the `Mem`'s `184` (`Field.Inv.mulT`,
its lookup at region `6`). Its home slot in the index (the `Mem`'s `72`: the slots' length at
`88`, the tags' pointer and length at `104`, `112`) and its tag bit.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `Pc`'s `k % 64`: R13's (`pc + 2`). -/
def kLoPc : Sym := kLoOf (.un .trunc .W32 (.reg .r13))

/-- `Fp`'s `k % 64`: `fp`'s slot (`48(%rsp)`). -/
def kLoFp : Sym := kLoOf (.load 0 56 8)

/-- The first power `first[i]`: the `Mem`'s `184` plus `8 i`. -/
def firstS (i : Sym) : Sym := .loadx 2 184 (.bin .mul .W64 i (.lit 8)) 8

/-- **`g^k`**: the stride (region `5`) times `first[i]`. -/
def powS (i : Sym) : Sym := Field.Inv.mulT (.load 5 0 8) (firstS i)

/-- The mix of `g^k`: bits `32` on of its product by `0x9E3779B97F4A7C15`. -/
def mixS (i : Sym) : Sym :=
  .bin .shr .W64 (.bin .mul .W64 (powS i) (.lit 11400714819323198485)) (.lit 32)

/-- The index's mask, `n - 1`. -/
def maskS : Sym := .bin .add .W64 (.load 2 88 8) (.lit 18446744073709551615)

/-- The home slot of `g^k`. -/
def homeS (i : Sym) : Sym := .bin .and .W32 (.un .trunc .W32 maskS) (mixS i)

/-- The tag bit's shift: the mix past the slot count's bits. -/
def tagShS (i : Sym) : Sym := .bin .shr .W64 (mixS i) (.un .ctz .W64 (.load 2 88 8))

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
