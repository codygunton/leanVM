module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.GPowLoop

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the walks

One walk per cut (`Pow.Cuts`), and the terms its leaves write: `μ = max(⌈log2 w⌉, floor)`
(`muS`, as the code computes it with `lzcnt`, `adc`, `sbb` and `cmov`), the cell `fp + dst`
(`cellS`), the power's loop's square (`Field.Inv.sqT`), product (`Field.Inv.mulT`) and halving;
the edges' checks (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEnds := run code jt [mu.i] ends.i ends.S

sym_walk wAfterErr := run code jt [exitErr.i, mu.i] afterErr.i afterErr.S

sym_walk wMu := run code jt [powH.i, powD.i] mu.i mu.S

sym_walk wPowH := run code jt [powH.i, powD.i] powH.i powH.S

@[expose] public section

/-- `w - 1`'s low word (the word's halves in ghosts 53, 54). -/
def loM1 : Sym := .bin .add .W64 (.lit 18446744073709551615) (.var 53)

/-- `w - 1`'s high word: the high half less the low half's borrow. -/
def hiM1 : Sym :=
  .bin .add .W64 (.bin .add .W64 (.lit 18446744073709551615) (.var 54))
    (.ite (.cmp .addC .W64 (.lit 18446744073709551615) (.var 53)) (.lit 1) (.lit 0))

/-- `(w - 1).leading_zeros()` of the `u128`: the high word's, or `64` plus the low word's. -/
def clzS : Sym :=
  .ite (SBool.cmp .eq .W64 (.bin .and .W64 hiM1 hiM1) (.lit 0)).not (.un .trunc .W32 (.un .clz .W64 hiM1))
    (.bin .add .W32 (.lit 64) (.un .clz .W64 loM1))

/-- `cl = 128 - clz(w - 1)`. -/
def clS : Sym := .bin .sub .W32 (.lit 128) clzS

/-- The hint's `floor` (ghost 62) as the code reads it. -/
def flS : Sym := .un (.bytes 0 4) .W64 (.var 62)

/-- `floor > cl`. -/
def flGtC : SBool := (SBool.cmp .ult .W32 flS clS).not.and (SBool.cmp .eq .W32 flS clS).not

/-- The word is below `2` (`cmp $2, %r13; sbb $0, %r14`). -/
def smallC : SBool :=
  (SBool.cmp .ult .W64 (.var 53) (.lit 2)).ite (SBool.cmp (.sbbC true) .W64 (.var 54) (.lit 0))
    (SBool.cmp (.sbbC false) .W64 (.var 54) (.lit 0))

/-- **`μ`** in EBP: `floor` for a word below `2`, else `max(cl, floor)`. -/
def muS : Sym := .ite smallC flS (.un .trunc .W32 (.ite flGtC flS clS))

/-- **The destination's cell** `fp + dst` (ghosts 55, 60). -/
def cellS : Sym := .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 60))

/-- The cell is below `MAX_CELLS`. -/
def cellC : SBool := .cmp .ult .W64 cellS (.lit 268435456)

/-- To `mu`: `μ` (ghost 75), the cell (ghost 74). -/
def σM : List (Nat × Sym) := [(75, muS), (74, cellS)]

/-- `μ = 0`. -/
def zeroC : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 75) (.var 75)) (.lit 0)

/-- To the power's head from `mu`: the exponent `μ`, the base `2`, the result `1`. -/
def σH0 : List (Nat × Sym) := [(24, .un .trunc .W32 (.var 75)), (25, .lit 0), (26, .lit 2), (28, .lit 1)]

/-- To the power done from `mu` (`μ = 0`): the result `1`. -/
def σD0 : List (Nat × Sym) := [(28, .lit 1)]

/-- The exponent's low bit is clear (`GPowLoop.bitT` of ghost 24). -/
def bitC : SBool := GPowLoop.bitT (.var 24)

/-- The halved exponent's words, `shrd $1, %rcx, %rax` and `shr %rcx` (ghosts 24, 25). -/
def loS : Sym := GPowLoop.loT (.var 24) (.var 25)
def hiS : Sym := GPowLoop.hiT (.var 25)

/-- The halved exponent is `0`. -/
def doneC : SBool := GPowLoop.doneT (.var 24) (.var 25)

/-- The result after a turn: kept at a clear bit, times the base at a set one. -/
def resS (set : Bool) : Sym :=
  if set then ProverX64V3Clmul.Field.Inv.mulT (.var 28) (.var 26) else .var 28

/-- Around the power's loop: the halved exponent, the base squared, the result. -/
def σL (set : Bool) : List (Nat × Sym) :=
  [(24, loS), (25, hiS), (26, ProverX64V3Clmul.Field.Inv.sqT (.var 26)), (28, resS set)]

/-- Out of the power's loop: the result. -/
def σO (set : Bool) : List (Nat × Sym) := [(28, resS set)]

/-- The call of `ExecError::new` (the destination past `MAX_CELLS`): its return slot, the fault's
tag at `528(%rsp)`. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]

end

public section

/-! ## From the word's end -/

theorem ok_endsMu : edgeOk2 σM ends mu 4 wEnds.S0 [] = true ∧
    ends.dirty.all (covered σM [] ends mu) = true := by decide +kernel

theorem ok_endsErr : callOk2 [] [] errRes ends afterErr 2 wEnds.S1 limErr errClim [] = true ∧
    writesWithin wEnds.S1 limErr = true ∧
    (ends.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) ends afterErr) = true ∧
    wEnds.S1.reg .rsp = some (.ptr 0 0) ∧ wEnds.S1.reg .rdi = some (.ptr 0 200) ∧
    wEnds.S1.reg .rcx = some (.ptr 0 536) ∧ wEnds.S1.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wEnds.S1.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_errExit : edgeOk2 [] afterErr exitErr 2 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

/-! ## From `μ` -/

theorem ok_muD : edgeOk2 σD0 mu powD 2 wMu.S0 [] = true ∧
    mu.dirty.all (covered σD0 [] mu powD) = true := by decide +kernel

theorem ok_muH : edgeOk2 σH0 mu powH 4 wMu.S1 [] = true ∧
    mu.dirty.all (covered σH0 [] mu powH) = true := by decide +kernel

/-! ## The power's loop -/

theorem ok_powHH : edgeOk2 (σL false) powH powH 4 wPowH.S0 [] = true ∧
    edgeOk2 (σL true) powH powH 4 wPowH.S1 [] = true ∧
    powH.dirty.all (covered (σL false) [] powH powH) = true ∧
    powH.dirty.all (covered (σL true) [] powH powH) = true := by decide +kernel

theorem ok_powHD : edgeOk2 (σO false) powH powD 2 wPowH.S0 [] = true ∧
    edgeOk2 (σO true) powH powD 2 wPowH.S1 [] = true ∧
    powH.dirty.all (covered (σO false) [] powH powD) = true ∧
    powH.dirty.all (covered (σO true) [] powH powD) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
