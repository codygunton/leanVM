module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Front
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Walks

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the digits' base: the walks

The walks from the cuts and their checks; the code's tests of the hint's destination (`tagD`,
`runD`, `zeroD`, `cellD`: `ObsKit.Tests`'s at this hint's offsets) and the digit's mask (`maskS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (σOom σHBF σBR resHB climHB)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (limCall limErrB)

set_option Elab.async false

sym_walk wB := run code jt [errB.i, exitNext.i, headO.i] Start.bitsC.i Start.bitsC.S

sym_walk wC := run code jt [errB.i, reHB.i] afterHB.i afterHB.S

sym_walk wD := run code jt [exitNext.i, headO.i] reHB.i reHB.S

sym_walk wErrB := run code jt [] errB.i errB.S

sym_walk wAfterErrB := run code jt [exitErrB.i] afterErrB.i afterErrB.S

@[expose] public section

/-- The hint's tag test (`cmpl $1, 24(%rax)`). -/
def tagD : SBool := (SBool.cmp .eq .W32 (.load 2 24 4) (.lit 1)).not

/-- The hint's offset, `fp + offset`: the stack run's base or the heap pointer's cell. -/
def offD : Sym := .bin .add .W64 (.var 55) (.load 2 28 4)

/-- The stack run's end, `fp + offset + ndigits`. -/
def runSD : Sym := .bin .add .W64 offD (.load 2 12 4)

/-- The stack run past `MAX_CELLS` (`ja`). -/
def runD : SBool :=
  (SBool.cmp .ult .W64 runSD (.lit 268435456)).not.and
    (SBool.cmp .eq .W64 runSD (.lit 268435456)).not

/-- `ndigits = 0` (`testl %r14d, %r14d`). -/
def zeroD : SBool := SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 12 4) (.load 2 12 4)) (.lit 0)

/-- The heap pointer's cell past `MAX_CELLS` (`jae`). -/
def cellD : SBool := (SBool.cmp .ult .W64 offD (.lit 268435456)).not

/-- `digit_bits` (the hint's byte at `16`), zero-extended. -/
def dbS : Sym := .un (.zext .W8) .W32 (.load 2 16 1)

/-- The digit's mask the code stores at `784(%rsp)`: `-1 << digit_bits`, `0` at `64`. -/
def maskS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 dbS (.lit 64)) (.lit 0))
    (.bin .shl .W64 (.lit 18446744073709551615) dbS) (.lit 0)

/-- To the loop's head: `ndigits`, `st`'s `u64`, the mask (ghosts 35 to 37). -/
def σD : List (Nat × Sym) := [(35, .load 2 12 4), (36, .un .trunc .W32 (.var 24)), (37, maskS)]

/-- From the digits' base to the loop's head on the stack: also the bits' base (ghost 49). -/
def σH : List (Nat × Sym) := σD ++ [(49, offD)]

/-- Writes: the bits' base at `48(%rsp)`; with the mask and the base's `u32` (to the next hint);
with `st`, `ndigits` and the mask (to the head); `heap_base`'s fault copied (to the bits'
fault). -/
def limS : List (Nat × Nat × Nat) := [(0, 56, 64)]
def limZ : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 792, 800), (0, 816, 820)]
def limH : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 168, 176), (0, 512, 520), (0, 792, 800)]
def limDZ : List (Nat × Nat × Nat) := [(0, 792, 800), (0, 816, 820)]
def limDH : List (Nat × Nat × Nat) := [(0, 168, 176), (0, 512, 520), (0, 792, 800)]
def limHBE : List (Nat × Nat × Nat) := [(0, 816, 820), (0, 856, 920)]

end

public section

/-! ## From the digits' base -/

theorem ok_BE : edgeOk2 σOom Start.bitsC errB 2 wB.S0 limS = true ∧
    (Start.bitsC.dirty ++ limS).all (covered σOom [] Start.bitsC errB) = true := by decide +kernel

theorem ok_BX : edgeOk2 [] Start.bitsC exitNext 2 wB.S1 limZ = true ∧
    (Start.bitsC.dirty ++ limZ).all (covered [] [] Start.bitsC exitNext) = true := by
  decide +kernel

theorem ok_BH : edgeOk2 σH Start.bitsC headO 2 wB.S2 limH = true ∧
    (Start.bitsC.dirty ++ limH).all (covered σH [] Start.bitsC headO) = true := by decide +kernel

theorem ok_BC : edgeOk2 σOom Start.bitsC errB 2 wB.S3 [] = true ∧
    (Start.bitsC.dirty ++ []).all (covered σOom [] Start.bitsC errB) = true := by decide +kernel

theorem ok_HB : callOk2 [(35, .load 2 12 4)] [] resHB Start.bitsC afterHB 2 wB.S4 limCall climHB
      [] = true ∧ writesWithin wB.S4 limCall = true ∧
    (Start.bitsC.dirty ++ limCall ++ climHB).all
      (covered [(35, .load 2 12 4)] (exOf [] resHB) Start.bitsC afterHB) = true ∧
    wB.S4.reg .rsp = some (.ptr 0 0) ∧ wB.S4.reg .rdi = some (.ptr 0 200) ∧
    wB.S4.reg .rsi = some (.ptr 1 0) ∧ wB.S4.reg .rdx = some offD := by
  decide +kernel

/-! ## `heap_base`'s return -/

theorem ok_CErr : edgeOk2 σHBF afterHB errB 2 wC.S0 limHBE = true ∧
    (afterHB.dirty ++ limHBE).all (covered σHBF [] afterHB errB) = true := by decide +kernel

theorem ok_CRun : edgeOk2 σOom afterHB errB 2 wC.S1 limS = true ∧
    (afterHB.dirty ++ limS).all (covered σOom [] afterHB errB) = true := by decide +kernel

theorem ok_CR : edgeOk2 σBR afterHB reHB 2 wC.S2 limS = true ∧
    (afterHB.dirty ++ limS).all (covered σBR [] afterHB reHB) = true := by decide +kernel

/-! ## The hint again after `heap_base` -/

theorem ok_DX : edgeOk2 [] reHB exitNext 2 wD.S0 limDZ = true ∧
    (reHB.dirty ++ limDZ).all (covered [] [] reHB exitNext) = true := by decide +kernel

theorem ok_DH : edgeOk2 σD reHB headO 2 wD.S1 limDH = true ∧
    (reHB.dirty ++ limDH).all (covered σD [] reHB headO) = true := by decide +kernel

/-! ## The bits' fault -/

theorem ok_errB : callOk2 [] [] errRes errB afterErrB 2 wErrB.S0 limErrB errClim [] = true ∧
    writesWithin wErrB.S0 limErrB = true ∧
    (errB.dirty ++ limErrB ++ errClim).all (covered [] (exOf [] errRes) errB afterErrB) = true ∧
    wErrB.S0.reg .rsp = some (.ptr 0 0) ∧ wErrB.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrB.S0.reg .rcx = some (.ptr 0 536) ∧ wErrB.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrB.S0.mem = some (.un .trunc .W32 (.var 49), i)) := by
  decide +kernel

theorem ok_afterErrB : edgeOk2 [] afterErrB exitErrB 2 wAfterErrB.S0 [] = true ∧
    afterErrB.dirty.all (covered [] [] afterErrB exitErrB) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits
