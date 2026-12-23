module

public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wHead := run code jt [bitsH.i, start.i] head.i head.S

sym_walk wBits := run code jt [bitsH.i, powH.i, start.i, 10600] bitsH.i bitsH.S

sym_walk wPow := run code jt [powH.i, start.i] powH.i powH.S

sym_walk wSt := run code jt [Put.ens.i] pstart.i pstart.S

sym_walk wX := run code jt [next.i, exitN.i] Put.exit.i Put.exit.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `start + width · i`, as the head computes it (`imull`, `addl`). -/
def baseS : Sym := .bin .add .W32 (u32v 57) (.bin .mul .W32 (u32v 58) (u32v 50))

/-- The bit `idx` of the word's copy, its lane by `idx >> 6` (ghosts 51 to 53). -/
def bitS : Sym :=
  .bin .and .W32 (.bin .shr .W64
    (.ite (.cmp .eq .W64 laneS (.lit 0)) (.var 51) (.ite (.cmp .eq .W64 laneS (.lit 1)) (.var 52)
      (.var 53))) idxS) (.lit 1)

/-- The window's first `j + 1` bits. -/
def accS : Sym := .bin .or .W64 (.var 62) (.bin .shl .W64 bitS (.un .trunc .W32 (.var 61)))

/-- The cell `bb + i + pos` (`addl`, `addl`). -/
def cellS : Sym := .bin .add .W32 (.bin .add .W32 (.var 50) (.var 54)) (u32v 59)

/-- Head to the window's bits: `start + width · i`, `j = 0`, no bits. -/
def σHB : List (Nat × Sym) := [(60, baseS), (61, .lit 0), (62, .lit 0)]

/-- To `start` with the window `0`: the power `1`. -/
def σW0 : List (Nat × Sym) := [(28, .lit 1)]

/-- Around the bits' loop: `j + 1`, the bits so far. -/
def σBB : List (Nat × Sym) := [(61, .bin .add .W32 (.var 61) (.lit 1)), (62, accS)]

/-- To `g_pow`'s loop: the exponent the window, the base `2`, the result `1`. -/
def σBP : List (Nat × Sym) := [(24, accS), (25, .lit 0), (26, .lit 2), (28, .lit 1)]

/-- To `ensure`'s end: the value's zero lanes, the cell, `used`. -/
def σSE : List (Nat × Sym) :=
  [(31, .lit 0), (32, .lit 0), (33, cellS), (47, PutKit.usedS (.bin .add .W64 cellS (.lit 1)))]

/-- To the head again: `i + 1`. -/
def σXN : List (Nat × Sym) := [(63, .bin .add .W32 (.var 50) (.lit 1))]

/-- The word's copy at `192(%rsp)`. -/
def limC : List (Nat × Nat × Nat) := [(0, 200, 224)]

/-- `i + 1`, the bits' base at `812(%rsp)`. -/
def limN : List (Nat × Nat × Nat) := [(0, 32, 40)]
def limX : List (Nat × Nat × Nat) := [(0, 820, 824)]

end

public section

/-! ## The head -/

theorem ok_HS : edgeOk2 σW0 head start 2 wHead.S0 [] = true ∧
    head.dirty.all (covered σW0 [] head start) = true := by decide +kernel

theorem ok_HB : edgeOk2 σHB head bitsH 4 wHead.S1 [] = true ∧
    head.dirty.all (covered σHB [] head bitsH) = true := by decide +kernel

/-! ## The window's bits -/

theorem ok_Bpanic : wBits.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_BB : edgeOk2 σBB bitsH bitsH 4 wBits.S1 limC = true ∧
    (bitsH.dirty ++ limC).all (covered σBB [] bitsH bitsH) = true := by decide +kernel

theorem ok_BS : edgeOk2 σW0 bitsH start 2 wBits.S2 limC = true ∧
    (bitsH.dirty ++ limC).all (covered σW0 [] bitsH start) = true := by decide +kernel

theorem ok_BP : edgeOk2 σBP bitsH powH 4 wBits.S3 limC = true ∧
    (bitsH.dirty ++ limC).all (covered σBP [] bitsH powH) = true := by decide +kernel

/-! ## `g_pow`'s loop (`Log2Ceil.Pow`'s terms) -/

theorem ok_pow_states : wPow.S0 = Log2Ceil.Pow.wPowH.S0 ∧ wPow.S1 = Log2Ceil.Pow.wPowH.S1 := by
  decide +kernel

theorem ok_PP : edgeOk2 (Log2Ceil.Pow.σL false) powH powH 4 wPow.S0 [] = true ∧
    edgeOk2 (Log2Ceil.Pow.σL true) powH powH 4 wPow.S1 [] = true ∧
    powH.dirty.all (covered (Log2Ceil.Pow.σL false) [] powH powH) = true ∧
    powH.dirty.all (covered (Log2Ceil.Pow.σL true) [] powH powH) = true := by decide +kernel

theorem ok_PS : edgeOk2 (Log2Ceil.Pow.σO false) powH start 2 wPow.S0 [] = true ∧
    edgeOk2 (Log2Ceil.Pow.σO true) powH start 2 wPow.S1 [] = true ∧
    powH.dirty.all (covered (Log2Ceil.Pow.σO false) [] powH start) = true ∧
    powH.dirty.all (covered (Log2Ceil.Pow.σO true) [] powH start) = true := by decide +kernel

/-! ## The cell, `ensure` -/

theorem ok_SE : edgeOk2 σSE pstart Put.ens 2 wSt.S0 (limC ++ [(1, 248, 256)]) = true ∧
    (pstart.dirty ++ (limC ++ [(1, 248, 256)])).all (covered σSE [] pstart Put.ens) = true := by
  decide +kernel

/-! ## After `put` -/

theorem ok_XE : edgeOk2 [] Put.exit exitN 2 wX.S0 limX = true ∧
    (Put.exit.dirty ++ limX).all (covered [] [] Put.exit exitN) = true := by decide +kernel

theorem ok_XN : edgeOk2 σXN Put.exit next 2 wX.S1 limN = true ∧
    (Put.exit.dirty ++ limN).all (covered σXN [] Put.exit next) = true := by decide +kernel

end

#check @wBits
#check @wX

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
