module

public import ProverAsm.Whir.X64.Lift.Weights.Cuts
public meta import ProverAsm.Whir.X64.Lift.Weights.Cuts
public import ProverAsm.Whir.X64.RecDrain.Prod
public meta import ProverAsm.Whir.X64.RecDrain.Prod
public import ProverAsm.Whir.X64.FoldRows.Out
public meta import ProverAsm.Whir.X64.FoldRows.Out
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03

/-!
# The weights' job: the walks and their checks

The walks between the cuts (`Cuts.lean`), the ghosts at each edge (`σ…`) and the checks of the leaves (`ok_*`). The two
divisions at a block's start (64 and 32 bits wide) are steps of their own; the walks go on from the quotient and the
remainder as ghosts 47 and 48. The leaves at the bounds checks' panics (262, 268, 273, 277, 282) and at the block past
the last (59) are not reached.
-/

namespace ProverAsm.Whir.X64.Lift.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.BasisTermsClosure03
open ProverAsm.Whir.X64.FoldRows (zS nibS shr60 xo mask1 mask2 σL2)
open ProverAsm.Whir.X64.RecDrain (σ115 sum0S sum1S)
open ProverAsm.Field.Lanes (tabV)

set_option Elab.async false

public section

sym_walk wE := run code (jumpTable code) [22] entryC.i entryC.S
sym_walk wT := run code (jumpTable code) [282, 35, 41] th.i th.S
sym_walk wT64 := run code (jumpTable code) [59, 22, 94] 36 (afterDiv 47 48 wT.S2)
sym_walk wT32 := run code (jumpTable code) [59, 22, 94] 42 (afterDiv 47 48 wT.S1)
sym_walk wP := run code (jumpTable code) [84, 100] ph.i ph.S
sym_walk wF := run code (jumpTable code) [156, 273, 268, 262, 277] fc.i fc.S
sym_walk w1 := run code (jumpTable code) [165] l1.i l1.S
sym_walk w2 := run code (jumpTable code) [84, 184] l2.i l2.S
sym_walk wC := run code (jumpTable code) [227, 273, 268, 262] ch.i ch.S
sym_walk wM1 := run code (jumpTable code) [235] m1.i m1.S
sym_walk wM2 := run code (jumpTable code) [84, 184] m2.i m2.S
sym_walk wW := run code (jumpTable code) [94, 22] wr.i wr.S

end

@[expose] public section

/-- What the walks write: the frame, the entry. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, 104)]
def limW : List (Nat × Nat × Nat) := [(8, 0, 24)]

/-- From the entry: the closure's words, the first block. -/
def σE : List (Nat × Sym) := [(20, .load 1 0 8), (30, .var 4)]

/-- The chunk's first entry, its number and its length as the code computes them. -/
def offS : Sym := .bin .mul .W64 (.load 4 8 8) (.var 30)
def leftS : Sym := .bin .sub .W64 (.load 4 16 8) offS
def lenS : Sym := .ite (.not (.cmp .ult .W64 leftS (.load 4 8 8))) (.load 4 8 8) leftS
def cntPS : Sym := .ite (.cmp .ult .W64 (.load 7 64 8) lenS) (.load 7 64 8) lenS
def chunkS : Sym :=
  .bin .add .W64 (.load 4 0 8) (.bin .shl .W64 (.bin .add .W64 offS (.bin .mul .W64 offS (.lit 2))) (.lit 3))

/-- The count of tasks from the quotient and the remainder. -/
def tasksS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 47) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 48) (.lit 1)) (.lit 1) (.lit 0))

/-- From a block's start to its first pattern. -/
def σT : List (Nat × Sym) :=
  [(31, .lit 0), (32, .load 6 16 8), (33, .load 6 8 8), (34, .load 7 56 8), (35, chunkS), (36, cntPS), (39, .load 6 0 8),
    (25, .bin .add .W64 (.load 7 56 8) (.lit 32))]

/-- The written entry. -/
def entS : Nat × Sym := (29, at24 (.var 35) (.var 31))

/-- A pattern without claims: the sum is zero. -/
def σZ : List (Nat × Sym) := [(49, .lit 0), (50, .lit 0), (51, .lit 0), entS]

/-- To a pattern's first claim. -/
def σF : List (Nat × Sym) := [(43, .load 8 0 8), (44, .load 8 8 8)]

/-- The first product's coefficients, and what stays through the claims. -/
def σ1 : List (Nat × Sym) :=
  σ115 ++ [(40, cntS), (41, .bin .shl .W64 (.lit 1) cntS), (42, .load 7 16 8), (45, .load 7 8 8), (46, tri (.var 30))]

/-- The first product's limbs 0 and 1. -/
def σ2 : List (Nat × Sym) :=
  [(66, xo (xo (xo (.var 64) (shufLaneSym tabV mask1 0)) (.bin .shl .W64 (zS (.var 62)) (.lit 3))) (zS (.var 62))),
    (67, xo (xo (xo (.var 65) (shufLaneSym tabV mask1 1)) (.bin .shl .W64 (zS (.var 63)) (.lit 3))) (zS (.var 63)))]

/-- Limb 2 of a product added to `x`. -/
def lim2S (x : Sym) : Sym :=
  xo (xo (xo x (shufLaneSym tabV mask2 0)) (.bin .mul .W64 (zS (.var 61)) (.lit 8))) (zS (.var 61))

/-- The first product is the sum. -/
def σS1 : List (Nat × Sym) := [(49, lim2S (.var 60)), (50, .var 66), (51, .var 67)]

/-- To the second claim. -/
def σ2C : List (Nat × Sym) := σS1 ++ [(37, .lit 1), (38, .bin .add .W64 (.var 45) (.bin .mul .W64 (.var 46) (.lit 8)))]

/-- To the sum's store after the first claim. -/
def σ2W : List (Nat × Sym) := σS1 ++ [entS]

/-- A product added to the sum. -/
def σSL : List (Nat × Sym) := [(49, lim2S (xo (.var 60) (.var 49))), (50, sum0S), (51, sum1S)]

/-- To the next claim. -/
def σMC : List (Nat × Sym) := σSL ++ [(37, .bin .add .W64 (.var 37) (.lit 1))]

/-- To the sum's store after the last claim. -/
def σMW : List (Nat × Sym) := σSL ++ [entS]

/-- To the next pattern. -/
def σWP : List (Nat × Sym) := [(31, .bin .add .W64 (.var 31) (.lit 1)), (25, .bin .add .W64 (.var 25) (.lit 120))]

/-- To the next block. -/
def σWT : List (Nat × Sym) := [(30, .bin .add .W64 (.var 30) (.lit 1))]

end

/-! ## The leaves at the next cut -/

public section

theorem code35 : code[35]? = some (divDir .W64 .rdi) := by decide +kernel
theorem code41 : code[41]? = some (divDir .W32 .rdi) := by decide +kernel

theorem ok_E : edgeOk2 σE entryC th 3 wE.S1 lim0 = true ∧ lim0.all (covered σE [] entryC th) = true := by
  decide +kernel

/-- The dividend and the divisor of the two divisions. -/
theorem ok_div : wT.S1.reg .rax = some (.un .trunc .W32 (.load 4 16 8)) ∧ wT.S1.reg .rdx = some (.lit 0) ∧
    wT.S1.reg .rdi = some (.load 4 8 8) ∧ wT.S2.reg .rax = some (.load 4 16 8) ∧ wT.S2.reg .rdx = some (.lit 0) ∧
    wT.S2.reg .rdi = some (.load 4 8 8) := by decide +kernel

theorem ok_T64 : edgeOk2 σT th ph 8 wT64.S3 lim0 = true ∧ (th.dirty ++ lim0).all (covered σT [] th ph) = true := by
  decide +kernel

theorem ok_T32 : edgeOk2 σT th ph 8 wT32.S3 lim0 = true := by decide +kernel

theorem ok_Z : edgeOk2 σZ ph wr 8 wP.S0 [] = true ∧ (ph.dirty ++ []).all (covered σZ [] ph wr) = true := by
  decide +kernel

theorem ok_F : edgeOk2 σF ph fc 9 wP.S1 [] = true ∧ (ph.dirty ++ []).all (covered σF [] ph fc) = true := by
  decide +kernel

theorem ok_1 : edgeOk2 σ1 fc l1 8 wF.S4 [] = true ∧ (fc.dirty ++ []).all (covered σ1 [] fc l1) = true := by
  decide +kernel

theorem ok_2 : edgeOk2 σ2 l1 l2 8 w1.S0 [] = true ∧ (l1.dirty ++ []).all (covered σ2 [] l1 l2) = true := by
  decide +kernel

theorem ok_2C : edgeOk2 σ2C l2 ch 8 w2.S0 [] = true ∧ (l2.dirty ++ []).all (covered σ2C [] l2 ch) = true := by
  decide +kernel

theorem ok_2W : edgeOk2 σ2W l2 wr 8 w2.S1 [] = true ∧ (l2.dirty ++ []).all (covered σ2W [] l2 wr) = true := by
  decide +kernel

theorem ok_C : edgeOk2 σ115 ch m1 8 wC.S3 [] = true ∧ (ch.dirty ++ []).all (covered σ115 [] ch m1) = true := by
  decide +kernel

theorem ok_M1 : edgeOk2 σL2 m1 m2 8 wM1.S0 [] = true ∧ (m1.dirty ++ []).all (covered σL2 [] m1 m2) = true := by
  decide +kernel

theorem ok_MC : edgeOk2 σMC m2 ch 8 wM2.S0 [] = true ∧ (m2.dirty ++ []).all (covered σMC [] m2 ch) = true := by
  decide +kernel

theorem ok_MW : edgeOk2 σMW m2 wr 8 wM2.S1 [] = true ∧ (m2.dirty ++ []).all (covered σMW [] m2 wr) = true := by
  decide +kernel

theorem ok_WP : edgeOk2 σWP wr ph 8 wW.S2 limW = true ∧ (wr.dirty ++ []).all (covered σWP [] wr ph) = true := by
  decide +kernel

theorem ok_WT : edgeOk2 σWT wr th 8 wW.S1 limW = true ∧ (wr.dirty ++ []).all (covered σWT [] wr th) = true := by
  decide +kernel

theorem ok_WX : exitOk frameSize wr.toCut wW.S0 (.var 16) limW = true := by decide +kernel

/-- The entry's three limbs stored, in each leaf. -/
theorem ok_store : ∀ S ∈ [wW.S0, wW.S1, wW.S2], (∀ t < 8, findWrite 8 (0 + t) S.mem = some (.var 50, t)) ∧
    (∀ t < 8, findWrite 8 (8 + t) S.mem = some (.var 51, t)) ∧
    ∀ t < 8, findWrite 8 (16 + t) S.mem = some (.var 49, t) := by decide +kernel

end

end ProverAsm.Whir.X64.Lift.Weights
