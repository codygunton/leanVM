module

public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCutsPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCutsDef
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCutsPart

/-!
# `merge`'s deltas and `ensure` in `segments::run` (x86-64): the walks from its cuts (`Merge.DeltaCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

sym_walk wDelta0 := run code jumpTargets deltaCuts cDelta0.i cDelta0.S

sym_walk wDeltaTest := run code jumpTargets deltaCuts cDeltaTest.i cDeltaTest.S

sym_walk wDeltaGroup := run code jumpTargets deltaCuts cDeltaScan.i cDeltaScan.S

sym_walk wDeltaBucket := run code jumpTargets deltaCuts cDeltaBucket.i cDeltaBucket.S

sym_walk wDeltaPage := run code jumpTargets deltaCuts cDeltaPage.i cDeltaPage.S

sym_walk wDeltaCell := run code jumpTargets deltaCuts cDeltaCell.i cDeltaCell.S

sym_walk wDeltaSub := run code jumpTargets deltaCuts cDeltaSub.i cDeltaSub.S

sym_walk wDeltaNext := run code jumpTargets deltaCuts cDeltaNext.i cDeltaNext.S

sym_walk wEnsure := run code jumpTargets deltaCuts cEnsure.i cEnsure.S

/-! ## The edges

Each leaf at a cut of the first half is checked against the cut's template with its ghosts `σ`
(written from `Edge.autoσ`; regions from `14` new at the edge), its writes within the writable
regions and the windows it writes (`lim`). -/

@[expose] public section

/-- The ghosts of `wDelta0`'s leaf at `2726` (`cDeltaTest`). -/
def wDelta0_σ1 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.var 54) (.lit 16)),
   (80, .load 13 432 8),
   (81, .un .not .W32 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15)))),
   (82, .var 54)]

/-- **`wDelta0`'s edges.** -/
theorem wDelta0_edges :
    edgeOk2 [] cDelta0 cEnsure 14 wDelta0.S0 Serial.writable = true ∧
    edgeOk2 wDelta0_σ1 cDelta0 cDeltaTest 14 wDelta0.S1 Serial.writable = true := by
  decide +kernel

/-- `wDelta0`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDelta0_cov :
    (cDelta0.dirty ++ Serial.writable).all (covered [] [] cDelta0 cEnsure) = true ∧
    (cDelta0.dirty ++ Serial.writable).all (covered wDelta0_σ1 [] cDelta0 cDeltaTest) = true := by
  decide +kernel

/-- The ghosts of `wDeltaTest`'s leaf at `2741` (`cDeltaBucket`). -/
def wDeltaTest_σ0 : List (Nat × Sym) :=
  [(84, .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.lit 2))) (.lit 4)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.bin .shl .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.lit 2))) (.lit 4))) (.lit 48))]

/-- **`wDeltaTest`'s edges.** -/
theorem wDeltaTest_edges :
    edgeOk2 wDeltaTest_σ0 cDeltaTest cDeltaBucket 14 wDeltaTest.S0 Serial.writable = true ∧
    edgeOk2 [(46, .var 83)] cDeltaTest cDeltaScan 14 wDeltaTest.S1 Serial.writable = true := by
  decide +kernel

/-- `wDeltaTest`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaTest_cov :
    (cDeltaTest.dirty ++ Serial.writable).all (covered wDeltaTest_σ0 [] cDeltaTest cDeltaBucket) =
        true ∧
    (cDeltaTest.dirty ++ Serial.writable).all (covered [(46, .var 83)] [] cDeltaTest cDeltaScan) =
        true := by
  decide +kernel

/-- The ghosts of `wDeltaGroup`'s leaf at `2729` (`cDeltaScan`). -/
def wDeltaGroup_σ0 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.lit 16) (.var 83)),
   (81, .bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))),
   (82, .bin .add .W64 (.lit 18446744073709550848) (.var 82)),
   (46, .bin .add .W64 (.lit 16) (.var 83))]

/-- The ghosts of `wDeltaGroup`'s leaf at `2741` (`cDeltaBucket`). -/
def wDeltaGroup_σ1 : List (Nat × Sym) :=
  [(84, .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))))) (.lit 2))) (.lit 4)),
   (83, .bin .add .W64 (.lit 16) (.var 83)),
   (81, .bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))),
   (82, .bin .add .W64 (.lit 18446744073709550848) (.var 82)),
   (46, .bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709550848) (.var 82)) (.bin .shl .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))))) (.lit 2))) (.lit 4))) (.lit 48))]

/-- **`wDeltaGroup`'s edges.** -/
theorem wDeltaGroup_edges :
    edgeOk2 wDeltaGroup_σ0 cDeltaScan cDeltaScan 14 wDeltaGroup.S0 Serial.writable = true ∧
    edgeOk2 wDeltaGroup_σ1 cDeltaScan cDeltaBucket 14 wDeltaGroup.S1 Serial.writable = true := by
  decide +kernel

/-- `wDeltaGroup`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaGroup_cov :
    (cDeltaScan.dirty ++ Serial.writable).all (covered wDeltaGroup_σ0 [] cDeltaScan cDeltaScan) =
        true ∧
    (cDeltaScan.dirty ++ Serial.writable).all (covered wDeltaGroup_σ1 [] cDeltaScan cDeltaBucket) =
        true := by
  decide +kernel

/-- The ghosts of `wDeltaBucket`'s leaf at `2717` (`cDeltaSub`). -/
def wDeltaBucket_σ0 : List (Nat × Sym) :=
  [(89, .lit 0),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.var 84)) (.lit 48))]

/-- The ghosts of `wDeltaBucket`'s leaf at `2714` (`cDeltaPage`). -/
def wDeltaBucket_σ1 : List (Nat × Sym) :=
  [(87, .bin .shr .W32 (.load 14 0 4) (.lit 16)),
   (88, .un (.zext .W16) .W32 (.load 14 0 4)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.var 84)) (.lit 48)),
   (47, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.lit 8)))]

/-- **`wDeltaBucket`'s edges.** -/
theorem wDeltaBucket_edges :
    edgeOk2 wDeltaBucket_σ0 cDeltaBucket cDeltaSub 14 wDeltaBucket.S0 Serial.writable = true ∧
    edgeOk2 wDeltaBucket_σ1 cDeltaBucket cDeltaPage 14 wDeltaBucket.S1 Serial.writable = true ∧
    edgeOk2 [] cDeltaBucket cDeltaNext 14 wDeltaBucket.S3 Serial.writable = true ∧
    edgeOk2 wDeltaBucket_σ0 cDeltaBucket cDeltaSub 14 wDeltaBucket.S0 Serial.writable = true ∧
    edgeOk2 wDeltaBucket_σ1 cDeltaBucket cDeltaPage 14 wDeltaBucket.S1 Serial.writable = true := by
  decide +kernel

/-- `wDeltaBucket`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaBucket_cov :
    (cDeltaBucket.dirty ++ Serial.writable).all (covered wDeltaBucket_σ0 [] cDeltaBucket cDeltaSub)
        = true ∧
    (cDeltaBucket.dirty ++ Serial.writable).all (covered wDeltaBucket_σ1 [] cDeltaBucket
        cDeltaPage) = true ∧
    (cDeltaBucket.dirty ++ Serial.writable).all (covered [] [] cDeltaBucket cDeltaNext) = true ∧
    (cDeltaBucket.dirty ++ Serial.writable).all (covered wDeltaBucket_σ0 [] cDeltaBucket cDeltaSub)
        = true ∧
    (cDeltaBucket.dirty ++ Serial.writable).all (covered wDeltaBucket_σ1 [] cDeltaBucket
        cDeltaPage) = true := by
  decide +kernel

/-- The ghosts of `wDeltaPage`'s leaf at `2716` (`cDeltaCell`). -/
def wDeltaPage_σ0 : List (Nat × Sym) :=
  [(85, .load 15 0 8),
   (86, .bin .shl .W32 (.var 88) (.lit 5)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.var 84)) (.lit 48)),
   (47, .bin .add .W64 (.load 15 0 8) (.bin .shl .W32 (.var 88) (.lit 5)))]

/-- **`wDeltaPage`'s edges.** -/
theorem wDeltaPage_edges :
    edgeOk2 wDeltaPage_σ0 cDeltaPage cDeltaCell 14 wDeltaPage.S0 Serial.writable = true := by
  decide +kernel

/-- `wDeltaPage`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaPage_cov :
    (cDeltaPage.dirty ++ Serial.writable).all (covered wDeltaPage_σ0 [] cDeltaPage cDeltaCell) =
        true := by
  decide +kernel

/-- The ghosts of `wDeltaCell`'s leaf at `2717` (`cDeltaSub`). -/
def wDeltaCell_σ0 : List (Nat × Sym) :=
  [(89, .load 15 24 4),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.var 84)) (.lit 48))]

/-- **`wDeltaCell`'s edges.** -/
theorem wDeltaCell_edges :
    edgeOk2 wDeltaCell_σ0 cDeltaCell cDeltaSub 14 wDeltaCell.S0 Serial.writable = true := by
  decide +kernel

/-- `wDeltaCell`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaCell_cov :
    (cDeltaCell.dirty ++ Serial.writable).all (covered wDeltaCell_σ0 [] cDeltaCell cDeltaSub) =
        true := by
  decide +kernel

/-- **`wDeltaSub`'s edges.** -/
theorem wDeltaSub_edges :
    edgeOk2 [] cDeltaSub cFailA 14 wDeltaSub.S0 Serial.writable = true ∧
    edgeOk2 [] cDeltaSub cDeltaNext 14 wDeltaSub.S1 (Serial.writable ++ [(14, 0, 48)]) = true := by
  decide +kernel

/-- `wDeltaSub`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaSub_cov :
    (cDeltaSub.dirty ++ Serial.writable).all (covered [] [] cDeltaSub cFailA) = true ∧
    (cDeltaSub.dirty ++ Serial.writable).all (covered [] [] cDeltaSub cDeltaNext) = true := by
  decide +kernel

/-- The ghosts of `wDeltaNext`'s leaf at `2726` (`cDeltaTest`). -/
def wDeltaNext_σ0 : List (Nat × Sym) :=
  [(80, .bin .sub .W64 (.var 80) (.lit 1)),
   (81, .bin .and .W32 (.var 81) (.bin .sub .W32 (.var 81) (.lit 1)))]

/-- **`wDeltaNext`'s edges.** -/
theorem wDeltaNext_edges :
    edgeOk2 [] cDeltaNext cEnsure 14 wDeltaNext.S0 Serial.writable = true ∧
    edgeOk2 wDeltaNext_σ0 cDeltaNext cDeltaTest 14 wDeltaNext.S0 Serial.writable = true := by
  decide +kernel

/-- `wDeltaNext`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wDeltaNext_cov :
    (cDeltaNext.dirty ++ Serial.writable).all (covered [] [] cDeltaNext cEnsure) = true ∧
    (cDeltaNext.dirty ++ Serial.writable).all (covered wDeltaNext_σ0 [] cDeltaNext cDeltaTest) =
        true := by
  decide +kernel

/-- **`wEnsure`'s edges.** -/
theorem wEnsure_edges :
    edgeOk2 [] cEnsure cLinks0 14 wEnsure.S0 Serial.writable = true ∧
    callOk2 [] [] [] cEnsure cLinks0 14 wEnsure.S1 Serial.writable [(3, 0, 768)] [] = true := by
  decide +kernel

/-- `wEnsure`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wEnsure_cov :
    (cEnsure.dirty ++ Serial.writable).all (covered [] [] cEnsure cLinks0) = true ∧
    (cEnsure.dirty ++ Serial.writable ++ [(3, 0, 768)]).all (covered [] [] cEnsure cLinks0) =
        true := by
  decide +kernel

/-! ## The leaves without writes -/

theorem wDelta0_mem : wDelta0.S0.mem = [] ∧ wDelta0.S1.mem = [] := by decide +kernel

theorem wDeltaTest_mem : wDeltaTest.S0.mem = [] ∧ wDeltaTest.S1.mem = [] := by decide +kernel

theorem wDeltaGroup_mem : wDeltaGroup.S0.mem = [] ∧ wDeltaGroup.S1.mem = [] := by decide +kernel

theorem wDeltaBucket_mem : wDeltaBucket.S0.mem = [] ∧ wDeltaBucket.S1.mem = [] ∧
    wDeltaBucket.S3.mem = [] := by decide +kernel

theorem wDeltaPage_mem : wDeltaPage.S0.mem = [] := by decide +kernel

theorem wDeltaCell_mem : wDeltaCell.S0.mem = [] := by decide +kernel

theorem wDeltaSub_mem : wDeltaSub.S0.mem = [] := by decide +kernel

/-- The bucket's `delta` is all that is written. -/
theorem wDeltaSub_within : writesWithin wDeltaSub.S1 [(14, 44, 48)] = true := by decide +kernel

theorem wDeltaSub_store : ∀ i < 4, findWrite 14 (44 + i) wDeltaSub.S1.mem =
    some (.bin .sub .W32 (.var 89) (.load 14 40 4), i) := by decide +kernel

theorem wDeltaNext_mem : wDeltaNext.S0.mem = [] := by decide +kernel

theorem wEnsure_mem : wEnsure.S0.mem = [] := by decide +kernel

/-! ## `Mem::grow`'s call -/

/-- `wEnsure`'s registers at the call: the `Mem` and the last cell the segment used. -/
theorem wEnsure_callRegs :
    wEnsure.S1.reg .rsp = some (.ptr 0 0) ∧ wEnsure.S1.reg .rdi = some (.ptr 3 0) ∧
      wEnsure.S1.reg .rsi = some (.bin .sub .W64 (.load 13 536 8) (.lit 1)) := by
  decide +kernel

/-- It writes the return address only. -/
theorem wEnsure_withinC : writesWithin wEnsure.S1 [(0, 0, 8)] = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
