module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s seeds check` in `segments::run` (x86-64): the walks from its cuts (`Merge.SeedsCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wSeeds0 := run code jumpTargets seedCuts cSeeds0.i cSeeds0.S
sym_walk wScan := run code jumpTargets seedCuts cScan.i cScan.S
sym_walk wGroup := run code jumpTargets seedCuts cGroup.i cGroup.S
sym_walk wBucket := run code jumpTargets seedCuts cBucket.i cBucket.S
sym_walk wPage := run code jumpTargets seedCuts cPage.i cPage.S
sym_walk wCell := run code jumpTargets seedCuts cCell.i cCell.S

/-! ## The edges

Each leaf at a cut of the first half is checked against the cut's template with its ghosts `σ`
(written from `Edge.autoσ`; regions from `14` new at the edge), its writes within the writable
regions and the windows it writes (`lim`). -/

@[expose] public section

/-- The ghosts of `wSeeds0`'s leaf at `2476` (`cScan`). -/
def wSeeds0_σ0 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.load 13 376 8) (.lit 16)),
   (80, .load 13 400 8),
   (81, .un .not .W32 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15)))),
   (82, .load 13 376 8),
   (46, .bin .add .W64 (.load 13 376 8) (.lit 16))]

/-- **`wSeeds0`'s edges.** -/
theorem wSeeds0_edges :
    edgeOk2 wSeeds0_σ0 cSeeds0 cScan 14 wSeeds0.S0 Serial.writable = true := by
  decide +kernel

/-- The ghosts of `wScan`'s leaf at `2488` (`cBucket`). -/
def wScan_σ1 : List (Nat × Sym) :=
  [(80, .bin .sub .W64 (.var 80) (.lit 1)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.lit 4))) (.lit 8))) (.lit 40))]

/-- **`wScan`'s edges.** -/
theorem wScan_edges :
    edgeOk2 [] cScan cHeld0 14 wScan.S0 Serial.writable = true ∧
    edgeOk2 wScan_σ1 cScan cBucket 14 wScan.S1 Serial.writable = true ∧
    edgeOk2 [(80, .bin .sub .W64 (.var 80) (.lit 1)), (46, .var 83)] cScan cGroup 14 wScan.S1
        Serial.writable = true := by
  decide +kernel

/-- `wScan`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wScan_cov :
    (cScan.dirty ++ Serial.writable).all (covered [] [] cScan cHeld0) = true ∧
    (cScan.dirty ++ Serial.writable).all (covered wScan_σ1 [] cScan cBucket) = true ∧
    (cScan.dirty ++ Serial.writable).all (covered [(80, .bin .sub .W64 (.var 80) (.lit 1)), (46,
        .var 83)] [] cScan cGroup) = true := by
  decide +kernel

/-- The ghosts of `wGroup`'s leaf at `2481` (`cGroup`). -/
def wGroup_σ0 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.lit 16) (.var 83)),
   (81, .bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 14 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))),
   (82, .bin .add .W64 (.lit 18446744073709550976) (.var 82)),
   (46, .bin .add .W64 (.lit 16) (.var 83))]

/-- **`wGroup`'s edges.** -/
theorem wGroup_edges :
    edgeOk2 wGroup_σ0 cGroup cGroup 14 wGroup.S0 Serial.writable = true ∧
    edgeOk2 wGroup_σ0 cGroup cBucket 14 wGroup.S0 Serial.writable = true := by
  decide +kernel

/-- `wGroup`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wGroup_cov :
    (cGroup.dirty ++ Serial.writable).all (covered wGroup_σ0 [] cGroup cGroup) = true ∧
    (cGroup.dirty ++ Serial.writable).all (covered wGroup_σ0 [] cGroup cBucket) = true := by
  decide +kernel

/-- The ghosts of `wBucket`'s leaf at `2476` (`cScan`). -/
def wBucket_σ4 : List (Nat × Sym) :=
  [(81, .bin .and .W32 (.var 81) (.bin .sub .W32 (.var 81) (.lit 1))),
   (46, .var 83)]

/-- The ghosts of `wBucket`'s leaf at `2499` (`cPage`). -/
def wBucket_σ5 : List (Nat × Sym) :=
  [(84, .bin .shr .W32 (.load 14 0 4) (.lit 16)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.lit 4))) (.lit 8))) (.lit 40)),
   (47, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.lit 8)))]

/-- **`wBucket`'s edges.** -/
theorem wBucket_edges :
    edgeOk2 [] cBucket cFailA 14 wBucket.S0 Serial.writable = true ∧
    edgeOk2 [] cBucket cFailA 14 wBucket.S1 Serial.writable = true ∧
    edgeOk2 [] cBucket cFailA 14 wBucket.S2 Serial.writable = true ∧
    edgeOk2 [] cBucket cFailA 14 wBucket.S3 Serial.writable = true ∧
    edgeOk2 wBucket_σ4 cBucket cScan 14 wBucket.S4 Serial.writable = true ∧
    edgeOk2 [] cBucket cFailA 14 wBucket.S4 Serial.writable = true ∧
    edgeOk2 wBucket_σ5 cBucket cPage 14 wBucket.S5 Serial.writable = true := by
  decide +kernel

/-- `wBucket`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wBucket_cov :
    (cBucket.dirty ++ Serial.writable).all (covered [] [] cBucket cFailA) = true ∧
    (cBucket.dirty ++ Serial.writable).all (covered [] [] cBucket cFailA) = true ∧
    (cBucket.dirty ++ Serial.writable).all (covered [] [] cBucket cFailA) = true ∧
    (cBucket.dirty ++ Serial.writable).all (covered [] [] cBucket cFailA) = true ∧
    (cBucket.dirty ++ Serial.writable).all (covered wBucket_σ4 [] cBucket cScan) = true ∧
    (cBucket.dirty ++ Serial.writable).all (covered [] [] cBucket cFailA) = true ∧
    (cBucket.dirty ++ Serial.writable).all (covered wBucket_σ5 [] cBucket cPage) = true := by
  decide +kernel

/-- The ghosts of `wPage`'s leaf at `2502` (`cCell`). -/
def wPage_σ0 : List (Nat × Sym) :=
  [(85, .load 15 0 8),
   (86, .bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rbx)) (.lit 5)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.lit 4))) (.lit 8))) (.lit 40)),
   (47, .bin .add .W64 (.load 15 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rbx)) (.lit 5)))]

/-- **`wPage`'s edges.** -/
theorem wPage_edges :
    edgeOk2 wPage_σ0 cPage cCell 14 wPage.S0 Serial.writable = true := by
  decide +kernel

/-- `wPage`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPage_cov :
    (cPage.dirty ++ Serial.writable).all (covered wPage_σ0 [] cPage cCell) = true := by
  decide +kernel

/-- The ghosts of `wCell`'s leaf at `2476` (`cScan`). -/
def wCell_σ4 : List (Nat × Sym) :=
  [(81, .bin .and .W32 (.var 81) (.bin .sub .W32 (.var 81) (.lit 1))),
   (46, .var 83)]

/-- **`wCell`'s edges.** -/
theorem wCell_edges :
    edgeOk2 [] cCell cFailA 14 wCell.S0 Serial.writable = true ∧
    edgeOk2 [] cCell cFailA 14 wCell.S1 Serial.writable = true ∧
    edgeOk2 [] cCell cFailA 14 wCell.S2 Serial.writable = true ∧
    edgeOk2 [] cCell cFailA 14 wCell.S3 Serial.writable = true ∧
    edgeOk2 wCell_σ4 cCell cScan 14 wCell.S4 Serial.writable = true ∧
    edgeOk2 [] cCell cFailA 14 wCell.S4 Serial.writable = true := by
  decide +kernel

/-- `wCell`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCell_cov :
    (cCell.dirty ++ Serial.writable).all (covered [] [] cCell cFailA) = true ∧
    (cCell.dirty ++ Serial.writable).all (covered [] [] cCell cFailA) = true ∧
    (cCell.dirty ++ Serial.writable).all (covered [] [] cCell cFailA) = true ∧
    (cCell.dirty ++ Serial.writable).all (covered [] [] cCell cFailA) = true ∧
    (cCell.dirty ++ Serial.writable).all (covered wCell_σ4 [] cCell cScan) = true ∧
    (cCell.dirty ++ Serial.writable).all (covered [] [] cCell cFailA) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
