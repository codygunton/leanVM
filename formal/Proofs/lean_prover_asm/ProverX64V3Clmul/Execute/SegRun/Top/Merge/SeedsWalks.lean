module

public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSymsDef
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCutsDef
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the walks from its cuts (`Merge.SeedsCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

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

/-- **`cSeedsIn` is at `cSeeds0`**, the window at the seeds' control bytes: no step of the
machine. -/
def seedsIn_σ : List (Nat × Sym) := [(46, .load 13 376 8)]

theorem seedsIn_edge :
    edgeOk2 seedsIn_σ cSeedsIn cSeeds0 14 cSeedsIn.S Serial.writable = true ∧
    (cSeedsIn.dirty ++ Serial.writable).all (covered seedsIn_σ [] cSeedsIn cSeeds0) = true := by
  decide +kernel

/-- The ghosts of `wSeeds0`'s leaf at `2476` (`cScan`). -/
def wSeeds0_σ0 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.load 13 376 8) (.lit 16)),
   (80, .load 13 400 8),
   (81, Worker.notGrpS 14),
   (82, .load 13 376 8)]

/-- **`wSeeds0`'s edges.** -/
theorem wSeeds0_edges :
    edgeOk2 wSeeds0_σ0 cSeeds0 cScan 14 wSeeds0.S0 Serial.writable = true := by
  decide +kernel

/-- `wSeeds0`'s dirty ranges and writes lie in its target's dirty ranges. -/
theorem wSeeds0_cov :
    (cSeeds0.dirty ++ Serial.writable).all (covered wSeeds0_σ0 [] cSeeds0 cScan) = true := by
  decide +kernel

/-- `wSeeds0`'s one write is the frame's word `936`. -/
theorem wSeeds0_within : writesWithin wSeeds0.S0 [(0, 944, 952)] = true := by
  decide +kernel

/-- That write: the next output's address, for the merge's end (`HeadNext.OutDone.next`). -/
theorem wSeeds0_store : ∀ i < 8, findWrite 0 (944 + i) wSeeds0.S0.mem =
    some (.bin .add .W64 (.load 0 184 8) (.lit 584), i) := by
  decide +kernel

/-- The ghosts of `wScan`'s leaf at `2488` (`cBucket`). -/
def wScan_σ1 : List (Nat × Sym) :=
  [(80, .bin .sub .W64 (.var 80) (.lit 1)),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 82) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 81))) (.lit 4))) (.lit 8))) (.lit 40))]

/-- The ghosts of `wScan`'s leaf at `2481` (`cGroup`). -/
def wScan_σ2 : List (Nat × Sym) := [(80, .bin .sub .W64 (.var 80) (.lit 1)), (46, .var 83)]

/-- **`wScan`'s edges.** -/
theorem wScan_edges :
    edgeOk2 [] cScan cHeld0 14 wScan.S0 Serial.writable = true ∧
    edgeOk2 wScan_σ1 cScan cBucket 14 wScan.S1 Serial.writable = true ∧
    edgeOk2 wScan_σ2 cScan cGroup 14 wScan.S1 Serial.writable = true := by
  decide +kernel

/-- `wScan`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wScan_cov :
    (cScan.dirty ++ Serial.writable).all (covered [] [] cScan cHeld0) = true ∧
    (cScan.dirty ++ Serial.writable).all (covered wScan_σ1 [] cScan cBucket) = true ∧
    (cScan.dirty ++ Serial.writable).all (covered wScan_σ2 [] cScan cGroup) = true := by
  decide +kernel

/-- The ghosts of `wGroup`'s leaf at `2481` (`cGroup`): the next group. -/
def wGroup_σ0 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.lit 16) (.var 83)),
   (81, Worker.mergeGrpS 14),
   (82, .bin .add .W64 (.lit 18446744073709550976) (.var 82)),
   (46, .bin .add .W64 (.lit 16) (.var 83))]

/-- The ghosts of `wGroup`'s leaf at `2488` (`cBucket`): the window is the bucket's (`bucketEnd` at
the new ghosts, less 40). -/
def wGroup_σ1 : List (Nat × Sym) :=
  [(83, .bin .add .W64 (.lit 16) (.var 83)),
   (81, Worker.mergeGrpS 14),
   (82, .bin .add .W64 (.lit 18446744073709550976) (.var 82)),
   (46, .bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709550976) (.var 82))
     (.bin .mul .W64 (Worker.step79S (Worker.mergeGrpS 14)) (.lit 8))) (.lit 40))]

/-- **`wGroup`'s edges.** -/
theorem wGroup_edges :
    edgeOk2 wGroup_σ0 cGroup cGroup 14 wGroup.S0 Serial.writable = true ∧
    edgeOk2 wGroup_σ1 cGroup cBucket 14 wGroup.S0 Serial.writable = true := by
  decide +kernel

/-- `wGroup`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wGroup_cov :
    (cGroup.dirty ++ Serial.writable).all (covered wGroup_σ0 [] cGroup cGroup) = true ∧
    (cGroup.dirty ++ Serial.writable).all (covered wGroup_σ1 [] cGroup cBucket) = true := by
  decide +kernel

/-- The ghosts of `wBucket`'s leaf at `2476` (`cScan`). -/
def wBucket_σ4 : List (Nat × Sym) :=
  [(81, .bin .and .W32 (.var 81) (.bin .sub .W32 (.var 81) (.lit 1)))]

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
  [(81, .bin .and .W32 (.var 81) (.bin .sub .W32 (.var 81) (.lit 1)))]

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

/-! ## The leaves without writes -/

/-- `wScan`'s leaves write nothing. -/
theorem wScan_mem :
    wScan.S0.mem = [] ∧ wScan.S1.mem = [] := by
  decide +kernel

/-- `wGroup`'s leaves write nothing. -/
theorem wGroup_mem :
    wGroup.S0.mem = [] := by
  decide +kernel

/-- `wBucket`'s leaves write nothing. -/
theorem wBucket_mem :
    wBucket.S0.mem = [] ∧ wBucket.S1.mem = [] ∧ wBucket.S2.mem = [] ∧ wBucket.S3.mem = [] ∧
      wBucket.S4.mem = [] ∧ wBucket.S5.mem = [] := by
  decide +kernel

/-- `wPage`'s leaves write nothing. -/
theorem wPage_mem :
    wPage.S0.mem = [] := by
  decide +kernel

/-- `wCell`'s leaves write nothing. -/
theorem wCell_mem :
    wCell.S0.mem = [] ∧ wCell.S1.mem = [] ∧ wCell.S2.mem = [] ∧ wCell.S3.mem = [] ∧
      wCell.S4.mem = [] := by
  decide +kernel

/-- `wBucket`'s leaf at `2499` has the bucket's cell in RBX. -/
theorem wBucket_rbx : wBucket.S5.reg .rbx = some (.load 14 0 4) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
