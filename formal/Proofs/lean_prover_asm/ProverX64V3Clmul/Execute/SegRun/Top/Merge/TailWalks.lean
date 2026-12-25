module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s counts and run in `segments::run` (x86-64): the walks from its cuts (`Merge.TailCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wCounts0 := run code jumpTargets tailCuts cCounts0.i cCounts0.S
sym_walk wCountGroup := run code jumpTargets tailCuts cCountGroup.i cCountGroup.S
sym_walk wCountBucket := run code jumpTargets tailCuts cCountBucket.i cCountBucket.S
sym_walk wCountPg := run code jumpTargets tailCuts cCountPg.i cCountPg.S
sym_walk wCountCell := run code jumpTargets tailCuts cCountCell.i cCountCell.S
sym_walk wCurs4 := run code jumpTargets tailCuts cCurs4.i cCurs4.S
sym_walk wCurs1 := run code jumpTargets tailCuts cCurs1.i cCurs1.S
sym_walk wTJ3496 := run code jumpTargets tailCuts (evJ 3496).i (evJ 3496).S
sym_walk wTJ3526 := run code jumpTargets tailCuts (evJ 3526).i (evJ 3526).S
sym_walk wTJ3550 := run code jumpTargets tailCuts (evJ 3550).i (evJ 3550).S
sym_walk wTJ3551 := run code jumpTargets tailCuts (evJ 3551).i (evJ 3551).S
sym_walk wTJ3614 := run code jumpTargets tailCuts (evJ 3614).i (evJ 3614).S
sym_walk wTJ3620 := run code jumpTargets tailCuts (evJ 3620).i (evJ 3620).S
sym_walk wErrDrop := run code jumpTargets [4339] 4781 sErrDrop

/-! ## The edges

Each leaf at a cut of the second half is checked against the cut's template (`Merge.Table2`)
with its ghosts `σ` (written from `Edge.autoσ`; the regions past the target's first `p` new at
the edge), its writes within the writable regions and the windows it writes (`lim`). A leaf
whose window writes are not covered by the target's dirty ranges writes outer memory
(`At2.next_out`). -/

@[expose] public section

/-- **`wCounts0`'s edges.** -/
theorem wCounts0_edges :
    edgeOk2 [] cCounts0 (evJ 3551) 14 wCounts0.S0 Serial.writable = true ∧
    edgeOk2 [] cCounts0 (evJ 3496) 14 wCounts0.S1 Serial.writable = true := by
  decide +kernel

/-- `wCounts0`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCounts0_cov :
    (cCounts0.dirty ++ Serial.writable).all (covered [] [] cCounts0 (evJ 3551)) = true ∧
    (cCounts0.dirty ++ Serial.writable).all (covered [] [] cCounts0 (evJ 3496)) = true := by
  decide +kernel

/-- The ghosts of `wCountGroup`'s leaf at `3511` (`cCountBucket`). -/
def wCountGroup_σ1 : List (Nat × Sym) :=
  [(46, .bin .sub .W64 (.bin .add .W64 (.reg .r15) (.reg .rax)) (.lit 48))]

/-- **`wCountGroup`'s edges.** -/
theorem wCountGroup_edges :
    edgeOk2 [(46, .reg .r12)] cCountGroup cCountGroup 14 wCountGroup.S0 Serial.writable = true ∧
    edgeOk2 wCountGroup_σ1 cCountGroup cCountBucket 14 wCountGroup.S1 Serial.writable = true := by
  decide +kernel

/-- `wCountGroup`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCountGroup_cov :
    (cCountGroup.dirty ++ Serial.writable).all (covered [(46, .reg .r12)] [] cCountGroup
        cCountGroup) = true ∧
    (cCountGroup.dirty ++ Serial.writable).all (covered wCountGroup_σ1 [] cCountGroup cCountBucket)
        = true := by
  decide +kernel

/-- **`wCountBucket`'s edges.** -/
theorem wCountBucket_edges :
    edgeOk2 [] cCountBucket (evJ 3551) 14 wCountBucket.S0 Serial.writable = true ∧
    edgeOk2 [] cCountBucket (evJ 3496) 14 wCountBucket.S0 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] cCountBucket (evJ 3550) 14
        wCountBucket.S1 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 [] cCountBucket (evJ 3526) 14 wCountBucket.S2 Serial.writable = true ∧
    edgeOk2 [] cCountBucket (evJ 3551) 14 wCountBucket.S3 Serial.writable = true ∧
    edgeOk2 [] cCountBucket (evJ 3496) 14 wCountBucket.S3 Serial.writable = true := by
  decide +kernel

/-- `wCountBucket`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCountBucket_cov :
    (cCountBucket.dirty ++ Serial.writable).all (covered [] [] cCountBucket (evJ 3551)) = true ∧
    (cCountBucket.dirty ++ Serial.writable).all (covered [] [] cCountBucket (evJ 3496)) = true ∧
    (cCountBucket.dirty ++ Serial.writable).all (covered [] [] cCountBucket (evJ 3526)) = true := by
  decide +kernel

/-- **`wCountPg`'s edges.** -/
theorem wCountPg_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rcx) (.reg .rax))] cCountPg cCountCell 14 wCountPg.S0
        Serial.writable = true := by
  decide +kernel

/-- `wCountPg`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCountPg_cov :
    (cCountPg.dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rcx) (.reg .rax))]
        [] cCountPg cCountCell) = true := by
  decide +kernel

/-- **`wCountCell`'s edges.** -/
theorem wCountCell_edges :
    edgeOk2 [] cCountCell (evJ 3551) 14 wCountCell.S0 (Serial.writable ++ [(14, 0, 32)]) = true ∧
    edgeOk2 [] cCountCell (evJ 3496) 14 wCountCell.S0 (Serial.writable ++ [(14, 0, 32)]) = true := by
  decide +kernel

/-- The ghosts of `wCurs4`'s leaf at `3584` (`cCurs4`). -/
def wCurs4_σ0 : List (Nat × Sym) :=
  [(46, .reg .rdi),
   (47, .bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.reg .rsi) (.lit 8)))]

/-- The ghosts of `wCurs4`'s leaf at `3607` (`cCurs1`). -/
def wCurs4_σ2 : List (Nat × Sym) :=
  [(46, .reg .rcx),
   (47, .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rsi) (.lit 8)))]

/-- **`wCurs4`'s edges.** -/
theorem wCurs4_edges :
    edgeOk2 wCurs4_σ0 cCurs4 cCurs4 14 wCurs4.S0 (Serial.writable ++ [(14, 0, 128)]) = true ∧
    edgeOk2 [] cCurs4 (evJ 3614) 14 wCurs4.S1 (Serial.writable ++ [(14, 0, 128)]) = true ∧
    edgeOk2 wCurs4_σ2 cCurs4 cCurs1 14 wCurs4.S2 (Serial.writable ++ [(14, 0, 128)]) = true := by
  decide +kernel

/-- The ghosts of `wCurs1`'s leaf at `3607` (`cCurs1`). -/
def wCurs1_σ0 : List (Nat × Sym) :=
  [(46, .reg .rcx),
   (47, .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rsi) (.lit 8)))]

/-- **`wCurs1`'s edges.** -/
theorem wCurs1_edges :
    edgeOk2 wCurs1_σ0 cCurs1 cCurs1 14 wCurs1.S0 (Serial.writable ++ [(14, 0, 8)]) = true ∧
    edgeOk2 [] cCurs1 (evJ 3614) 14 wCurs1.S0 (Serial.writable ++ [(14, 0, 8)]) = true := by
  decide +kernel

/-- The ghosts of `wTJ3496`'s leaf at `3511` (`cCountBucket`). -/
def wTJ3496_σ0 : List (Nat × Sym) :=
  [(46, .bin .sub .W64 (.bin .add .W64 (.reg .r15) (.reg .rax)) (.lit 48))]

/-- **`wTJ3496`'s edges.** -/
theorem wTJ3496_edges :
    edgeOk2 wTJ3496_σ0 (evJ 3496) cCountBucket 14 wTJ3496.S0 Serial.writable = true ∧
    edgeOk2 [(46, .reg .r12)] (evJ 3496) cCountGroup 14 wTJ3496.S1 Serial.writable = true := by
  decide +kernel

/-- `wTJ3496`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3496_cov :
    ((evJ 3496).dirty ++ Serial.writable).all (covered wTJ3496_σ0 [] (evJ 3496) cCountBucket) =
        true ∧
    ((evJ 3496).dirty ++ Serial.writable).all (covered [(46, .reg .r12)] [] (evJ 3496) cCountGroup)
        = true := by
  decide +kernel

/-- The ghosts of `wTJ3526`'s leaf at `3536` (`cCountPg`). -/
def wTJ3526_σ1 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wTJ3526`'s edges.** -/
theorem wTJ3526_edges :
    edgeOk2 wTJ3526_σ1 (evJ 3526) cCountPg 14 wTJ3526.S1 Serial.writable = true := by
  decide +kernel

/-- `wTJ3526`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3526_cov :
    ((evJ 3526).dirty ++ Serial.writable).all (covered wTJ3526_σ1 [] (evJ 3526) cCountPg) = true := by
  decide +kernel

/-- **`wTJ3550`'s edges.** -/
theorem wTJ3550_edges :
    edgeOk2 [] (evJ 3550) (evJ 3526) 14 wTJ3550.S0 Serial.writable = true := by
  decide +kernel

/-- `wTJ3550`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3550_cov :
    ((evJ 3550).dirty ++ Serial.writable).all (covered [] [] (evJ 3550) (evJ 3526)) = true := by
  decide +kernel

/-- The ghosts of `wTJ3551`'s leaf at `3584` (`cCurs4`). -/
def wTJ3551_σ1 : List (Nat × Sym) :=
  [(46, .reg .rdi),
   (47, .bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.reg .rsi) (.lit 8)))]

/-- The ghosts of `wTJ3551`'s leaf at `3607` (`cCurs1`). -/
def wTJ3551_σ2 : List (Nat × Sym) :=
  [(46, .reg .rcx),
   (47, .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rsi) (.lit 8)))]

/-- **`wTJ3551`'s edges.** -/
theorem wTJ3551_edges :
    edgeOk2 [] (evJ 3551) (evJ 3614) 14 wTJ3551.S0 Serial.writable = true ∧
    edgeOk2 wTJ3551_σ1 (evJ 3551) cCurs4 14 wTJ3551.S1 Serial.writable = true ∧
    edgeOk2 wTJ3551_σ2 (evJ 3551) cCurs1 14 wTJ3551.S2 Serial.writable = true := by
  decide +kernel

/-- `wTJ3551`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3551_cov :
    ((evJ 3551).dirty ++ Serial.writable).all (covered [] [] (evJ 3551) (evJ 3614)) = true ∧
    ((evJ 3551).dirty ++ Serial.writable).all (covered wTJ3551_σ1 [] (evJ 3551) cCurs4) = true ∧
    ((evJ 3551).dirty ++ Serial.writable).all (covered wTJ3551_σ2 [] (evJ 3551) cCurs1) = true := by
  decide +kernel

/-- **`wTJ3614`'s edges.** -/
theorem wTJ3614_edges :
    edgeOk2 [] (evJ 3614) (evJ 3620) 14 wTJ3614.S0 Serial.writable = true ∧
    callOk2 [] [] [] (evJ 3614) (evJ 3620) 14 wTJ3614.S1 Serial.writable [] [] = true := by
  decide +kernel

/-- `wTJ3614`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3614_cov :
    ((evJ 3614).dirty ++ Serial.writable).all (covered [] [] (evJ 3614) (evJ 3620)) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
