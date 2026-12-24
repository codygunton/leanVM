module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s head` in `segments::run` (x86-64): the walks from its cuts (`Merge.HeadCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wHead := run code jumpTargets headCuts cHead.i cHead.S
sym_walk wAllocA := run code jumpTargets headCuts cAllocA.i cAllocA.S
sym_walk wVecA := run code jumpTargets headCuts cVecA.i cVecA.S
sym_walk wOneA := run code jumpTargets headCuts cOneA.i cOneA.S
sym_walk wSteps := run code jumpTargets headCuts cSteps.i cSteps.S
sym_walk wAllocB := run code jumpTargets headCuts cAllocB.i cAllocB.S
sym_walk wVecB16 := run code jumpTargets headCuts cVecB16.i cVecB16.S
sym_walk wVecB4 := run code jumpTargets headCuts cVecB4.i cVecB4.S
sym_walk wOneB := run code jumpTargets headCuts cOneB.i cOneB.S
sym_walk wCmp := run code jumpTargets headCuts cCmp.i cCmp.S
sym_walk wBcmp := run code jumpTargets headCuts cBcmp.i cBcmp.S

/-! ## The edges

Each leaf at a cut of the first half is checked against the cut's template with its ghosts `σ`
(written from `Edge.autoσ`; regions from `14` new at the edge) and the bytes it writes (`lim`,
each write's, `Edge.autoLim`). -/

@[expose] public section

/-- **`wHead`'s edges.** -/
theorem wHead_edges :
    edgeOk2 [(50, .load 14 0 8), (139, .lit 8)] cHead cSteps 14 wHead.S1 [(0, 136, 144), (0, 176,
        184), (0, 248, 256)] = true ∧
    callOk2 [(50, .load 14 0 8)] [(.rax, 70)] [] cHead cAllocA 14 wHead.S2 [(0, 0, 8), (0, 176,
        184), (0, 248, 256)] [] [] = true := by
  decide +kernel

/-- `wHead`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wHead_cov :
    (cHead.dirty ++ baseLim [(0, 136, 144), (0, 176, 184), (0, 248, 256)]).all (covered [(50, .load
        14 0 8), (139, .lit 8)] [] cHead cSteps) = true := by
  decide +kernel

/-- The ghosts of `wAllocA`'s leaf at `2275` (`cVecA`). -/
def wAllocA_σ1 : List (Nat × Sym) :=
  [(139, .var 70),
   (71, .lit 0),
   (46, .bin .add .W64 (.var 130) (.lit 0)),
   (47, .bin .add .W64 (.var 133) (.lit 0)),
   (48, .bin .add .W64 (.var 70) (.lit 0))]

/-- The ghosts of `wAllocA`'s leaf at `2306` (`cOneA`). -/
def wAllocA_σ2 : List (Nat × Sym) :=
  [(139, .var 70),
   (72, .lit 0),
   (46, .bin .add .W64 (.var 130) (.bin .mul .W64 (.lit 0) (.lit 8))),
   (47, .bin .add .W64 (.var 133) (.bin .mul .W64 (.lit 0) (.lit 8))),
   (48, .bin .add .W64 (.var 70) (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- **`wAllocA`'s edges.** -/
theorem wAllocA_edges :
    edgeOk2 wAllocA_σ1 cAllocA cVecA 14 wAllocA.S1 [(0, 136, 144)] = true ∧
    edgeOk2 wAllocA_σ2 cAllocA cOneA 14 wAllocA.S2 [(0, 136, 144)] = true := by
  decide +kernel

/-- `wAllocA`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wAllocA_cov :
    (cAllocA.dirty ++ baseLim [(0, 136, 144)]).all (covered wAllocA_σ1 [] cAllocA cVecA) = true ∧
    (cAllocA.dirty ++ baseLim [(0, 136, 144)]).all (covered wAllocA_σ2 [] cAllocA cOneA) = true := by
  decide +kernel

/-- The ghosts of `wVecA`'s leaf at `2275` (`cVecA`). -/
def wVecA_σ0 : List (Nat × Sym) :=
  [(71, .bin .add .W64 (.lit 64) (.var 71)),
   (46, .bin .add .W64 (.var 130) (.bin .add .W64 (.lit 64) (.var 71))),
   (47, .bin .add .W64 (.var 133) (.bin .add .W64 (.lit 64) (.var 71))),
   (48, .bin .add .W64 (.var 139) (.bin .add .W64 (.lit 64) (.var 71)))]

/-- The bytes `wVecA`'s leaf to `2275` writes. -/
def wVecA_lim0 : List (Nat × Nat × Nat) :=
  [(16, 56, 64),
   (16, 48, 56),
   (16, 40, 48),
   (16, 32, 40),
   (16, 24, 32),
   (16, 16, 24),
   (16, 8, 16),
   (16, 0, 8)]

/-- The bytes `wVecA`'s leaf to `2317` writes. -/
def wVecA_lim1 : List (Nat × Nat × Nat) :=
  [(16, 56, 64),
   (16, 48, 56),
   (16, 40, 48),
   (16, 32, 40),
   (16, 24, 32),
   (16, 16, 24),
   (16, 8, 16),
   (16, 0, 8)]

/-- The ghosts of `wVecA`'s leaf at `2306` (`cOneA`). -/
def wVecA_σ1 : List (Nat × Sym) :=
  [(72, .var 138),
   (46, .bin .add .W64 (.var 130) (.bin .mul .W64 (.var 138) (.lit 8))),
   (47, .bin .add .W64 (.var 133) (.bin .mul .W64 (.var 138) (.lit 8))),
   (48, .bin .add .W64 (.var 139) (.bin .mul .W64 (.var 138) (.lit 8)))]

/-- **`wVecA`'s edges.** -/
theorem wVecA_edges :
    edgeOk2 wVecA_σ0 cVecA cVecA 14 wVecA.S0 wVecA_lim0 = true ∧
    edgeOk2 [] cVecA cSteps 14 wVecA.S1 wVecA_lim1 = true ∧
    edgeOk2 wVecA_σ1 cVecA cOneA 14 wVecA.S1 wVecA_lim1 = true := by
  decide +kernel

/-- `wVecA`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wVecA_cov :
    (cVecA.dirty ++ baseLim wVecA_lim0).all (covered wVecA_σ0 [] cVecA cVecA) = true ∧
    (cVecA.dirty ++ baseLim wVecA_lim1).all (covered [] [] cVecA cSteps) = true ∧
    (cVecA.dirty ++ baseLim wVecA_lim1).all (covered wVecA_σ1 [] cVecA cOneA) = true := by
  decide +kernel

/-- The ghosts of `wOneA`'s leaf at `2306` (`cOneA`). -/
def wOneA_σ0 : List (Nat × Sym) :=
  [(72, .bin .add .W64 (.var 72) (.lit 1)),
   (46, .bin .add .W64 (.var 130) (.bin .mul .W64 (.bin .add .W64 (.var 72) (.lit 1)) (.lit 8))),
   (47, .bin .add .W64 (.var 133) (.bin .mul .W64 (.bin .add .W64 (.var 72) (.lit 1)) (.lit 8))),
   (48, .bin .add .W64 (.var 139) (.bin .mul .W64 (.bin .add .W64 (.var 72) (.lit 1)) (.lit 8)))]

/-- **`wOneA`'s edges.** -/
theorem wOneA_edges :
    edgeOk2 wOneA_σ0 cOneA cOneA 14 wOneA.S0 [(16, 0, 8)] = true ∧
    edgeOk2 [] cOneA cSteps 14 wOneA.S0 [(16, 0, 8)] = true := by
  decide +kernel

/-- `wOneA`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wOneA_cov :
    (cOneA.dirty ++ baseLim [(16, 0, 8)]).all (covered wOneA_σ0 [] cOneA cOneA) = true ∧
    (cOneA.dirty ++ baseLim [(16, 0, 8)]).all (covered [] [] cOneA cSteps) = true := by
  decide +kernel

/-- **`wSteps`'s edges.** -/
theorem wSteps_edges :
    edgeOk2 [] cSteps cFailA 14 wSteps.S0 [(4, 264, 272)] = true ∧
    edgeOk2 [(73, .lit 8)] cSteps cCmp 14 wSteps.S1 [(0, 96, 100), (4, 264, 272)] = true ∧
    callOk2 [] [(.rax, 73)] [] cSteps cAllocB 14 wSteps.S2 [(0, 0, 8), (0, 96, 100), (4, 264, 272)]
        [] [] = true := by
  decide +kernel

/-- `wSteps`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wSteps_cov :
    (cSteps.dirty ++ baseLim [(4, 264, 272)]).all (covered [] [] cSteps cFailA) = true ∧
    (cSteps.dirty ++ baseLim [(0, 96, 100), (4, 264, 272)]).all (covered [(73, .lit 8)] [] cSteps
        cCmp) = true := by
  decide +kernel

/-- The ghosts of `wAllocB`'s leaf at `2363` (`cVecB16`). -/
def wAllocB_σ1 : List (Nat × Sym) :=
  [(74, .lit 0),
   (75, .bin .add .W64 (.var 51) (.lit 632)),
   (76, .bin .sub .W64 (.var 52) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 15)))),
   (77, .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 15)) (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 15))),
   (46, .bin .sub .W64 (.bin .add .W64 (.var 51) (.lit 632)) (.lit 632)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- The ghosts of `wAllocB`'s leaf at `2413` (`cVecB4`). -/
def wAllocB_σ2 : List (Nat × Sym) :=
  [(74, .lit 0),
   (75, .bin .add .W64 (.lit 152) (.var 51)),
   (76, .bin .sub .W64 (.var 52) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)) (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 152) (.var 51)) (.lit 152)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- The ghosts of `wAllocB`'s leaf at `2430` (`cOneB`). -/
def wAllocB_σ3 : List (Nat × Sym) :=
  [(74, .lit 0),
   (75, .bin .add .W64 (.lit 32) (.var 51)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- **`wAllocB`'s edges.** -/
theorem wAllocB_edges :
    edgeOk2 wAllocB_σ1 cAllocB cVecB16 14 wAllocB.S1 [] = true ∧
    edgeOk2 wAllocB_σ2 cAllocB cVecB4 14 wAllocB.S2 [] = true ∧
    edgeOk2 wAllocB_σ3 cAllocB cOneB 14 wAllocB.S3 [] = true := by
  decide +kernel

/-- `wAllocB`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wAllocB_cov :
    (cAllocB.dirty ++ baseLim []).all (covered wAllocB_σ1 [] cAllocB cVecB16) = true ∧
    (cAllocB.dirty ++ baseLim []).all (covered wAllocB_σ2 [] cAllocB cVecB4) = true ∧
    (cAllocB.dirty ++ baseLim []).all (covered wAllocB_σ3 [] cAllocB cOneB) = true := by
  decide +kernel

/-- The ghosts of `wVecB16`'s leaf at `2363` (`cVecB16`). -/
def wVecB16_σ0 : List (Nat × Sym) :=
  [(74, .bin .add .W64 (.lit 16) (.var 74)),
   (75, .bin .add .W64 (.lit 640) (.var 75)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 640) (.var 75)) (.lit 632)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .add .W64 (.lit 16) (.var 74)) (.lit 8)))]

/-- The bytes `wVecB16`'s leaf to `2363` writes. -/
def wVecB16_lim0 : List (Nat × Nat × Nat) :=
  [(15, 104, 112),
   (15, 96, 104),
   (15, 120, 128),
   (15, 112, 120),
   (15, 72, 80),
   (15, 64, 72),
   (15, 88, 96),
   (15, 80, 88),
   (15, 40, 48),
   (15, 32, 40),
   (15, 56, 64),
   (15, 48, 56),
   (15, 8, 16),
   (15, 0, 8),
   (15, 24, 32),
   (15, 16, 24)]

/-- The ghosts of `wVecB16`'s leaf at `2430` (`cOneB`). -/
def wVecB16_σ1 : List (Nat × Sym) :=
  [(74, .var 76),
   (75, .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.var 76) (.lit 8)))]

/-- The bytes `wVecB16`'s leaf to `2430` writes. -/
def wVecB16_lim1 : List (Nat × Nat × Nat) :=
  [(15, 104, 112),
   (15, 96, 104),
   (15, 120, 128),
   (15, 112, 120),
   (15, 72, 80),
   (15, 64, 72),
   (15, 88, 96),
   (15, 80, 88),
   (15, 40, 48),
   (15, 32, 40),
   (15, 56, 64),
   (15, 48, 56),
   (15, 8, 16),
   (15, 0, 8),
   (15, 24, 32),
   (15, 16, 24)]

/-- The ghosts of `wVecB16`'s leaf at `2413` (`cVecB4`). -/
def wVecB16_σ2 : List (Nat × Sym) :=
  [(74, .var 76),
   (75, .bin .add .W64 (.lit 152) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))),
   (76, .bin .sub .W64 (.var 52) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)) (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 152) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))) (.lit 152)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.var 76) (.lit 8)))]

/-- The bytes `wVecB16`'s leaf to `2413` writes. -/
def wVecB16_lim2 : List (Nat × Nat × Nat) :=
  [(15, 104, 112),
   (15, 96, 104),
   (15, 120, 128),
   (15, 112, 120),
   (15, 72, 80),
   (15, 64, 72),
   (15, 88, 96),
   (15, 80, 88),
   (15, 40, 48),
   (15, 32, 40),
   (15, 56, 64),
   (15, 48, 56),
   (15, 8, 16),
   (15, 0, 8),
   (15, 24, 32),
   (15, 16, 24)]

/-- **`wVecB16`'s edges.** -/
theorem wVecB16_edges :
    edgeOk2 wVecB16_σ0 cVecB16 cVecB16 14 wVecB16.S0 wVecB16_lim0 = true ∧
    edgeOk2 wVecB16_σ1 cVecB16 cOneB 14 wVecB16.S1 wVecB16_lim1 = true ∧
    edgeOk2 wVecB16_σ2 cVecB16 cVecB4 14 wVecB16.S2 wVecB16_lim2 = true := by
  decide +kernel

/-- `wVecB16`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wVecB16_cov :
    (cVecB16.dirty ++ baseLim wVecB16_lim0).all (covered wVecB16_σ0 [] cVecB16 cVecB16) = true ∧
    (cVecB16.dirty ++ baseLim wVecB16_lim1).all (covered wVecB16_σ1 [] cVecB16 cOneB) = true ∧
    (cVecB16.dirty ++ baseLim wVecB16_lim2).all (covered wVecB16_σ2 [] cVecB16 cVecB4) = true := by
  decide +kernel

/-- The ghosts of `wVecB4`'s leaf at `2413` (`cVecB4`). -/
def wVecB4_σ0 : List (Nat × Sym) :=
  [(74, .bin .add .W64 (.lit 4) (.var 74)),
   (75, .bin .add .W64 (.lit 160) (.var 75)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 160) (.var 75)) (.lit 152)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 74)) (.lit 8)))]

/-- The bytes `wVecB4`'s leaf to `2413` writes. -/
def wVecB4_lim0 : List (Nat × Nat × Nat) :=
  [(15, 8, 16),
   (15, 0, 8),
   (15, 24, 32),
   (15, 16, 24)]

/-- The ghosts of `wVecB4`'s leaf at `2430` (`cOneB`). -/
def wVecB4_σ1 : List (Nat × Sym) :=
  [(74, .var 76),
   (75, .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.var 76) (.lit 8)))]

/-- The bytes `wVecB4`'s leaf to `2430` writes. -/
def wVecB4_lim1 : List (Nat × Nat × Nat) :=
  [(15, 8, 16),
   (15, 0, 8),
   (15, 24, 32),
   (15, 16, 24)]

/-- **`wVecB4`'s edges.** -/
theorem wVecB4_edges :
    edgeOk2 wVecB4_σ0 cVecB4 cVecB4 14 wVecB4.S0 wVecB4_lim0 = true ∧
    edgeOk2 wVecB4_σ1 cVecB4 cOneB 14 wVecB4.S1 wVecB4_lim1 = true := by
  decide +kernel

/-- `wVecB4`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wVecB4_cov :
    (cVecB4.dirty ++ baseLim wVecB4_lim0).all (covered wVecB4_σ0 [] cVecB4 cVecB4) = true ∧
    (cVecB4.dirty ++ baseLim wVecB4_lim1).all (covered wVecB4_σ1 [] cVecB4 cOneB) = true := by
  decide +kernel

/-- The ghosts of `wOneB`'s leaf at `2430` (`cOneB`). -/
def wOneB_σ0 : List (Nat × Sym) :=
  [(74, .bin .add .W64 (.var 74) (.lit 1)),
   (75, .bin .add .W64 (.lit 40) (.var 75)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 40) (.var 75)) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .add .W64 (.var 74) (.lit 1)) (.lit 8)))]

/-- **`wOneB`'s edges.** -/
theorem wOneB_edges :
    edgeOk2 wOneB_σ0 cOneB cOneB 14 wOneB.S0 [(15, 0, 8)] = true ∧
    edgeOk2 [] cOneB cCmp 14 wOneB.S0 [(15, 0, 8)] = true := by
  decide +kernel

/-- `wOneB`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wOneB_cov :
    (cOneB.dirty ++ baseLim [(15, 0, 8)]).all (covered wOneB_σ0 [] cOneB cOneB) = true ∧
    (cOneB.dirty ++ baseLim [(15, 0, 8)]).all (covered [] [] cOneB cCmp) = true := by
  decide +kernel

/-- **`wCmp`'s edges.** -/
theorem wCmp_edges :
    edgeOk2 [] cCmp cFailB 14 wCmp.S0 [(0, 692, 696)] = true ∧
    edgeOk2 [] cCmp cFailB 14 wCmp.S1 [(0, 952, 960), (0, 692, 696)] = true ∧
    edgeOk2 [] cCmp cFailB 14 wCmp.S2 [(0, 952, 960), (0, 692, 696)] = true ∧
    callOk2 [] [] [] cCmp cBcmp 14 wCmp.S3 [(0, 0, 8), (0, 952, 960), (0, 692, 696)] [] [] = true := by
  decide +kernel

/-- `wCmp`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wCmp_cov :
    (cCmp.dirty ++ baseLim [(0, 692, 696)]).all (covered [] [] cCmp cFailB) = true ∧
    (cCmp.dirty ++ baseLim [(0, 952, 960), (0, 692, 696)]).all (covered [] [] cCmp cFailB) = true ∧
    (cCmp.dirty ++ baseLim [(0, 952, 960), (0, 692, 696)]).all (covered [] [] cCmp cFailB) = true := by
  decide +kernel

/-- **`wBcmp`'s edges.** -/
theorem wBcmp_edges :
    edgeOk2 [] cBcmp cFailB 14 wBcmp.S0 [] = true ∧
    edgeOk2 [] cBcmp cSeedsIn 14 wBcmp.S1 [] = true ∧
    callOk2 [] [] [] cBcmp cSeedsIn 14 wBcmp.S2 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- `wBcmp`'s dirty ranges and writes to the base regions lie in its targets' dirty ranges. -/
theorem wBcmp_cov :
    (cBcmp.dirty ++ baseLim []).all (covered [] [] cBcmp cFailB) = true ∧
    (cBcmp.dirty ++ baseLim []).all (covered [] [] cBcmp cSeedsIn) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
