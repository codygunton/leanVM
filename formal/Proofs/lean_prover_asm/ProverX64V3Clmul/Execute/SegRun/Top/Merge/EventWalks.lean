module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s events in `segments::run` (x86-64): the walks from its cuts (`Merge.EventCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wEvents0 := run code jumpTargets evCuts cEvents0.i cEvents0.S
sym_walk wEv := run code jumpTargets evCuts cEv.i cEv.S
sym_walk wCl3222 := run code jumpTargets evCuts cCl2.i cCl2.S
sym_walk wPg3120 := run code jumpTargets evCuts (evPg 3120 .rax).i (evPg 3120 .rax).S
sym_walk wPg3187 := run code jumpTargets evCuts (evPg 3187 .rcx).i (evPg 3187 .rcx).S
sym_walk wPg3209 := run code jumpTargets evCuts (evPg 3209 .r8).i (evPg 3209 .r8).S
sym_walk wPg3220 := run code jumpTargets evCuts (evPg 3220 .r8).i (evPg 3220 .r8).S
sym_walk wPg3246 := run code jumpTargets evCuts (evPg 3246 .rcx).i (evPg 3246 .rcx).S
sym_walk wPg3269 := run code jumpTargets evCuts (evPg 3269 .rax).i (evPg 3269 .rax).S
sym_walk wPg3311 := run code jumpTargets evCuts (evPg 3311 .rcx).i (evPg 3311 .rcx).S
sym_walk wPg3334 := run code jumpTargets evCuts (evPg 3334 .rax).i (evPg 3334 .rax).S
sym_walk wCl3122 := run code jumpTargets evCuts (evCl 3122 .rdx .rcx).i (evCl 3122 .rdx .rcx).S
sym_walk wCl3189 := run code jumpTargets evCuts (evCl 3189 .rcx .rax).i (evCl 3189 .rcx .rax).S
sym_walk wCl3211 := run code jumpTargets evCuts (evCl 3211 .rcx .rdx).i (evCl 3211 .rcx .rdx).S
sym_walk wCl3248 := run code jumpTargets evCuts (evCl 3248 .rcx .rdx).i (evCl 3248 .rcx .rdx).S
sym_walk wCl3271 := run code jumpTargets evCuts (evCl 3271 .rdx .rcx).i (evCl 3271 .rdx .rcx).S
sym_walk wCl3313 := run code jumpTargets evCuts (evCl 3313 .rcx .rdx).i (evCl 3313 .rcx .rdx).S
sym_walk wCl3336 := run code jumpTargets evCuts (evCl 3336 .rdx .rcx).i (evCl 3336 .rdx .rcx).S
sym_walk wJ3064 := run code jumpTargets evCuts (evJ 3064).i (evJ 3064).S
sym_walk wJ3152 := run code jumpTargets evCuts (evJ 3152).i (evJ 3152).S
sym_walk wJ3166 := run code jumpTargets evCuts (evJ 3166).i (evJ 3166).S
sym_walk wJ3291 := run code jumpTargets evCuts (evJ 3291).i (evJ 3291).S
sym_walk wJ3373 := run code jumpTargets evCuts (evJ 3373).i (evJ 3373).S
sym_walk wJ3383 := run code jumpTargets evCuts (evJ 3383).i (evJ 3383).S
sym_walk wJ3394 := run code jumpTargets evCuts (evJ 3394).i (evJ 3394).S
sym_walk wJ3411 := run code jumpTargets evCuts (evJ 3411).i (evJ 3411).S
sym_walk wJ3419 := run code jumpTargets evCuts (evJ 3419).i (evJ 3419).S
sym_walk wJ3437 := run code jumpTargets evCuts (evJ 3437).i (evJ 3437).S
sym_walk wJ3449 := run code jumpTargets evCuts (evJ 3449).i (evJ 3449).S
sym_walk wJ3467 := run code jumpTargets evCuts (evJ 3467).i (evJ 3467).S

/-! ## The edges

Each leaf at a cut of the second half is checked against the cut's template (`Merge.Table2`)
with its ghosts `σ` (written from `Edge.autoσ`; the regions past the target's first `p` new at
the edge), its writes within the writable regions and the windows it writes (`lim`). A leaf
whose window writes are not covered by the target's dirty ranges writes outer memory
(`At2.next_out`). -/

@[expose] public section

/-- **`wEvents0`'s edges.** -/
theorem wEvents0_edges :
    edgeOk2 [(46, .var 54)] cEvents0 cCounts0 14 wEvents0.S0 Serial.writable = true ∧
    edgeOk2 [(46, .bin .sub .W64 (.reg .r13) (.lit 8))] cEvents0 cEv 14 wEvents0.S1 Serial.writable
        = true := by
  decide +kernel

/-- `wEvents0`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wEvents0_cov :
    (cEvents0.dirty ++ Serial.writable).all (covered [(46, .var 54)] [] cEvents0 cCounts0) = true ∧
    (cEvents0.dirty ++ Serial.writable).all (covered [(46, .bin .sub .W64 (.reg .r13) (.lit 8))] []
        cEvents0 cEv) = true := by
  decide +kernel

/-- The ghosts of `wEv`'s leaf at `3120` (`(evPg 3120 .rax)`). -/
def wEv_σ2 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- The ghosts of `wEv`'s leaf at `3187` (`(evPg 3187 .rcx)`). -/
def wEv_σ6 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- The ghosts of `wEv`'s leaf at `3311` (`(evPg 3311 .rcx)`). -/
def wEv_σ10 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- The ghosts of `wEv`'s leaf at `3246` (`(evPg 3246 .rcx)`). -/
def wEv_σ12 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- The ghosts of `wEv`'s leaf at `3209` (`(evPg 3209 .r8)`). -/
def wEv_σ14 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wEv`'s edges.** -/
theorem wEv_edges :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] cEv (evJ 3411) 14 wEv.S0 Serial.writable
        [(3, 0, 768)] [] = true ∧
    edgeOk2 wEv_σ2 cEv (evPg 3120 .rax) 14 wEv.S2 Serial.writable = true ∧
    edgeOk2 [] cEv (evJ 3064) 14 wEv.S3 Serial.writable = true ∧
    edgeOk2 [] cEv (evJ 3064) 14 wEv.S4 Serial.writable = true ∧
    edgeOk2 wEv_σ6 cEv (evPg 3187 .rcx) 14 wEv.S6 Serial.writable = true ∧
    edgeOk2 [] cEv (evJ 3064) 14 wEv.S7 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] cEv (evJ 3064) 14 wEv.S8 Serial.writable
        [(3, 0, 768)] [] = true ∧
    edgeOk2 wEv_σ10 cEv (evPg 3311 .rcx) 14 wEv.S10 Serial.writable = true ∧
    edgeOk2 wEv_σ12 cEv (evPg 3246 .rcx) 14 wEv.S12 Serial.writable = true ∧
    edgeOk2 [] cEv cFailA 14 wEv.S13 Serial.writable = true ∧
    edgeOk2 wEv_σ14 cEv (evPg 3209 .r8) 14 wEv.S14 Serial.writable = true ∧
    edgeOk2 [] cEv cFailA 14 wEv.S15 Serial.writable = true := by
  decide +kernel

/-- `wEv`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wEv_cov :
    (cEv.dirty ++ Serial.writable).all (covered wEv_σ2 [] cEv (evPg 3120 .rax)) = true ∧
    (cEv.dirty ++ Serial.writable).all (covered [] [] cEv (evJ 3064)) = true ∧
    (cEv.dirty ++ Serial.writable).all (covered wEv_σ6 [] cEv (evPg 3187 .rcx)) = true ∧
    (cEv.dirty ++ Serial.writable).all (covered wEv_σ10 [] cEv (evPg 3311 .rcx)) = true ∧
    (cEv.dirty ++ Serial.writable).all (covered wEv_σ12 [] cEv (evPg 3246 .rcx)) = true ∧
    (cEv.dirty ++ Serial.writable).all (covered [] [] cEv cFailA) = true ∧
    (cEv.dirty ++ Serial.writable).all (covered wEv_σ14 [] cEv (evPg 3209 .r8)) = true := by
  decide +kernel

/-- **`wCl3222`'s edges.** -/
theorem wCl3222_edges :
    edgeOk2 [] cCl2 cFailA 14 wCl3222.S0 Serial.writable = true ∧
    edgeOk2 [] cCl2 cFailA 14 wCl3222.S1 Serial.writable = true ∧
    edgeOk2 [] cCl2 (evJ 3064) 14 wCl3222.S2 Serial.writable = true ∧
    edgeOk2 [] cCl2 cFailA 14 wCl3222.S2 Serial.writable = true := by
  decide +kernel

/-- `wCl3222`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCl3222_cov :
    (cCl2.dirty ++ Serial.writable).all (covered [] [] cCl2 cFailA) = true ∧
    (cCl2.dirty ++ Serial.writable).all (covered [] [] cCl2 (evJ 3064)) = true := by
  decide +kernel

/-- **`wPg3120`'s edges.** -/
theorem wPg3120_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rdx) (.reg .rcx))] (evPg 3120 .rax) (evCl 3122 .rdx .rcx)
        14 wPg3120.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3120`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3120_cov :
    ((evPg 3120 .rax).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rdx) (.reg
        .rcx))] [] (evPg 3120 .rax) (evCl 3122 .rdx .rcx)) = true := by
  decide +kernel

/-- **`wPg3187`'s edges.** -/
theorem wPg3187_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rcx) (.reg .rax))] (evPg 3187 .rcx) (evCl 3189 .rcx .rax)
        14 wPg3187.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3187`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3187_cov :
    ((evPg 3187 .rcx).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rcx) (.reg
        .rax))] [] (evPg 3187 .rcx) (evCl 3189 .rcx .rax)) = true := by
  decide +kernel

/-- **`wPg3209`'s edges.** -/
theorem wPg3209_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rcx) (.reg .rdx))] (evPg 3209 .r8) (evCl 3211 .rcx .rdx) 14
        wPg3209.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3209`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3209_cov :
    ((evPg 3209 .r8).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rcx) (.reg
        .rdx))] [] (evPg 3209 .r8) (evCl 3211 .rcx .rdx)) = true := by
  decide +kernel

/-- The ghosts of `wPg3220`'s leaf at `3222` (`cCl2`). -/
def wPg3220_σ0 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.reg .rdx)),
   (47, .bin .add .W64 (.reg .rax) (.reg .rsi))]

/-- **`wPg3220`'s edges.** -/
theorem wPg3220_edges :
    edgeOk2 wPg3220_σ0 (evPg 3220 .r8) cCl2 14 wPg3220.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3220`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3220_cov :
    ((evPg 3220 .r8).dirty ++ Serial.writable).all (covered wPg3220_σ0 [] (evPg 3220 .r8) cCl2) =
        true := by
  decide +kernel

/-- **`wPg3246`'s edges.** -/
theorem wPg3246_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rcx) (.reg .rdx))] (evPg 3246 .rcx) (evCl 3248 .rcx .rdx)
        14 wPg3246.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3246`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3246_cov :
    ((evPg 3246 .rcx).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rcx) (.reg
        .rdx))] [] (evPg 3246 .rcx) (evCl 3248 .rcx .rdx)) = true := by
  decide +kernel

/-- **`wPg3269`'s edges.** -/
theorem wPg3269_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rdx) (.reg .rcx))] (evPg 3269 .rax) (evCl 3271 .rdx .rcx)
        14 wPg3269.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3269`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3269_cov :
    ((evPg 3269 .rax).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rdx) (.reg
        .rcx))] [] (evPg 3269 .rax) (evCl 3271 .rdx .rcx)) = true := by
  decide +kernel

/-- **`wPg3311`'s edges.** -/
theorem wPg3311_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rcx) (.reg .rdx))] (evPg 3311 .rcx) (evCl 3313 .rcx .rdx)
        14 wPg3311.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3311`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3311_cov :
    ((evPg 3311 .rcx).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rcx) (.reg
        .rdx))] [] (evPg 3311 .rcx) (evCl 3313 .rcx .rdx)) = true := by
  decide +kernel

/-- **`wPg3334`'s edges.** -/
theorem wPg3334_edges :
    edgeOk2 [(46, .bin .add .W64 (.reg .rdx) (.reg .rcx))] (evPg 3334 .rax) (evCl 3336 .rdx .rcx)
        14 wPg3334.S0 Serial.writable = true := by
  decide +kernel

/-- `wPg3334`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wPg3334_cov :
    ((evPg 3334 .rax).dirty ++ Serial.writable).all (covered [(46, .bin .add .W64 (.reg .rdx) (.reg
        .rcx))] [] (evPg 3334 .rax) (evCl 3336 .rdx .rcx)) = true := by
  decide +kernel

/-- **`wCl3122`'s edges.** -/
theorem wCl3122_edges :
    edgeOk2 [] (evCl 3122 .rdx .rcx) (evJ 3064) 14 wCl3122.S0 (Serial.writable ++ [(14, 0, 32)]) =
        true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3122 .rdx .rcx) (evJ 3152) 14
        wCl3122.S1 (Serial.writable ++ [(14, 0, 32)]) [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3122 .rdx .rcx) (evJ 3394) 14
        wCl3122.S2 Serial.writable [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3122 .rdx .rcx) (evJ 3394) 14
        wCl3122.S3 Serial.writable [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3122 .rdx .rcx) (evJ 3394) 14
        wCl3122.S4 Serial.writable [(3, 0, 768)] [] = true := by
  decide +kernel

/-- **`wCl3189`'s edges.** -/
theorem wCl3189_edges :
    edgeOk2 [] (evCl 3189 .rcx .rax) (evJ 3064) 14 wCl3189.S0 Serial.writable = true ∧
    edgeOk2 [] (evCl 3189 .rcx .rax) cFailA 14 wCl3189.S0 Serial.writable = true := by
  decide +kernel

/-- `wCl3189`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCl3189_cov :
    ((evCl 3189 .rcx .rax).dirty ++ Serial.writable).all (covered [] [] (evCl 3189 .rcx .rax) (evJ
        3064)) = true ∧
    ((evCl 3189 .rcx .rax).dirty ++ Serial.writable).all (covered [] [] (evCl 3189 .rcx .rax)
        cFailA) = true := by
  decide +kernel

/-- The ghosts of `wCl3211`'s leaf at `3220` (`(evPg 3220 .r8)`). -/
def wCl3211_σ3 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wCl3211`'s edges.** -/
theorem wCl3211_edges :
    edgeOk2 [] (evCl 3211 .rcx .rdx) cFailA 14 wCl3211.S0 Serial.writable = true ∧
    edgeOk2 [] (evCl 3211 .rcx .rdx) cFailA 14 wCl3211.S1 Serial.writable = true ∧
    edgeOk2 wCl3211_σ3 (evCl 3211 .rcx .rdx) (evPg 3220 .r8) 14 wCl3211.S3 Serial.writable = true := by
  decide +kernel

/-- `wCl3211`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCl3211_cov :
    ((evCl 3211 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3211 .rcx .rdx)
        cFailA) = true ∧
    ((evCl 3211 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3211_σ3 [] (evCl 3211 .rcx
        .rdx) (evPg 3220 .r8)) = true := by
  decide +kernel

/-- The ghosts of `wCl3248`'s leaf at `3311` (`(evPg 3311 .rcx)`). -/
def wCl3248_σ2 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- The ghosts of `wCl3248`'s leaf at `3269` (`(evPg 3269 .rax)`). -/
def wCl3248_σ5 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wCl3248`'s edges.** -/
theorem wCl3248_edges :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3248 .rcx .rdx) (evJ 3064) 14
        wCl3248.S0 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 wCl3248_σ2 (evCl 3248 .rcx .rdx) (evPg 3311 .rcx) 14 wCl3248.S2 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3248 .rcx .rdx) (evJ 3437) 14
        wCl3248.S3 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 wCl3248_σ5 (evCl 3248 .rcx .rdx) (evPg 3269 .rax) 14 wCl3248.S5 Serial.writable = true := by
  decide +kernel

/-- `wCl3248`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCl3248_cov :
    ((evCl 3248 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3248_σ2 [] (evCl 3248 .rcx
        .rdx) (evPg 3311 .rcx)) = true ∧
    ((evCl 3248 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3248_σ5 [] (evCl 3248 .rcx
        .rdx) (evPg 3269 .rax)) = true := by
  decide +kernel

/-- **`wCl3271`'s edges.** -/
theorem wCl3271_edges :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evJ 3383) 14 wCl3271.S0 (Serial.writable ++ [(14, 0, 32)]) =
        true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3271 .rdx .rcx) (evJ 3373) 14
        wCl3271.S1 (Serial.writable ++ [(14, 0, 32)]) [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3271 .rdx .rcx) (evJ 3291) 14
        wCl3271.S2 Serial.writable [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3271 .rdx .rcx) (evJ 3291) 14
        wCl3271.S3 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evJ 3383) 14 wCl3271.S4 (Serial.writable ++ [(14, 0, 32)]) =
        true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3271 .rdx .rcx) (evJ 3291) 14
        wCl3271.S5 Serial.writable [(3, 0, 768)] [] = true := by
  decide +kernel

/-- The ghosts of `wCl3313`'s leaf at `3334` (`(evPg 3334 .rax)`). -/
def wCl3313_σ3 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wCl3313`'s edges.** -/
theorem wCl3313_edges :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3313 .rcx .rdx) (evJ 3064) 14
        wCl3313.S0 Serial.writable [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3313 .rcx .rdx) (evJ 3449) 14
        wCl3313.S1 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 wCl3313_σ3 (evCl 3313 .rcx .rdx) (evPg 3334 .rax) 14 wCl3313.S3 Serial.writable = true := by
  decide +kernel

/-- `wCl3313`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCl3313_cov :
    ((evCl 3313 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3313_σ3 [] (evCl 3313 .rcx
        .rdx) (evPg 3334 .rax)) = true := by
  decide +kernel

/-- **`wCl3336`'s edges.** -/
theorem wCl3336_edges :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3336 .rdx .rcx) (evJ 3467) 14
        wCl3336.S0 (Serial.writable ++ [(14, 0, 32)]) [(3, 0, 768)] [] = true ∧
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evJ 3383) 14 wCl3336.S1 (Serial.writable ++ [(14, 0, 32)]) =
        true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3336 .rdx .rcx) (evJ 3419) 14
        wCl3336.S2 Serial.writable [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3336 .rdx .rcx) (evJ 3419) 14
        wCl3336.S3 Serial.writable [(3, 0, 768)] [] = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evCl 3336 .rdx .rcx) (evJ 3419) 14
        wCl3336.S4 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evJ 3383) 14 wCl3336.S5 (Serial.writable ++ [(14, 0, 32)]) =
        true := by
  decide +kernel

/-- **`wJ3064`'s edges.** -/
theorem wJ3064_edges :
    edgeOk2 [(46, .var 54)] (evJ 3064) cCounts0 14 wJ3064.S0 Serial.writable = true ∧
    edgeOk2 [(46, .bin .sub .W64 (.reg .r13) (.lit 8))] (evJ 3064) cEv 14 wJ3064.S0 Serial.writable
        = true := by
  decide +kernel

/-- `wJ3064`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3064_cov :
    ((evJ 3064).dirty ++ Serial.writable).all (covered [(46, .var 54)] [] (evJ 3064) cCounts0) =
        true ∧
    ((evJ 3064).dirty ++ Serial.writable).all (covered [(46, .bin .sub .W64 (.reg .r13) (.lit 8))]
        [] (evJ 3064) cEv) = true := by
  decide +kernel

/-- **`wJ3152`'s edges.** -/
theorem wJ3152_edges :
    edgeOk2 [] (evJ 3152) (evJ 3064) 14 wJ3152.S0 Serial.writable = true ∧
    callOk2 [] [] [] (evJ 3152) (evJ 3166) 14 wJ3152.S1 Serial.writable [] [] = true := by
  decide +kernel

/-- `wJ3152`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3152_cov :
    ((evJ 3152).dirty ++ Serial.writable).all (covered [] [] (evJ 3152) (evJ 3064)) = true := by
  decide +kernel

/-- **`wJ3166`'s edges.** -/
theorem wJ3166_edges :
    edgeOk2 [] (evJ 3166) (evJ 3064) 14 wJ3166.S0 Serial.writable = true ∧
    edgeOk2 [] (evJ 3166) cFailA 14 wJ3166.S0 Serial.writable = true := by
  decide +kernel

/-- `wJ3166`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3166_cov :
    ((evJ 3166).dirty ++ Serial.writable).all (covered [] [] (evJ 3166) (evJ 3064)) = true ∧
    ((evJ 3166).dirty ++ Serial.writable).all (covered [] [] (evJ 3166) cFailA) = true := by
  decide +kernel

/-- **`wJ3291`'s edges.** -/
theorem wJ3291_edges :
    edgeOk2 [] (evJ 3291) (evJ 3383) 14 wJ3291.S0 Serial.writable = true ∧
    edgeOk2 [] (evJ 3291) (evJ 3383) 14 wJ3291.S1 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evJ 3291) (evJ 3373) 14 wJ3291.S2
        Serial.writable [(3, 0, 768)] [] = true := by
  decide +kernel

/-- `wJ3291`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3291_cov :
    ((evJ 3291).dirty ++ Serial.writable).all (covered [] [] (evJ 3291) (evJ 3383)) = true := by
  decide +kernel

/-- **`wJ3373`'s edges.** -/
theorem wJ3373_edges :
    edgeOk2 [] (evJ 3373) (evJ 3467) 14 wJ3373.S0 Serial.writable = true := by
  decide +kernel

/-- `wJ3373`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3373_cov :
    ((evJ 3373).dirty ++ Serial.writable).all (covered [] [] (evJ 3373) (evJ 3467)) = true := by
  decide +kernel

/-- **`wJ3383`'s edges.** -/
theorem wJ3383_edges :
    edgeOk2 [] (evJ 3383) (evJ 3064) 14 wJ3383.S0 Serial.writable = true := by
  decide +kernel

/-- `wJ3383`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3383_cov :
    ((evJ 3383).dirty ++ Serial.writable).all (covered [] [] (evJ 3383) (evJ 3064)) = true := by
  decide +kernel

/-- **`wJ3394`'s edges.** -/
theorem wJ3394_edges :
    edgeOk2 [] (evJ 3394) (evJ 3064) 14 wJ3394.S0 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evJ 3394) (evJ 3152) 14 wJ3394.S1
        Serial.writable [(3, 0, 768)] [] = true := by
  decide +kernel

/-- `wJ3394`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3394_cov :
    ((evJ 3394).dirty ++ Serial.writable).all (covered [] [] (evJ 3394) (evJ 3064)) = true := by
  decide +kernel

/-- The ghosts of `wJ3411`'s leaf at `3120` (`(evPg 3120 .rax)`). -/
def wJ3411_σ1 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wJ3411`'s edges.** -/
theorem wJ3411_edges :
    edgeOk2 wJ3411_σ1 (evJ 3411) (evPg 3120 .rax) 14 wJ3411.S1 Serial.writable = true := by
  decide +kernel

/-- `wJ3411`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3411_cov :
    ((evJ 3411).dirty ++ Serial.writable).all (covered wJ3411_σ1 [] (evJ 3411) (evPg 3120 .rax)) =
        true := by
  decide +kernel

/-- **`wJ3419`'s edges.** -/
theorem wJ3419_edges :
    edgeOk2 [] (evJ 3419) (evJ 3383) 14 wJ3419.S0 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evJ 3419) (evJ 3467) 14 wJ3419.S1
        Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 [] (evJ 3419) (evJ 3383) 14 wJ3419.S2 Serial.writable = true := by
  decide +kernel

/-- `wJ3419`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3419_cov :
    ((evJ 3419).dirty ++ Serial.writable).all (covered [] [] (evJ 3419) (evJ 3383)) = true := by
  decide +kernel

/-- The ghosts of `wJ3437`'s leaf at `3269` (`(evPg 3269 .rax)`). -/
def wJ3437_σ0 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wJ3437`'s edges.** -/
theorem wJ3437_edges :
    edgeOk2 wJ3437_σ0 (evJ 3437) (evPg 3269 .rax) 14 wJ3437.S0 Serial.writable = true := by
  decide +kernel

/-- `wJ3437`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3437_cov :
    ((evJ 3437).dirty ++ Serial.writable).all (covered wJ3437_σ0 [] (evJ 3437) (evPg 3269 .rax)) =
        true := by
  decide +kernel

/-- The ghosts of `wJ3449`'s leaf at `3334` (`(evPg 3334 .rax)`). -/
def wJ3449_σ0 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8)))]

/-- **`wJ3449`'s edges.** -/
theorem wJ3449_edges :
    edgeOk2 wJ3449_σ0 (evJ 3449) (evPg 3334 .rax) 14 wJ3449.S0 Serial.writable = true := by
  decide +kernel

/-- `wJ3449`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3449_cov :
    ((evJ 3449).dirty ++ Serial.writable).all (covered wJ3449_σ0 [] (evJ 3449) (evPg 3334 .rax)) =
        true := by
  decide +kernel

/-- **`wJ3467`'s edges.** -/
theorem wJ3467_edges :
    edgeOk2 [] (evJ 3467) (evJ 3383) 14 wJ3467.S0 Serial.writable = true ∧
    edgeOk2 [] (evJ 3467) (evJ 3383) 14 wJ3467.S1 Serial.writable = true := by
  decide +kernel

/-- `wJ3467`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wJ3467_cov :
    ((evJ 3467).dirty ++ Serial.writable).all (covered [] [] (evJ 3467) (evJ 3383)) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
