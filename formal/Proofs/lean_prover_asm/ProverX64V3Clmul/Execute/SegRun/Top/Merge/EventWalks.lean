module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.DecideFast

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
sym_walk wJ4794 := run code jumpTargets evCuts (evJ 4794).i (evJ 4794).S
sym_walk wB3058 := run code jumpTargets evCuts (evB 3058 3064).i (evB 3058 3064).S
sym_walk wB3146 := run code jumpTargets evCuts (evB 3146 3152).i (evB 3146 3152).S
sym_walk wB3366 := run code jumpTargets evCuts (evB 3366 3373).i (evB 3366 3373).S
sym_walk wB3460 := run code jumpTargets evCuts (evB 3460 3467).i (evB 3460 3467).S
sym_walk wB3284 := run code jumpTargets evCuts (evB 3284 3291).i (evB 3284 3291).S
sym_walk wB3387 := run code jumpTargets evCuts (evB 3387 3394).i (evB 3387 3394).S
sym_walk wB3412 := run code jumpTargets evCuts (evB 3412 3419).i (evB 3412 3419).S
sym_walk wB3406 := run code jumpTargets evCuts (evB 3406 3411).i (evB 3406 3411).S
sym_walk wB3432 := run code jumpTargets evCuts (evB 3432 3437).i (evB 3432 3437).S
sym_walk wB3444 := run code jumpTargets evCuts (evB 3444 3449).i (evB 3444 3449).S
sym_walk wB3152 := run code jumpTargets evCuts (evB 3152 3166).i (evB 3152 3166).S
sym_walk wB4364 := run code jumpTargets evCuts (evB 4364 4370).i (evB 4364 4370).S
sym_walk wB4370 := run code jumpTargets evCuts (evB 4370 4339).i (evB 4370 4339).S
sym_walk wB4781 := run code jumpTargets evCuts (evB 4781 4794).i (evB 4781 4794).S

@[expose] public section

/-! ## The edges and the states

For each walk: every leaf's edge to its cut, with its ghosts `σ` (the windows' addresses, from the registers the leaf
leaves), the calls' edges with the ranges the callee writes, and each state's registers and writes. Generated from the
walks' leaves; the kernel checks each. -/

/-- The ghosts of `wEvents0`'s leaf at `3480` (`cCounts0`). -/
def wEvents0_σ0_3480 : List (Nat × Sym) :=
  [(46, .var 54)]

/-- `wEvents0`'s edge to `3480` (state `S0`), and its dirty ranges. -/
theorem wEvents0_0_3480 :
    edgeOk2 wEvents0_σ0_3480 cEvents0 cCounts0 14 wEvents0.S0
        Serial.writable = true ∧
      (cEvents0.dirty ++ Serial.writable).all (covered wEvents0_σ0_3480 [] cEvents0 cCounts0) = true := by
  decide +kernel

/-- The ghosts of `wEvents0`'s leaf at `3070` (`cEv`). -/
def wEvents0_σ1_3070 : List (Nat × Sym) :=
  [(46, .bin .sub .W64 (.bin .add .W64 (.lit 8) (.load 13 296 8)) (.lit 8))]

/-- `wEvents0`'s edge to `3070` (state `S1`), and its dirty ranges. -/
theorem wEvents0_1_3070 :
    edgeOk2 wEvents0_σ1_3070 cEvents0 cEv 14 wEvents0.S1
        Serial.writable = true ∧
      (cEvents0.dirty ++ Serial.writable).all (covered wEvents0_σ1_3070 [] cEvents0 cEv) = true := by
  decide +kernel

/-- `wEvents0`'s state `S0` (to `3480`): registers and writes. -/
theorem wEvents0_f0 :
    wEvents0.S0.reg .rax = some (.load 0 184 8) ∧
    wEvents0.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wEvents0.S0.reg .r14 = some (.load 13 304 8) ∧
    wEvents0.S0.reg .rbx = some (.reg .rbx) ∧
    wEvents0.S0.reg .r12 = some (.reg .r12) ∧
    wEvents0.S0.reg .r13 = some (.reg .r13) ∧
    wEvents0.S0.mem = [] ∧
    writesWithin wEvents0.S0 scrLim = true := by
  decide +kernel

/-- `wEvents0`'s state `S1` (to `3070`): registers and writes. -/
theorem wEvents0_f1 :
    wEvents0.S1.reg .rax = some (.load 0 184 8) ∧
    wEvents0.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wEvents0.S1.reg .r13 = some (.bin .add .W64 (.lit 8) (.load 13 296 8)) ∧
    wEvents0.S1.reg .r14 = some (.bin .add .W64 (.load 13 296 8) (.bin .shl .W64 (.load 13 304 8) (.lit 5))) ∧
    wEvents0.S1.reg .rbx = some (.reg .rbx) ∧
    wEvents0.S1.reg .r12 = some (.reg .r12) ∧
    wEvents0.S1.mem = [] ∧
    writesWithin wEvents0.S1 scrLim = true := by
  decide +kernel

/-- `wEv`'s edge to `3406` (state `S0`), and its dirty ranges. -/
theorem wEv_0_3406 :
    edgeOk2 [] cEv (evB 3406 3411) 14 wEv.S0
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv (evB 3406 3411)) = true := by
  decide +kernel

/-- The ghosts of `wEv`'s leaf at `3120` (`(evPg 3120 .rax)`). -/
def wEv_σ2_3120 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 4 4) (.lit 16)) (.lit 8)))]

/-- `wEv`'s edge to `3120` (state `S2`), and its dirty ranges. -/
theorem wEv_2_3120 :
    edgeOk2 wEv_σ2_3120 cEv (evPg 3120 .rax) 14 wEv.S2
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered wEv_σ2_3120 [] cEv (evPg 3120 .rax)) = true := by
  decide +kernel

/-- `wEv`'s edge to `3064` (state `S3`), and its dirty ranges. -/
theorem wEv_3_3064 :
    edgeOk2 [] cEv (evJ 3064) 14 wEv.S3
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv (evJ 3064)) = true := by
  decide +kernel

/-- `wEv`'s edge to `3064` (state `S4`), and its dirty ranges. -/
theorem wEv_4_3064 :
    edgeOk2 [] cEv (evJ 3064) 14 wEv.S4
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv (evJ 3064)) = true := by
  decide +kernel

/-- The ghosts of `wEv`'s leaf at `3187` (`(evPg 3187 .rcx)`). -/
def wEv_σ6_3187 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 4 4) (.lit 16)) (.lit 8)))]

/-- `wEv`'s edge to `3187` (state `S6`), and its dirty ranges. -/
theorem wEv_6_3187 :
    edgeOk2 wEv_σ6_3187 cEv (evPg 3187 .rcx) 14 wEv.S6
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered wEv_σ6_3187 [] cEv (evPg 3187 .rcx)) = true := by
  decide +kernel

/-- `wEv`'s edge to `3064` (state `S7`), and its dirty ranges. -/
theorem wEv_7_3064 :
    edgeOk2 [] cEv (evJ 3064) 14 wEv.S7
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv (evJ 3064)) = true := by
  decide +kernel

/-- `wEv`'s edge to `3058` (state `S8`), and its dirty ranges. -/
theorem wEv_8_3058 :
    edgeOk2 [] cEv (evB 3058 3064) 14 wEv.S8
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv (evB 3058 3064)) = true := by
  decide +kernel

/-- The ghosts of `wEv`'s leaf at `3311` (`(evPg 3311 .rcx)`). -/
def wEv_σ10_3311 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 8 4) (.lit 16)) (.lit 8)))]

/-- `wEv`'s edge to `3311` (state `S10`), and its dirty ranges. -/
theorem wEv_10_3311 :
    edgeOk2 wEv_σ10_3311 cEv (evPg 3311 .rcx) 14 wEv.S10
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered wEv_σ10_3311 [] cEv (evPg 3311 .rcx)) = true := by
  decide +kernel

/-- The ghosts of `wEv`'s leaf at `3246` (`(evPg 3246 .rcx)`). -/
def wEv_σ12_3246 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 4 4) (.lit 16)) (.lit 8)))]

/-- `wEv`'s edge to `3246` (state `S12`), and its dirty ranges. -/
theorem wEv_12_3246 :
    edgeOk2 wEv_σ12_3246 cEv (evPg 3246 .rcx) 14 wEv.S12
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered wEv_σ12_3246 [] cEv (evPg 3246 .rcx)) = true := by
  decide +kernel

/-- `wEv`'s edge to `4339` (state `S13`), and its dirty ranges. -/
theorem wEv_13_4339 :
    edgeOk2 [] cEv cFailA 14 wEv.S13
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv cFailA) = true := by
  decide +kernel

/-- The ghosts of `wEv`'s leaf at `3209` (`(evPg 3209 .r8)`). -/
def wEv_σ14_3209 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.load 14 4 4) (.lit 16)) (.lit 8)))]

/-- `wEv`'s edge to `3209` (state `S14`), and its dirty ranges. -/
theorem wEv_14_3209 :
    edgeOk2 wEv_σ14_3209 cEv (evPg 3209 .r8) 14 wEv.S14
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered wEv_σ14_3209 [] cEv (evPg 3209 .r8)) = true := by
  decide +kernel

/-- `wEv`'s edge to `4339` (state `S15`), and its dirty ranges. -/
theorem wEv_15_4339 :
    edgeOk2 [] cEv cFailA 14 wEv.S15
        Serial.writable = true ∧
      (cEv.dirty ++ Serial.writable).all (covered [] [] cEv cFailA) = true := by
  decide +kernel

/-- `wEv`'s state `S0` (to `3406`): registers and writes. -/
theorem wEv_f0 :
    wEv.S0.reg .rax = some (.ptr 3 (0)) ∧
    wEv.S0.reg .rbx = some (.load 14 4 4) ∧
    wEv.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S0.reg .r12 = some (.reg .r12) ∧
    wEv.S0.reg .r13 = some (.reg .r13) ∧
    wEv.S0.reg .r14 = some (.reg .r14) ∧
    wEv.S0.mem = [⟨0, 464, 8, (.load 14 16 8)⟩, ⟨0, 456, 8, (.load 14 8 8)⟩, ⟨0, 472, 8, (.load 14 24 8)⟩, ⟨0, 720,
      8, (.load 14 16 8)⟩, ⟨0, 712, 8, (.load 14 8 8)⟩, ⟨0, 728, 8, (.load 14 24 8)⟩] ∧
    writesWithin wEv.S0 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S2` (to `3120`): registers and writes. -/
theorem wEv_f2 :
    wEv.S2.reg .rax = some (.var 65) ∧
    wEv.S2.reg .rbx = some (.load 14 4 4) ∧
    wEv.S2.reg .rcx = some (.un (.zext .W16) .W32 (.load 14 4 4)) ∧
    wEv.S2.reg .rsi = some (.var 66) ∧
    wEv.S2.reg .rdi = some (.bin .shr .W32 (.load 14 4 4) (.lit 16)) ∧
    wEv.S2.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S2.reg .r12 = some (.reg .r12) ∧
    wEv.S2.reg .r13 = some (.reg .r13) ∧
    wEv.S2.reg .r14 = some (.reg .r14) ∧
    wEv.S2.mem = [⟨0, 464, 8, (.load 14 16 8)⟩, ⟨0, 456, 8, (.load 14 8 8)⟩, ⟨0, 472, 8, (.load 14 24 8)⟩, ⟨0, 720,
      8, (.load 14 16 8)⟩, ⟨0, 712, 8, (.load 14 8 8)⟩, ⟨0, 728, 8, (.load 14 24 8)⟩] ∧
    writesWithin wEv.S2 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S3` (to `3064`): registers and writes. -/
theorem wEv_f3 :
    wEv.S3.reg .rax = some (.load 14 24 8) ∧
    wEv.S3.reg .rbx = some (.load 14 4 4) ∧
    wEv.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S3.reg .r12 = some (.reg .r12) ∧
    wEv.S3.reg .r13 = some (.reg .r13) ∧
    wEv.S3.reg .r14 = some (.reg .r14) ∧
    wEv.S3.mem = [⟨0, 720, 8, (.load 14 16 8)⟩, ⟨0, 712, 8, (.load 14 8 8)⟩, ⟨0, 728, 8, (.load 14 24 8)⟩] ∧
    writesWithin wEv.S3 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S4` (to `3064`): registers and writes. -/
theorem wEv_f4 :
    wEv.S4.reg .rax = some (.ptr 3 (0)) ∧
    wEv.S4.reg .rbx = some (.load 14 4 4) ∧
    wEv.S4.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S4.reg .r12 = some (.reg .r12) ∧
    wEv.S4.reg .r13 = some (.reg .r13) ∧
    wEv.S4.reg .r14 = some (.reg .r14) ∧
    wEv.S4.mem = [] ∧
    writesWithin wEv.S4 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S6` (to `3187`): registers and writes. -/
theorem wEv_f6 :
    wEv.S6.reg .rax = some (.un (.zext .W16) .W32 (.load 14 4 4)) ∧
    wEv.S6.reg .rbx = some (.load 14 4 4) ∧
    wEv.S6.reg .rcx = some (.var 65) ∧
    wEv.S6.reg .rsi = some (.var 66) ∧
    wEv.S6.reg .rdi = some (.bin .shr .W32 (.load 14 4 4) (.lit 16)) ∧
    wEv.S6.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S6.reg .r12 = some (.reg .r12) ∧
    wEv.S6.reg .r13 = some (.reg .r13) ∧
    wEv.S6.reg .r14 = some (.reg .r14) ∧
    wEv.S6.mem = [] ∧
    writesWithin wEv.S6 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S7` (to `3064`): registers and writes. -/
theorem wEv_f7 :
    wEv.S7.reg .rax = some (.load 14 0 4) ∧
    wEv.S7.reg .rbx = some (.load 14 4 4) ∧
    wEv.S7.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S7.reg .r12 = some (.reg .r12) ∧
    wEv.S7.reg .r13 = some (.reg .r13) ∧
    wEv.S7.reg .r14 = some (.reg .r14) ∧
    wEv.S7.mem = [] ∧
    writesWithin wEv.S7 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S8` (to `3058`): registers and writes. -/
theorem wEv_f8 :
    wEv.S8.reg .rax = some (.var 64) ∧
    wEv.S8.reg .rbx = some (.load 14 4 4) ∧
    wEv.S8.reg .rdx = some (.load 0 168 4) ∧
    wEv.S8.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S8.reg .r12 = some (.load 14 8 4) ∧
    wEv.S8.reg .r13 = some (.reg .r13) ∧
    wEv.S8.reg .r14 = some (.reg .r14) ∧
    wEv.S8.mem = [] ∧
    writesWithin wEv.S8 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S10` (to `3311`): registers and writes. -/
theorem wEv_f10 :
    wEv.S10.reg .rax = some (.var 64) ∧
    wEv.S10.reg .rbx = some (.load 14 4 4) ∧
    wEv.S10.reg .rcx = some (.var 65) ∧
    wEv.S10.reg .rdx = some (.un (.zext .W16) .W32 (.load 14 8 4)) ∧
    wEv.S10.reg .rsi = some (.var 66) ∧
    wEv.S10.reg .rdi = some (.bin .shr .W32 (.load 14 8 4) (.lit 16)) ∧
    wEv.S10.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S10.reg .r12 = some (.load 14 8 4) ∧
    wEv.S10.reg .r13 = some (.reg .r13) ∧
    wEv.S10.reg .r14 = some (.reg .r14) ∧
    wEv.S10.mem = [] ∧
    writesWithin wEv.S10 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S12` (to `3246`): registers and writes. -/
theorem wEv_f12 :
    wEv.S12.reg .rax = some (.var 64) ∧
    wEv.S12.reg .rbx = some (.load 14 4 4) ∧
    wEv.S12.reg .rcx = some (.var 65) ∧
    wEv.S12.reg .rdx = some (.un (.zext .W16) .W32 (.load 14 4 4)) ∧
    wEv.S12.reg .rsi = some (.var 66) ∧
    wEv.S12.reg .rdi = some (.bin .shr .W32 (.load 14 4 4) (.lit 16)) ∧
    wEv.S12.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S12.reg .r12 = some (.load 14 8 4) ∧
    wEv.S12.reg .r13 = some (.reg .r13) ∧
    wEv.S12.reg .r14 = some (.reg .r14) ∧
    wEv.S12.mem = [] ∧
    writesWithin wEv.S12 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S13` (to `4339`): registers and writes. -/
theorem wEv_f13 :
    wEv.S13.reg .rax = some (.var 64) ∧
    wEv.S13.reg .rbx = some (.load 14 4 4) ∧
    wEv.S13.reg .rdx = some (.load 0 168 4) ∧
    wEv.S13.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S13.reg .r12 = some (.load 14 8 4) ∧
    wEv.S13.reg .r13 = some (.reg .r13) ∧
    wEv.S13.reg .r14 = some (.reg .r14) ∧
    wEv.S13.mem = [] ∧
    writesWithin wEv.S13 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S14` (to `3209`): registers and writes. -/
theorem wEv_f14 :
    wEv.S14.reg .rax = some (.var 64) ∧
    wEv.S14.reg .rbx = some (.load 14 4 4) ∧
    wEv.S14.reg .rcx = some (.ptr 3 (0)) ∧
    wEv.S14.reg .rdx = some (.un (.zext .W16) .W32 (.load 14 4 4)) ∧
    wEv.S14.reg .rsi = some (.var 66) ∧
    wEv.S14.reg .rdi = some (.bin .shr .W32 (.load 14 4 4) (.lit 16)) ∧
    wEv.S14.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S14.reg .r8 = some (.var 65) ∧
    wEv.S14.reg .r12 = some (.load 14 8 4) ∧
    wEv.S14.reg .r13 = some (.reg .r13) ∧
    wEv.S14.reg .r14 = some (.reg .r14) ∧
    wEv.S14.mem = [] ∧
    writesWithin wEv.S14 scrLim = true := by
  decide +kernel

/-- `wEv`'s state `S15` (to `4339`): registers and writes. -/
theorem wEv_f15 :
    wEv.S15.reg .rax = some (.bin .merge .W8 (.load 14 0 4) (.ite (.or (.cmp .ult .W32 (.load 0 168 4) (.load 14 8
      4)) (.cmp .eq .W32 (.load 0 168 4) (.load 14 8 4))) (.lit 1) (.lit 0))) ∧
    wEv.S15.reg .rbx = some (.load 14 4 4) ∧
    wEv.S15.reg .rdx = some (.load 0 168 4) ∧
    wEv.S15.reg .rsp = some (.ptr 0 (8)) ∧
    wEv.S15.reg .r12 = some (.load 14 8 4) ∧
    wEv.S15.reg .r13 = some (.reg .r13) ∧
    wEv.S15.reg .r14 = some (.reg .r14) ∧
    wEv.S15.mem = [] ∧
    writesWithin wEv.S15 scrLim = true := by
  decide +kernel

/-- `wCl3222`'s edge to `4339` (state `S0`), and its dirty ranges. -/
theorem wCl3222_0_4339 :
    edgeOk2 [] cCl2 cFailA 14 wCl3222.S0
        Serial.writable = true ∧
      (cCl2.dirty ++ Serial.writable).all (covered [] [] cCl2 cFailA) = true := by
  decide +kernel

/-- `wCl3222`'s edge to `4339` (state `S1`), and its dirty ranges. -/
theorem wCl3222_1_4339 :
    edgeOk2 [] cCl2 cFailA 14 wCl3222.S1
        Serial.writable = true ∧
      (cCl2.dirty ++ Serial.writable).all (covered [] [] cCl2 cFailA) = true := by
  decide +kernel

/-- `wCl3222`'s edge to `3064` (state `S2`), and its dirty ranges. -/
theorem wCl3222_2_3064 :
    edgeOk2 [] cCl2 (evJ 3064) 14 wCl3222.S2
        Serial.writable = true ∧
      (cCl2.dirty ++ Serial.writable).all (covered [] [] cCl2 (evJ 3064)) = true := by
  decide +kernel

/-- `wCl3222`'s edge to `4339` (state `S2`), and its dirty ranges. -/
theorem wCl3222_2_4339 :
    edgeOk2 [] cCl2 cFailA 14 wCl3222.S2
        Serial.writable = true ∧
      (cCl2.dirty ++ Serial.writable).all (covered [] [] cCl2 cFailA) = true := by
  decide +kernel

/-- `wCl3222`'s state `S0` (to `4339`): registers and writes. -/
theorem wCl3222_f0 :
    wCl3222.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3222.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3222.S0.reg .r12 = some (.reg .r12) ∧
    wCl3222.S0.reg .r13 = some (.reg .r13) ∧
    wCl3222.S0.reg .r14 = some (.reg .r14) ∧
    wCl3222.S0.mem = [] ∧
    writesWithin wCl3222.S0 scrLim = true := by
  decide +kernel

/-- `wCl3222`'s state `S1` (to `4339`): registers and writes. -/
theorem wCl3222_f1 :
    wCl3222.S1.reg .rax = some (.bin .add .W64 (.reg .rsi) (.reg .rax)) ∧
    wCl3222.S1.reg .rcx = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3222.S1.reg .rdx = some (.load 14 0 8) ∧
    wCl3222.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3222.S1.reg .rbx = some (.reg .rbx) ∧
    wCl3222.S1.reg .r12 = some (.reg .r12) ∧
    wCl3222.S1.reg .r13 = some (.reg .r13) ∧
    wCl3222.S1.reg .r14 = some (.reg .r14) ∧
    wCl3222.S1.mem = [] ∧
    writesWithin wCl3222.S1 scrLim = true := by
  decide +kernel

/-- `wCl3222`'s state `S2` (to `3064`, `4339`): registers and writes. -/
theorem wCl3222_f2 :
    wCl3222.S2.reg .rax = some (.bin .add .W64 (.reg .rsi) (.reg .rax)) ∧
    wCl3222.S2.reg .rcx = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3222.S2.reg .rdx = some (.load 14 0 8) ∧
    wCl3222.S2.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3222.S2.reg .rbx = some (.reg .rbx) ∧
    wCl3222.S2.reg .r12 = some (.reg .r12) ∧
    wCl3222.S2.reg .r13 = some (.reg .r13) ∧
    wCl3222.S2.reg .r14 = some (.reg .r14) ∧
    wCl3222.S2.mem = [] ∧
    writesWithin wCl3222.S2 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3120`'s leaf at `3122` (`(evCl 3122 .rdx .rcx)`). -/
def wPg3120_σ0_3122 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rcx) (.lit 5)))]

/-- `wPg3120`'s edge to `3122` (state `S0`), and its dirty ranges. -/
theorem wPg3120_0_3122 :
    edgeOk2 wPg3120_σ0_3122 (evPg 3120 .rax) (evCl 3122 .rdx .rcx) 14 wPg3120.S0
        Serial.writable = true ∧
      ((evPg 3120 .rax).dirty ++ Serial.writable).all (covered wPg3120_σ0_3122 [] (evPg 3120 .rax) (evCl 3122 .rdx
          .rcx)) = true := by
  decide +kernel

/-- `wPg3120`'s state `S0` (to `3122`): registers and writes. -/
theorem wPg3120_f0 :
    wPg3120.S0.reg .rcx = some (.bin .shl .W32 (.reg .rcx) (.lit 5)) ∧
    wPg3120.S0.reg .rdx = some (.load 14 0 8) ∧
    wPg3120.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3120.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3120.S0.reg .r12 = some (.reg .r12) ∧
    wPg3120.S0.reg .r13 = some (.reg .r13) ∧
    wPg3120.S0.reg .r14 = some (.reg .r14) ∧
    wPg3120.S0.mem = [] ∧
    writesWithin wPg3120.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3187`'s leaf at `3189` (`(evCl 3189 .rcx .rax)`). -/
def wPg3187_σ0_3189 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rax) (.lit 5)))]

/-- `wPg3187`'s edge to `3189` (state `S0`), and its dirty ranges. -/
theorem wPg3187_0_3189 :
    edgeOk2 wPg3187_σ0_3189 (evPg 3187 .rcx) (evCl 3189 .rcx .rax) 14 wPg3187.S0
        Serial.writable = true ∧
      ((evPg 3187 .rcx).dirty ++ Serial.writable).all (covered wPg3187_σ0_3189 [] (evPg 3187 .rcx) (evCl 3189 .rcx
          .rax)) = true := by
  decide +kernel

/-- `wPg3187`'s state `S0` (to `3189`): registers and writes. -/
theorem wPg3187_f0 :
    wPg3187.S0.reg .rax = some (.bin .shl .W32 (.reg .rax) (.lit 5)) ∧
    wPg3187.S0.reg .rcx = some (.load 14 0 8) ∧
    wPg3187.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3187.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3187.S0.reg .r12 = some (.reg .r12) ∧
    wPg3187.S0.reg .r13 = some (.reg .r13) ∧
    wPg3187.S0.reg .r14 = some (.reg .r14) ∧
    wPg3187.S0.mem = [] ∧
    writesWithin wPg3187.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3209`'s leaf at `3211` (`(evCl 3211 .rcx .rdx)`). -/
def wPg3209_σ0_3211 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rdx) (.lit 5)))]

/-- `wPg3209`'s edge to `3211` (state `S0`), and its dirty ranges. -/
theorem wPg3209_0_3211 :
    edgeOk2 wPg3209_σ0_3211 (evPg 3209 .r8) (evCl 3211 .rcx .rdx) 14 wPg3209.S0
        Serial.writable = true ∧
      ((evPg 3209 .r8).dirty ++ Serial.writable).all (covered wPg3209_σ0_3211 [] (evPg 3209 .r8) (evCl 3211 .rcx
          .rdx)) = true := by
  decide +kernel

/-- `wPg3209`'s state `S0` (to `3211`): registers and writes. -/
theorem wPg3209_f0 :
    wPg3209.S0.reg .rcx = some (.load 14 0 8) ∧
    wPg3209.S0.reg .rdx = some (.bin .shl .W32 (.reg .rdx) (.lit 5)) ∧
    wPg3209.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3209.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3209.S0.reg .r12 = some (.reg .r12) ∧
    wPg3209.S0.reg .r13 = some (.reg .r13) ∧
    wPg3209.S0.reg .r14 = some (.reg .r14) ∧
    wPg3209.S0.mem = [] ∧
    writesWithin wPg3209.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3220`'s leaf at `3222` (`cCl2`). -/
def wPg3220_σ0_3222 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .rcx) (.reg .rdx)), (47, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rsi)
    (.lit 5)))]

/-- `wPg3220`'s edge to `3222` (state `S0`), and its dirty ranges. -/
theorem wPg3220_0_3222 :
    edgeOk2 wPg3220_σ0_3222 (evPg 3220 .r8) cCl2 14 wPg3220.S0
        Serial.writable = true ∧
      ((evPg 3220 .r8).dirty ++ Serial.writable).all (covered wPg3220_σ0_3222 [] (evPg 3220 .r8) cCl2) = true := by
  decide +kernel

/-- `wPg3220`'s state `S0` (to `3222`): registers and writes. -/
theorem wPg3220_f0 :
    wPg3220.S0.reg .rax = some (.load 14 0 8) ∧
    wPg3220.S0.reg .rsi = some (.bin .shl .W32 (.reg .rsi) (.lit 5)) ∧
    wPg3220.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3220.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3220.S0.reg .r12 = some (.reg .r12) ∧
    wPg3220.S0.reg .r13 = some (.reg .r13) ∧
    wPg3220.S0.reg .r14 = some (.reg .r14) ∧
    wPg3220.S0.mem = [] ∧
    writesWithin wPg3220.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3246`'s leaf at `3248` (`(evCl 3248 .rcx .rdx)`). -/
def wPg3246_σ0_3248 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rdx) (.lit 5)))]

/-- `wPg3246`'s edge to `3248` (state `S0`), and its dirty ranges. -/
theorem wPg3246_0_3248 :
    edgeOk2 wPg3246_σ0_3248 (evPg 3246 .rcx) (evCl 3248 .rcx .rdx) 14 wPg3246.S0
        Serial.writable = true ∧
      ((evPg 3246 .rcx).dirty ++ Serial.writable).all (covered wPg3246_σ0_3248 [] (evPg 3246 .rcx) (evCl 3248 .rcx
          .rdx)) = true := by
  decide +kernel

/-- `wPg3246`'s state `S0` (to `3248`): registers and writes. -/
theorem wPg3246_f0 :
    wPg3246.S0.reg .rcx = some (.load 14 0 8) ∧
    wPg3246.S0.reg .rdx = some (.bin .shl .W32 (.reg .rdx) (.lit 5)) ∧
    wPg3246.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3246.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3246.S0.reg .r12 = some (.reg .r12) ∧
    wPg3246.S0.reg .r13 = some (.reg .r13) ∧
    wPg3246.S0.reg .r14 = some (.reg .r14) ∧
    wPg3246.S0.mem = [] ∧
    writesWithin wPg3246.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3269`'s leaf at `3271` (`(evCl 3271 .rdx .rcx)`). -/
def wPg3269_σ0_3271 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rcx) (.lit 5)))]

/-- `wPg3269`'s edge to `3271` (state `S0`), and its dirty ranges. -/
theorem wPg3269_0_3271 :
    edgeOk2 wPg3269_σ0_3271 (evPg 3269 .rax) (evCl 3271 .rdx .rcx) 14 wPg3269.S0
        Serial.writable = true ∧
      ((evPg 3269 .rax).dirty ++ Serial.writable).all (covered wPg3269_σ0_3271 [] (evPg 3269 .rax) (evCl 3271 .rdx
          .rcx)) = true := by
  decide +kernel

/-- `wPg3269`'s state `S0` (to `3271`): registers and writes. -/
theorem wPg3269_f0 :
    wPg3269.S0.reg .rcx = some (.bin .shl .W32 (.reg .rcx) (.lit 5)) ∧
    wPg3269.S0.reg .rdx = some (.load 14 0 8) ∧
    wPg3269.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3269.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3269.S0.reg .r12 = some (.reg .r12) ∧
    wPg3269.S0.reg .r13 = some (.reg .r13) ∧
    wPg3269.S0.reg .r14 = some (.reg .r14) ∧
    wPg3269.S0.mem = [] ∧
    writesWithin wPg3269.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3311`'s leaf at `3313` (`(evCl 3313 .rcx .rdx)`). -/
def wPg3311_σ0_3313 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rdx) (.lit 5)))]

/-- `wPg3311`'s edge to `3313` (state `S0`), and its dirty ranges. -/
theorem wPg3311_0_3313 :
    edgeOk2 wPg3311_σ0_3313 (evPg 3311 .rcx) (evCl 3313 .rcx .rdx) 14 wPg3311.S0
        Serial.writable = true ∧
      ((evPg 3311 .rcx).dirty ++ Serial.writable).all (covered wPg3311_σ0_3313 [] (evPg 3311 .rcx) (evCl 3313 .rcx
          .rdx)) = true := by
  decide +kernel

/-- `wPg3311`'s state `S0` (to `3313`): registers and writes. -/
theorem wPg3311_f0 :
    wPg3311.S0.reg .rcx = some (.load 14 0 8) ∧
    wPg3311.S0.reg .rdx = some (.bin .shl .W32 (.reg .rdx) (.lit 5)) ∧
    wPg3311.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3311.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3311.S0.reg .r12 = some (.reg .r12) ∧
    wPg3311.S0.reg .r13 = some (.reg .r13) ∧
    wPg3311.S0.reg .r14 = some (.reg .r14) ∧
    wPg3311.S0.mem = [] ∧
    writesWithin wPg3311.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wPg3334`'s leaf at `3336` (`(evCl 3336 .rdx .rcx)`). -/
def wPg3334_σ0_3336 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rcx) (.lit 5)))]

/-- `wPg3334`'s edge to `3336` (state `S0`), and its dirty ranges. -/
theorem wPg3334_0_3336 :
    edgeOk2 wPg3334_σ0_3336 (evPg 3334 .rax) (evCl 3336 .rdx .rcx) 14 wPg3334.S0
        Serial.writable = true ∧
      ((evPg 3334 .rax).dirty ++ Serial.writable).all (covered wPg3334_σ0_3336 [] (evPg 3334 .rax) (evCl 3336 .rdx
          .rcx)) = true := by
  decide +kernel

/-- `wPg3334`'s state `S0` (to `3336`): registers and writes. -/
theorem wPg3334_f0 :
    wPg3334.S0.reg .rcx = some (.bin .shl .W32 (.reg .rcx) (.lit 5)) ∧
    wPg3334.S0.reg .rdx = some (.load 14 0 8) ∧
    wPg3334.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wPg3334.S0.reg .rbx = some (.reg .rbx) ∧
    wPg3334.S0.reg .r12 = some (.reg .r12) ∧
    wPg3334.S0.reg .r13 = some (.reg .r13) ∧
    wPg3334.S0.reg .r14 = some (.reg .r14) ∧
    wPg3334.S0.mem = [] ∧
    writesWithin wPg3334.S0 scrLim = true := by
  decide +kernel

/-- `wCl3122`'s edge to `3064` (state `S0`), and its dirty ranges. -/
theorem wCl3122_0_3064 :
    edgeOk2 [] (evCl 3122 .rdx .rcx) (evJ 3064) 14 wCl3122.S0
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3122 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3122 .rdx .rcx) (evJ 3064)) = true
          := by
  decide +kernel

/-- `wCl3122`'s edge to `3146` (state `S0`), and its dirty ranges. -/
theorem wCl3122_0_3146 :
    edgeOk2 [] (evCl 3122 .rdx .rcx) (evB 3146 3152) 14 wCl3122.S0
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3122 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3122 .rdx .rcx) (evB 3146 3152)) =
          true := by
  decide +kernel

/-- `wCl3122`'s edge to `3387` (state `S1`), and its dirty ranges. -/
theorem wCl3122_1_3387 :
    edgeOk2 [] (evCl 3122 .rdx .rcx) (evB 3387 3394) 14 wCl3122.S1
        Serial.writable = true ∧
      ((evCl 3122 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3122 .rdx .rcx) (evB 3387 3394)) =
          true := by
  decide +kernel

/-- `wCl3122`'s edge to `3387` (state `S2`), and its dirty ranges. -/
theorem wCl3122_2_3387 :
    edgeOk2 [] (evCl 3122 .rdx .rcx) (evB 3387 3394) 14 wCl3122.S2
        Serial.writable = true ∧
      ((evCl 3122 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3122 .rdx .rcx) (evB 3387 3394)) =
          true := by
  decide +kernel

/-- `wCl3122`'s edge to `3387` (state `S3`), and its dirty ranges. -/
theorem wCl3122_3_3387 :
    edgeOk2 [] (evCl 3122 .rdx .rcx) (evB 3387 3394) 14 wCl3122.S3
        Serial.writable = true ∧
      ((evCl 3122 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3122 .rdx .rcx) (evB 3387 3394)) =
          true := by
  decide +kernel

/-- `wCl3122`'s state `S0` (to `3064`, `3146`): registers and writes. -/
theorem wCl3122_f0 :
    wCl3122.S0.reg .rax = some (.bin .merge .W8 (.bin .add .W64 (.reg .rdx) (.reg .rcx)) (.ite (.cmp .eq .W8 (.un
      (.zext .W8) .W32 (.load 14 28 1)) (.lit 1)) (.lit 1) (.lit 0))) ∧
    wCl3122.S0.reg .rcx = some (.un (.zext .W8) .W32 (.load 14 28 1)) ∧
    wCl3122.S0.reg .rdx = some (.load 0 472 8) ∧
    wCl3122.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3122.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3122.S0.reg .r12 = some (.reg .r12) ∧
    wCl3122.S0.reg .r13 = some (.reg .r13) ∧
    wCl3122.S0.reg .r14 = some (.reg .r14) ∧
    wCl3122.S0.mem = [⟨14, 28, 1, (.lit 2)⟩, ⟨14, 8, 8, (.load 0 464 8)⟩, ⟨14, 0, 8, (.load 0 456 8)⟩, ⟨14, 16, 8,
      (.load 0 472 8)⟩] ∧
    writesWithin wCl3122.S0 ((14, 0, 32) :: scrLim) = true := by
  decide +kernel

/-- `wCl3122`'s state `S1` (to `3387`): registers and writes. -/
theorem wCl3122_f1 :
    wCl3122.S1.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3122.S1.reg .rcx = some (.un (.zext .W8) .W32 (.load 14 28 1)) ∧
    wCl3122.S1.reg .rdx = some (.load 14 0 8) ∧
    wCl3122.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3122.S1.reg .rbx = some (.reg .rbx) ∧
    wCl3122.S1.reg .r12 = some (.reg .r12) ∧
    wCl3122.S1.reg .r13 = some (.reg .r13) ∧
    wCl3122.S1.reg .r14 = some (.reg .r14) ∧
    wCl3122.S1.mem = [] ∧
    writesWithin wCl3122.S1 scrLim = true := by
  decide +kernel

/-- `wCl3122`'s state `S2` (to `3387`): registers and writes. -/
theorem wCl3122_f2 :
    wCl3122.S2.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3122.S2.reg .rcx = some (.un (.zext .W8) .W32 (.load 14 28 1)) ∧
    wCl3122.S2.reg .rdx = some (.load 14 8 8) ∧
    wCl3122.S2.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3122.S2.reg .rbx = some (.reg .rbx) ∧
    wCl3122.S2.reg .r12 = some (.reg .r12) ∧
    wCl3122.S2.reg .r13 = some (.reg .r13) ∧
    wCl3122.S2.reg .r14 = some (.reg .r14) ∧
    wCl3122.S2.mem = [] ∧
    writesWithin wCl3122.S2 scrLim = true := by
  decide +kernel

/-- `wCl3122`'s state `S3` (to `3387`): registers and writes. -/
theorem wCl3122_f3 :
    wCl3122.S3.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3122.S3.reg .rcx = some (.un (.zext .W8) .W32 (.load 14 28 1)) ∧
    wCl3122.S3.reg .rdx = some (.load 14 16 8) ∧
    wCl3122.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3122.S3.reg .rbx = some (.reg .rbx) ∧
    wCl3122.S3.reg .r12 = some (.reg .r12) ∧
    wCl3122.S3.reg .r13 = some (.reg .r13) ∧
    wCl3122.S3.reg .r14 = some (.reg .r14) ∧
    wCl3122.S3.mem = [] ∧
    writesWithin wCl3122.S3 scrLim = true := by
  decide +kernel

/-- `wCl3189`'s edge to `3064` (state `S0`), and its dirty ranges. -/
theorem wCl3189_0_3064 :
    edgeOk2 [] (evCl 3189 .rcx .rax) (evJ 3064) 14 wCl3189.S0
        Serial.writable = true ∧
      ((evCl 3189 .rcx .rax).dirty ++ Serial.writable).all (covered [] [] (evCl 3189 .rcx .rax) (evJ 3064)) = true
          := by
  decide +kernel

/-- `wCl3189`'s edge to `4339` (state `S0`), and its dirty ranges. -/
theorem wCl3189_0_4339 :
    edgeOk2 [] (evCl 3189 .rcx .rax) cFailA 14 wCl3189.S0
        Serial.writable = true ∧
      ((evCl 3189 .rcx .rax).dirty ++ Serial.writable).all (covered [] [] (evCl 3189 .rcx .rax) cFailA) = true := by
  decide +kernel

/-- `wCl3189`'s state `S0` (to `3064`, `4339`): registers and writes. -/
theorem wCl3189_f0 :
    wCl3189.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3189.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3189.S0.reg .r12 = some (.reg .r12) ∧
    wCl3189.S0.reg .r13 = some (.reg .r13) ∧
    wCl3189.S0.reg .r14 = some (.reg .r14) ∧
    wCl3189.S0.mem = [] ∧
    writesWithin wCl3189.S0 scrLim = true := by
  decide +kernel

/-- `wCl3211`'s edge to `4339` (state `S0`), and its dirty ranges. -/
theorem wCl3211_0_4339 :
    edgeOk2 [] (evCl 3211 .rcx .rdx) cFailA 14 wCl3211.S0
        Serial.writable = true ∧
      ((evCl 3211 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3211 .rcx .rdx) cFailA) = true := by
  decide +kernel

/-- `wCl3211`'s edge to `4339` (state `S1`), and its dirty ranges. -/
theorem wCl3211_1_4339 :
    edgeOk2 [] (evCl 3211 .rcx .rdx) cFailA 14 wCl3211.S1
        Serial.writable = true ∧
      ((evCl 3211 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3211 .rcx .rdx) cFailA) = true := by
  decide +kernel

/-- The ghosts of `wCl3211`'s leaf at `3220` (`(evPg 3220 .r8)`). -/
def wCl3211_σ3_3220 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) (.lit 8)))]

/-- `wCl3211`'s edge to `3220` (state `S3`), and its dirty ranges. -/
theorem wCl3211_3_3220 :
    edgeOk2 wCl3211_σ3_3220 (evCl 3211 .rcx .rdx) (evPg 3220 .r8) 14 wCl3211.S3
        Serial.writable = true ∧
      ((evCl 3211 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3211_σ3_3220 [] (evCl 3211 .rcx .rdx) (evPg
          3220 .r8)) = true := by
  decide +kernel

/-- `wCl3211`'s state `S0` (to `4339`): registers and writes. -/
theorem wCl3211_f0 :
    wCl3211.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3211.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3211.S0.reg .r12 = some (.reg .r12) ∧
    wCl3211.S0.reg .r13 = some (.reg .r13) ∧
    wCl3211.S0.reg .r14 = some (.reg .r14) ∧
    wCl3211.S0.mem = [] ∧
    writesWithin wCl3211.S0 scrLim = true := by
  decide +kernel

/-- `wCl3211`'s state `S1` (to `4339`): registers and writes. -/
theorem wCl3211_f1 :
    wCl3211.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3211.S1.reg .rbx = some (.reg .rbx) ∧
    wCl3211.S1.reg .r12 = some (.reg .r12) ∧
    wCl3211.S1.reg .r13 = some (.reg .r13) ∧
    wCl3211.S1.reg .r14 = some (.reg .r14) ∧
    wCl3211.S1.mem = [] ∧
    writesWithin wCl3211.S1 scrLim = true := by
  decide +kernel

/-- `wCl3211`'s state `S3` (to `3220`): registers and writes. -/
theorem wCl3211_f3 :
    wCl3211.S3.reg .rsi = some (.un (.zext .W16) .W32 (.reg .r12)) ∧
    wCl3211.S3.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) ∧
    wCl3211.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3211.S3.reg .rbx = some (.reg .rbx) ∧
    wCl3211.S3.reg .r12 = some (.reg .r12) ∧
    wCl3211.S3.reg .r13 = some (.reg .r13) ∧
    wCl3211.S3.reg .r14 = some (.reg .r14) ∧
    wCl3211.S3.mem = [] ∧
    writesWithin wCl3211.S3 scrLim = true := by
  decide +kernel

/-- `wCl3248`'s edge to `3058` (state `S0`), and its dirty ranges. -/
theorem wCl3248_0_3058 :
    edgeOk2 [] (evCl 3248 .rcx .rdx) (evB 3058 3064) 14 wCl3248.S0
        Serial.writable = true ∧
      ((evCl 3248 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3248 .rcx .rdx) (evB 3058 3064)) =
          true := by
  decide +kernel

/-- The ghosts of `wCl3248`'s leaf at `3311` (`(evPg 3311 .rcx)`). -/
def wCl3248_σ2_3311 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) (.lit 8)))]

/-- `wCl3248`'s edge to `3311` (state `S2`), and its dirty ranges. -/
theorem wCl3248_2_3311 :
    edgeOk2 wCl3248_σ2_3311 (evCl 3248 .rcx .rdx) (evPg 3311 .rcx) 14 wCl3248.S2
        Serial.writable = true ∧
      ((evCl 3248 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3248_σ2_3311 [] (evCl 3248 .rcx .rdx) (evPg
          3311 .rcx)) = true := by
  decide +kernel

/-- `wCl3248`'s edge to `3432` (state `S3`), and its dirty ranges. -/
theorem wCl3248_3_3432 :
    edgeOk2 [] (evCl 3248 .rcx .rdx) (evB 3432 3437) 14 wCl3248.S3
        Serial.writable = true ∧
      ((evCl 3248 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3248 .rcx .rdx) (evB 3432 3437)) =
          true := by
  decide +kernel

/-- The ghosts of `wCl3248`'s leaf at `3269` (`(evPg 3269 .rax)`). -/
def wCl3248_σ5_3269 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) (.lit 8)))]

/-- `wCl3248`'s edge to `3269` (state `S5`), and its dirty ranges. -/
theorem wCl3248_5_3269 :
    edgeOk2 wCl3248_σ5_3269 (evCl 3248 .rcx .rdx) (evPg 3269 .rax) 14 wCl3248.S5
        Serial.writable = true ∧
      ((evCl 3248 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3248_σ5_3269 [] (evCl 3248 .rcx .rdx) (evPg
          3269 .rax)) = true := by
  decide +kernel

/-- `wCl3248`'s state `S0` (to `3058`): registers and writes. -/
theorem wCl3248_f0 :
    wCl3248.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3248.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3248.S0.reg .r12 = some (.reg .r12) ∧
    wCl3248.S0.reg .r13 = some (.reg .r13) ∧
    wCl3248.S0.reg .r14 = some (.reg .r14) ∧
    wCl3248.S0.mem = [] ∧
    writesWithin wCl3248.S0 scrLim = true := by
  decide +kernel

/-- `wCl3248`'s state `S2` (to `3311`): registers and writes. -/
theorem wCl3248_f2 :
    wCl3248.S2.reg .rcx = some (.var 65) ∧
    wCl3248.S2.reg .rdx = some (.un (.zext .W16) .W32 (.reg .r12)) ∧
    wCl3248.S2.reg .rsi = some (.var 66) ∧
    wCl3248.S2.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) ∧
    wCl3248.S2.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3248.S2.reg .rbx = some (.reg .rbx) ∧
    wCl3248.S2.reg .r12 = some (.reg .r12) ∧
    wCl3248.S2.reg .r13 = some (.reg .r13) ∧
    wCl3248.S2.reg .r14 = some (.reg .r14) ∧
    wCl3248.S2.mem = [] ∧
    writesWithin wCl3248.S2 scrLim = true := by
  decide +kernel

/-- `wCl3248`'s state `S3` (to `3432`): registers and writes. -/
theorem wCl3248_f3 :
    wCl3248.S3.reg .rcx = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3248.S3.reg .rdx = some (.load 14 16 8) ∧
    wCl3248.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3248.S3.reg .rbx = some (.reg .rbx) ∧
    wCl3248.S3.reg .r12 = some (.reg .r12) ∧
    wCl3248.S3.reg .r13 = some (.reg .r13) ∧
    wCl3248.S3.reg .r14 = some (.reg .r14) ∧
    wCl3248.S3.mem = [⟨0, 544, 8, (.load 14 8 8)⟩, ⟨0, 536, 8, (.load 14 0 8)⟩, ⟨0, 552, 8, (.load 14 16 8)⟩, ⟨0,
      816, 8, (.load 14 8 8)⟩, ⟨0, 808, 8, (.load 14 0 8)⟩, ⟨0, 824, 8, (.load 14 16 8)⟩] ∧
    writesWithin wCl3248.S3 scrLim = true := by
  decide +kernel

/-- `wCl3248`'s state `S5` (to `3269`): registers and writes. -/
theorem wCl3248_f5 :
    wCl3248.S5.reg .rax = some (.var 65) ∧
    wCl3248.S5.reg .rcx = some (.un (.zext .W16) .W32 (.reg .r12)) ∧
    wCl3248.S5.reg .rdx = some (.load 14 16 8) ∧
    wCl3248.S5.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) ∧
    wCl3248.S5.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3248.S5.reg .rbx = some (.reg .rbx) ∧
    wCl3248.S5.reg .r12 = some (.reg .r12) ∧
    wCl3248.S5.reg .r13 = some (.reg .r13) ∧
    wCl3248.S5.reg .r14 = some (.reg .r14) ∧
    wCl3248.S5.mem = [⟨0, 544, 8, (.load 14 8 8)⟩, ⟨0, 536, 8, (.load 14 0 8)⟩, ⟨0, 552, 8, (.load 14 16 8)⟩, ⟨0,
      816, 8, (.load 14 8 8)⟩, ⟨0, 808, 8, (.load 14 0 8)⟩, ⟨0, 824, 8, (.load 14 16 8)⟩] ∧
    writesWithin wCl3248.S5 scrLim = true := by
  decide +kernel

/-- `wCl3271`'s edge to `3383` (state `S0`), and its dirty ranges. -/
theorem wCl3271_0_3383 :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evJ 3383) 14 wCl3271.S0
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3271 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3271 .rdx .rcx) (evJ 3383)) = true
          := by
  decide +kernel

/-- `wCl3271`'s edge to `3366` (state `S0`), and its dirty ranges. -/
theorem wCl3271_0_3366 :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evB 3366 3373) 14 wCl3271.S0
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3271 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3271 .rdx .rcx) (evB 3366 3373)) =
          true := by
  decide +kernel

/-- `wCl3271`'s edge to `3284` (state `S1`), and its dirty ranges. -/
theorem wCl3271_1_3284 :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evB 3284 3291) 14 wCl3271.S1
        Serial.writable = true ∧
      ((evCl 3271 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3271 .rdx .rcx) (evB 3284 3291)) =
          true := by
  decide +kernel

/-- `wCl3271`'s edge to `3284` (state `S2`), and its dirty ranges. -/
theorem wCl3271_2_3284 :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evB 3284 3291) 14 wCl3271.S2
        Serial.writable = true ∧
      ((evCl 3271 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3271 .rdx .rcx) (evB 3284 3291)) =
          true := by
  decide +kernel

/-- `wCl3271`'s edge to `3383` (state `S3`), and its dirty ranges. -/
theorem wCl3271_3_3383 :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evJ 3383) 14 wCl3271.S3
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3271 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3271 .rdx .rcx) (evJ 3383)) = true
          := by
  decide +kernel

/-- `wCl3271`'s edge to `3284` (state `S4`), and its dirty ranges. -/
theorem wCl3271_4_3284 :
    edgeOk2 [] (evCl 3271 .rdx .rcx) (evB 3284 3291) 14 wCl3271.S4
        Serial.writable = true ∧
      ((evCl 3271 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3271 .rdx .rcx) (evB 3284 3291)) =
          true := by
  decide +kernel

/-- `wCl3271`'s state `S0` (to `3383`, `3366`): registers and writes. -/
theorem wCl3271_f0 :
    wCl3271.S0.reg .rax = some (.lit 18446744073709551615) ∧
    wCl3271.S0.reg .rcx = some (.un (.zext .W8) .W32 (.load 14 28 1)) ∧
    wCl3271.S0.reg .rdx = some (.load 0 552 8) ∧
    wCl3271.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3271.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3271.S0.reg .r12 = some (.reg .r12) ∧
    wCl3271.S0.reg .r13 = some (.reg .r13) ∧
    wCl3271.S0.reg .r14 = some (.reg .r14) ∧
    wCl3271.S0.mem = [⟨14, 28, 1, (.lit 2)⟩, ⟨14, 8, 8, (.load 0 544 8)⟩, ⟨14, 0, 8, (.load 0 536 8)⟩, ⟨14, 16, 8,
      (.load 0 552 8)⟩] ∧
    writesWithin wCl3271.S0 ((14, 0, 32) :: scrLim) = true := by
  decide +kernel

/-- `wCl3271`'s state `S1` (to `3284`): registers and writes. -/
theorem wCl3271_f1 :
    wCl3271.S1.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3271.S1.reg .rcx = some (.load 14 0 8) ∧
    wCl3271.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3271.S1.reg .rbx = some (.reg .rbx) ∧
    wCl3271.S1.reg .r12 = some (.reg .r12) ∧
    wCl3271.S1.reg .r13 = some (.reg .r13) ∧
    wCl3271.S1.reg .r14 = some (.reg .r14) ∧
    wCl3271.S1.mem = [] ∧
    writesWithin wCl3271.S1 scrLim = true := by
  decide +kernel

/-- `wCl3271`'s state `S2` (to `3284`): registers and writes. -/
theorem wCl3271_f2 :
    wCl3271.S2.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3271.S2.reg .rcx = some (.load 14 8 8) ∧
    wCl3271.S2.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3271.S2.reg .rbx = some (.reg .rbx) ∧
    wCl3271.S2.reg .r12 = some (.reg .r12) ∧
    wCl3271.S2.reg .r13 = some (.reg .r13) ∧
    wCl3271.S2.reg .r14 = some (.reg .r14) ∧
    wCl3271.S2.mem = [] ∧
    writesWithin wCl3271.S2 scrLim = true := by
  decide +kernel

/-- `wCl3271`'s state `S3` (to `3383`): registers and writes. -/
theorem wCl3271_f3 :
    wCl3271.S3.reg .rax = some (.lit 18446744073709551615) ∧
    wCl3271.S3.reg .rcx = some (.load 0 552 8) ∧
    wCl3271.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3271.S3.reg .rbx = some (.reg .rbx) ∧
    wCl3271.S3.reg .r12 = some (.reg .r12) ∧
    wCl3271.S3.reg .r13 = some (.reg .r13) ∧
    wCl3271.S3.reg .r14 = some (.reg .r14) ∧
    wCl3271.S3.mem = [⟨14, 8, 8, (.load 0 544 8)⟩, ⟨14, 0, 8, (.load 0 536 8)⟩, ⟨14, 16, 8, (.load 0 552 8)⟩] ∧
    writesWithin wCl3271.S3 ((14, 0, 32) :: scrLim) = true := by
  decide +kernel

/-- `wCl3271`'s state `S4` (to `3284`): registers and writes. -/
theorem wCl3271_f4 :
    wCl3271.S4.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3271.S4.reg .rcx = some (.load 14 16 8) ∧
    wCl3271.S4.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3271.S4.reg .rbx = some (.reg .rbx) ∧
    wCl3271.S4.reg .r12 = some (.reg .r12) ∧
    wCl3271.S4.reg .r13 = some (.reg .r13) ∧
    wCl3271.S4.reg .r14 = some (.reg .r14) ∧
    wCl3271.S4.mem = [] ∧
    writesWithin wCl3271.S4 scrLim = true := by
  decide +kernel

/-- `wCl3313`'s edge to `3058` (state `S0`), and its dirty ranges. -/
theorem wCl3313_0_3058 :
    edgeOk2 [] (evCl 3313 .rcx .rdx) (evB 3058 3064) 14 wCl3313.S0
        Serial.writable = true ∧
      ((evCl 3313 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3313 .rcx .rdx) (evB 3058 3064)) =
          true := by
  decide +kernel

/-- `wCl3313`'s edge to `3444` (state `S1`), and its dirty ranges. -/
theorem wCl3313_1_3444 :
    edgeOk2 [] (evCl 3313 .rcx .rdx) (evB 3444 3449) 14 wCl3313.S1
        Serial.writable = true ∧
      ((evCl 3313 .rcx .rdx).dirty ++ Serial.writable).all (covered [] [] (evCl 3313 .rcx .rdx) (evB 3444 3449)) =
          true := by
  decide +kernel

/-- The ghosts of `wCl3313`'s leaf at `3334` (`(evPg 3334 .rax)`). -/
def wCl3313_σ3_3334 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 8)))]

/-- `wCl3313`'s edge to `3334` (state `S3`), and its dirty ranges. -/
theorem wCl3313_3_3334 :
    edgeOk2 wCl3313_σ3_3334 (evCl 3313 .rcx .rdx) (evPg 3334 .rax) 14 wCl3313.S3
        Serial.writable = true ∧
      ((evCl 3313 .rcx .rdx).dirty ++ Serial.writable).all (covered wCl3313_σ3_3334 [] (evCl 3313 .rcx .rdx) (evPg
          3334 .rax)) = true := by
  decide +kernel

/-- `wCl3313`'s state `S0` (to `3058`): registers and writes. -/
theorem wCl3313_f0 :
    wCl3313.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3313.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3313.S0.reg .r12 = some (.reg .r12) ∧
    wCl3313.S0.reg .r13 = some (.reg .r13) ∧
    wCl3313.S0.reg .r14 = some (.reg .r14) ∧
    wCl3313.S0.mem = [] ∧
    writesWithin wCl3313.S0 scrLim = true := by
  decide +kernel

/-- `wCl3313`'s state `S1` (to `3444`): registers and writes. -/
theorem wCl3313_f1 :
    wCl3313.S1.reg .rcx = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3313.S1.reg .rdx = some (.load 14 16 8) ∧
    wCl3313.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3313.S1.reg .rbx = some (.reg .rbx) ∧
    wCl3313.S1.reg .r12 = some (.reg .r12) ∧
    wCl3313.S1.reg .r13 = some (.reg .r13) ∧
    wCl3313.S1.reg .r14 = some (.reg .r14) ∧
    wCl3313.S1.mem = [⟨0, 544, 8, (.load 14 8 8)⟩, ⟨0, 536, 8, (.load 14 0 8)⟩, ⟨0, 552, 8, (.load 14 16 8)⟩, ⟨0,
      816, 8, (.load 14 8 8)⟩, ⟨0, 808, 8, (.load 14 0 8)⟩, ⟨0, 824, 8, (.load 14 16 8)⟩] ∧
    writesWithin wCl3313.S1 scrLim = true := by
  decide +kernel

/-- `wCl3313`'s state `S3` (to `3334`): registers and writes. -/
theorem wCl3313_f3 :
    wCl3313.S3.reg .rax = some (.var 65) ∧
    wCl3313.S3.reg .rcx = some (.un (.zext .W16) .W32 (.reg .rbx)) ∧
    wCl3313.S3.reg .rdx = some (.load 14 16 8) ∧
    wCl3313.S3.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) ∧
    wCl3313.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3313.S3.reg .rbx = some (.reg .rbx) ∧
    wCl3313.S3.reg .r12 = some (.reg .r12) ∧
    wCl3313.S3.reg .r13 = some (.reg .r13) ∧
    wCl3313.S3.reg .r14 = some (.reg .r14) ∧
    wCl3313.S3.mem = [⟨0, 544, 8, (.load 14 8 8)⟩, ⟨0, 536, 8, (.load 14 0 8)⟩, ⟨0, 552, 8, (.load 14 16 8)⟩, ⟨0,
      816, 8, (.load 14 8 8)⟩, ⟨0, 808, 8, (.load 14 0 8)⟩, ⟨0, 824, 8, (.load 14 16 8)⟩] ∧
    writesWithin wCl3313.S3 scrLim = true := by
  decide +kernel

/-- `wCl3336`'s edge to `3460` (state `S0`), and its dirty ranges. -/
theorem wCl3336_0_3460 :
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evB 3460 3467) 14 wCl3336.S0
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3336 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3336 .rdx .rcx) (evB 3460 3467)) =
          true := by
  decide +kernel

/-- `wCl3336`'s edge to `3383` (state `S0`), and its dirty ranges. -/
theorem wCl3336_0_3383 :
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evJ 3383) 14 wCl3336.S0
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3336 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3336 .rdx .rcx) (evJ 3383)) = true
          := by
  decide +kernel

/-- `wCl3336`'s edge to `3412` (state `S1`), and its dirty ranges. -/
theorem wCl3336_1_3412 :
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evB 3412 3419) 14 wCl3336.S1
        Serial.writable = true ∧
      ((evCl 3336 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3336 .rdx .rcx) (evB 3412 3419)) =
          true := by
  decide +kernel

/-- `wCl3336`'s edge to `3412` (state `S2`), and its dirty ranges. -/
theorem wCl3336_2_3412 :
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evB 3412 3419) 14 wCl3336.S2
        Serial.writable = true ∧
      ((evCl 3336 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3336 .rdx .rcx) (evB 3412 3419)) =
          true := by
  decide +kernel

/-- `wCl3336`'s edge to `3412` (state `S3`), and its dirty ranges. -/
theorem wCl3336_3_3412 :
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evB 3412 3419) 14 wCl3336.S3
        Serial.writable = true ∧
      ((evCl 3336 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3336 .rdx .rcx) (evB 3412 3419)) =
          true := by
  decide +kernel

/-- `wCl3336`'s edge to `3383` (state `S4`), and its dirty ranges. -/
theorem wCl3336_4_3383 :
    edgeOk2 [] (evCl 3336 .rdx .rcx) (evJ 3383) 14 wCl3336.S4
        (Serial.writable ++ [(14, 0, 32)]) = true ∧
      ((evCl 3336 .rdx .rcx).dirty ++ Serial.writable).all (covered [] [] (evCl 3336 .rdx .rcx) (evJ 3383)) = true
          := by
  decide +kernel

/-- `wCl3336`'s state `S0` (to `3460`, `3383`): registers and writes. -/
theorem wCl3336_f0 :
    wCl3336.S0.reg .rax = some (.lit 18446744073709551615) ∧
    wCl3336.S0.reg .rcx = some (.un (.zext .W8) .W32 (.load 14 28 1)) ∧
    wCl3336.S0.reg .rdx = some (.load 0 552 8) ∧
    wCl3336.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3336.S0.reg .rbx = some (.reg .rbx) ∧
    wCl3336.S0.reg .r12 = some (.reg .r12) ∧
    wCl3336.S0.reg .r13 = some (.reg .r13) ∧
    wCl3336.S0.reg .r14 = some (.reg .r14) ∧
    wCl3336.S0.mem = [⟨14, 28, 1, (.lit 2)⟩, ⟨14, 8, 8, (.load 0 544 8)⟩, ⟨14, 0, 8, (.load 0 536 8)⟩, ⟨14, 16, 8,
      (.load 0 552 8)⟩] ∧
    writesWithin wCl3336.S0 ((14, 0, 32) :: scrLim) = true := by
  decide +kernel

/-- `wCl3336`'s state `S1` (to `3412`): registers and writes. -/
theorem wCl3336_f1 :
    wCl3336.S1.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3336.S1.reg .rcx = some (.load 14 0 8) ∧
    wCl3336.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3336.S1.reg .rbx = some (.reg .rbx) ∧
    wCl3336.S1.reg .r12 = some (.reg .r12) ∧
    wCl3336.S1.reg .r13 = some (.reg .r13) ∧
    wCl3336.S1.reg .r14 = some (.reg .r14) ∧
    wCl3336.S1.mem = [] ∧
    writesWithin wCl3336.S1 scrLim = true := by
  decide +kernel

/-- `wCl3336`'s state `S2` (to `3412`): registers and writes. -/
theorem wCl3336_f2 :
    wCl3336.S2.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3336.S2.reg .rcx = some (.load 14 8 8) ∧
    wCl3336.S2.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3336.S2.reg .rbx = some (.reg .rbx) ∧
    wCl3336.S2.reg .r12 = some (.reg .r12) ∧
    wCl3336.S2.reg .r13 = some (.reg .r13) ∧
    wCl3336.S2.reg .r14 = some (.reg .r14) ∧
    wCl3336.S2.mem = [] ∧
    writesWithin wCl3336.S2 scrLim = true := by
  decide +kernel

/-- `wCl3336`'s state `S3` (to `3412`): registers and writes. -/
theorem wCl3336_f3 :
    wCl3336.S3.reg .rax = some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) ∧
    wCl3336.S3.reg .rcx = some (.load 14 16 8) ∧
    wCl3336.S3.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3336.S3.reg .rbx = some (.reg .rbx) ∧
    wCl3336.S3.reg .r12 = some (.reg .r12) ∧
    wCl3336.S3.reg .r13 = some (.reg .r13) ∧
    wCl3336.S3.reg .r14 = some (.reg .r14) ∧
    wCl3336.S3.mem = [] ∧
    writesWithin wCl3336.S3 scrLim = true := by
  decide +kernel

/-- `wCl3336`'s state `S4` (to `3383`): registers and writes. -/
theorem wCl3336_f4 :
    wCl3336.S4.reg .rax = some (.lit 18446744073709551615) ∧
    wCl3336.S4.reg .rcx = some (.load 0 552 8) ∧
    wCl3336.S4.reg .rsp = some (.ptr 0 (8)) ∧
    wCl3336.S4.reg .rbx = some (.reg .rbx) ∧
    wCl3336.S4.reg .r12 = some (.reg .r12) ∧
    wCl3336.S4.reg .r13 = some (.reg .r13) ∧
    wCl3336.S4.reg .r14 = some (.reg .r14) ∧
    wCl3336.S4.mem = [⟨14, 8, 8, (.load 0 544 8)⟩, ⟨14, 0, 8, (.load 0 536 8)⟩, ⟨14, 16, 8, (.load 0 552 8)⟩] ∧
    writesWithin wCl3336.S4 ((14, 0, 32) :: scrLim) = true := by
  decide +kernel

/-- The ghosts of `wJ3064`'s leaf at `3480` (`cCounts0`). -/
def wJ3064_σ0_3480 : List (Nat × Sym) :=
  [(46, .var 54)]

/-- `wJ3064`'s edge to `3480` (state `S0`), and its dirty ranges. -/
theorem wJ3064_0_3480 :
    edgeOk2 wJ3064_σ0_3480 (evJ 3064) cCounts0 14 wJ3064.S0
        Serial.writable = true ∧
      ((evJ 3064).dirty ++ Serial.writable).all (covered wJ3064_σ0_3480 [] (evJ 3064) cCounts0) = true := by
  decide +kernel

/-- The ghosts of `wJ3064`'s leaf at `3070` (`cEv`). -/
def wJ3064_σ0_3070 : List (Nat × Sym) :=
  [(46, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.reg .r13)) (.lit 8))]

/-- `wJ3064`'s edge to `3070` (state `S0`), and its dirty ranges. -/
theorem wJ3064_0_3070 :
    edgeOk2 wJ3064_σ0_3070 (evJ 3064) cEv 14 wJ3064.S0
        Serial.writable = true ∧
      ((evJ 3064).dirty ++ Serial.writable).all (covered wJ3064_σ0_3070 [] (evJ 3064) cEv) = true := by
  decide +kernel

/-- `wJ3064`'s state `S0` (to `3480`, `3070`): registers and writes. -/
theorem wJ3064_f0 :
    wJ3064.S0.reg .rax = some (.bin .add .W64 (.reg .r13) (.lit 24)) ∧
    wJ3064.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3064.S0.reg .r13 = some (.bin .add .W64 (.lit 32) (.reg .r13)) ∧
    wJ3064.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3064.S0.reg .r12 = some (.reg .r12) ∧
    wJ3064.S0.reg .r14 = some (.reg .r14) ∧
    wJ3064.S0.mem = [] ∧
    writesWithin wJ3064.S0 scrLim = true := by
  decide +kernel

/-- `wJ3166`'s edge to `3064` (state `S0`), and its dirty ranges. -/
theorem wJ3166_0_3064 :
    edgeOk2 [] (evJ 3166) (evJ 3064) 14 wJ3166.S0
        Serial.writable = true ∧
      ((evJ 3166).dirty ++ Serial.writable).all (covered [] [] (evJ 3166) (evJ 3064)) = true := by
  decide +kernel

/-- `wJ3166`'s edge to `4339` (state `S0`), and its dirty ranges. -/
theorem wJ3166_0_4339 :
    edgeOk2 [] (evJ 3166) cFailA 14 wJ3166.S0
        Serial.writable = true ∧
      ((evJ 3166).dirty ++ Serial.writable).all (covered [] [] (evJ 3166) cFailA) = true := by
  decide +kernel

/-- `wJ3166`'s state `S0` (to `3064`, `4339`): registers and writes. -/
theorem wJ3166_f0 :
    wJ3166.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3166.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3166.S0.reg .r12 = some (.reg .r12) ∧
    wJ3166.S0.reg .r13 = some (.reg .r13) ∧
    wJ3166.S0.reg .r14 = some (.reg .r14) ∧
    wJ3166.S0.mem = [] ∧
    writesWithin wJ3166.S0 scrLim = true := by
  decide +kernel

/-- `wJ3291`'s edge to `3383` (state `S0`), and its dirty ranges. -/
theorem wJ3291_0_3383 :
    edgeOk2 [] (evJ 3291) (evJ 3383) 14 wJ3291.S0
        Serial.writable = true ∧
      ((evJ 3291).dirty ++ Serial.writable).all (covered [] [] (evJ 3291) (evJ 3383)) = true := by
  decide +kernel

/-- `wJ3291`'s edge to `3383` (state `S1`), and its dirty ranges. -/
theorem wJ3291_1_3383 :
    edgeOk2 [] (evJ 3291) (evJ 3383) 14 wJ3291.S1
        Serial.writable = true ∧
      ((evJ 3291).dirty ++ Serial.writable).all (covered [] [] (evJ 3291) (evJ 3383)) = true := by
  decide +kernel

/-- `wJ3291`'s edge to `3366` (state `S1`), and its dirty ranges. -/
theorem wJ3291_1_3366 :
    edgeOk2 [] (evJ 3291) (evB 3366 3373) 14 wJ3291.S1
        Serial.writable = true ∧
      ((evJ 3291).dirty ++ Serial.writable).all (covered [] [] (evJ 3291) (evB 3366 3373)) = true := by
  decide +kernel

/-- `wJ3291`'s state `S0` (to `3383`): registers and writes. -/
theorem wJ3291_f0 :
    wJ3291.S0.reg .rax = some (.load 0 1032 8) ∧
    wJ3291.S0.reg .rcx = some (.load 0 1040 8) ∧
    wJ3291.S0.reg .rdx = some (.load 0 1072 8) ∧
    wJ3291.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3291.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3291.S0.reg .r12 = some (.reg .r12) ∧
    wJ3291.S0.reg .r13 = some (.reg .r13) ∧
    wJ3291.S0.reg .r14 = some (.reg .r14) ∧
    wJ3291.S0.mem = [⟨0, 504, 8, (.load 0 1040 8)⟩, ⟨0, 512, 8, (.load 0 1072 8)⟩, ⟨0, 520, 8, (.load 0 1064 8)⟩,
      ⟨0, 292, 4, (.load 0 1056 4)⟩] ∧
    writesWithin wJ3291.S0 scrLim = true := by
  decide +kernel

/-- `wJ3291`'s state `S1` (to `3383`, `3366`): registers and writes. -/
theorem wJ3291_f1 :
    wJ3291.S1.reg .rax = some (.lit 18446744073709551615) ∧
    wJ3291.S1.reg .rcx = some (.load 0 1040 8) ∧
    wJ3291.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3291.S1.reg .rbx = some (.reg .rbx) ∧
    wJ3291.S1.reg .r12 = some (.reg .r12) ∧
    wJ3291.S1.reg .r13 = some (.reg .r13) ∧
    wJ3291.S1.reg .r14 = some (.reg .r14) ∧
    wJ3291.S1.mem = [] ∧
    writesWithin wJ3291.S1 scrLim = true := by
  decide +kernel

/-- `wJ3373`'s edge to `3467` (state `S0`), and its dirty ranges. -/
theorem wJ3373_0_3467 :
    edgeOk2 [] (evJ 3373) (evJ 3467) 14 wJ3373.S0
        Serial.writable = true ∧
      ((evJ 3373).dirty ++ Serial.writable).all (covered [] [] (evJ 3373) (evJ 3467)) = true := by
  decide +kernel

/-- `wJ3373`'s state `S0` (to `3467`): registers and writes. -/
theorem wJ3373_f0 :
    wJ3373.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3373.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3373.S0.reg .r12 = some (.reg .r12) ∧
    wJ3373.S0.reg .r13 = some (.reg .r13) ∧
    wJ3373.S0.reg .r14 = some (.reg .r14) ∧
    wJ3373.S0.mem = [] ∧
    writesWithin wJ3373.S0 scrLim = true := by
  decide +kernel

/-- `wJ3383`'s edge to `3064` (state `S0`), and its dirty ranges. -/
theorem wJ3383_0_3064 :
    edgeOk2 [] (evJ 3383) (evJ 3064) 14 wJ3383.S0
        Serial.writable = true ∧
      ((evJ 3383).dirty ++ Serial.writable).all (covered [] [] (evJ 3383) (evJ 3064)) = true := by
  decide +kernel

/-- `wJ3383`'s edge to `4364` (state `S0`), and its dirty ranges. -/
theorem wJ3383_0_4364 :
    edgeOk2 [] (evJ 3383) (evB 4364 4370) 14 wJ3383.S0
        Serial.writable = true ∧
      ((evJ 3383).dirty ++ Serial.writable).all (covered [] [] (evJ 3383) (evB 4364 4370)) = true := by
  decide +kernel

/-- `wJ3383`'s state `S0` (to `3064`, `4364`): registers and writes. -/
theorem wJ3383_f0 :
    wJ3383.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3383.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3383.S0.reg .r12 = some (.reg .r12) ∧
    wJ3383.S0.reg .r13 = some (.reg .r13) ∧
    wJ3383.S0.reg .r14 = some (.reg .r14) ∧
    wJ3383.S0.mem = [] ∧
    writesWithin wJ3383.S0 scrLim = true := by
  decide +kernel

/-- `wJ3394`'s edge to `3064` (state `S0`), and its dirty ranges. -/
theorem wJ3394_0_3064 :
    edgeOk2 [] (evJ 3394) (evJ 3064) 14 wJ3394.S0
        Serial.writable = true ∧
      ((evJ 3394).dirty ++ Serial.writable).all (covered [] [] (evJ 3394) (evJ 3064)) = true := by
  decide +kernel

/-- `wJ3394`'s edge to `3146` (state `S0`), and its dirty ranges. -/
theorem wJ3394_0_3146 :
    edgeOk2 [] (evJ 3394) (evB 3146 3152) 14 wJ3394.S0
        Serial.writable = true ∧
      ((evJ 3394).dirty ++ Serial.writable).all (covered [] [] (evJ 3394) (evB 3146 3152)) = true := by
  decide +kernel

/-- `wJ3394`'s edge to `4781` (state `S1`), and its dirty ranges. -/
theorem wJ3394_1_4781 :
    edgeOk2 [] (evJ 3394) (evB 4781 4794) 14 wJ3394.S1
        Serial.writable = true ∧
      ((evJ 3394).dirty ++ Serial.writable).all (covered [] [] (evJ 3394) (evB 4781 4794)) = true := by
  decide +kernel

/-- `wJ3394`'s state `S0` (to `3064`, `3146`): registers and writes. -/
theorem wJ3394_f0 :
    wJ3394.S0.reg .rax = some (.un (.zext .W8) .W32 (.load 0 1040 1)) ∧
    wJ3394.S0.reg .rcx = some (.load 0 1032 8) ∧
    wJ3394.S0.reg .rdx = some (.ptr 0 (1041)) ∧
    wJ3394.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3394.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3394.S0.reg .r12 = some (.reg .r12) ∧
    wJ3394.S0.reg .r13 = some (.reg .r13) ∧
    wJ3394.S0.reg .r14 = some (.reg .r14) ∧
    wJ3394.S0.mem = [⟨0, 895, 8, (.load 0 1128 8)⟩, ⟨0, 887, 8, (.load 0 1120 8)⟩, ⟨0, 879, 8, (.load 0 1112 8)⟩,
      ⟨0, 871, 8, (.load 0 1104 8)⟩, ⟨0, 864, 8, (.load 0 1097 8)⟩, ⟨0, 856, 8, (.load 0 1089 8)⟩, ⟨0, 848, 8,
      (.load 0 1081 8)⟩, ⟨0, 840, 8, (.load 0 1073 8)⟩, ⟨0, 832, 8, (.load 0 1065 8)⟩, ⟨0, 824, 8, (.load 0 1057
      8)⟩, ⟨0, 816, 8, (.load 0 1049 8)⟩, ⟨0, 808, 8, (.load 0 1041 8)⟩] ∧
    writesWithin wJ3394.S0 scrLim = true := by
  decide +kernel

/-- `wJ3394`'s state `S1` (to `4781`): registers and writes. -/
theorem wJ3394_f1 :
    wJ3394.S1.reg .rax = some (.un (.zext .W8) .W32 (.load 0 1040 1)) ∧
    wJ3394.S1.reg .rcx = some (.load 0 1032 8) ∧
    wJ3394.S1.reg .rdx = some (.ptr 0 (1041)) ∧
    wJ3394.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3394.S1.reg .rbx = some (.reg .rbx) ∧
    wJ3394.S1.reg .r12 = some (.reg .r12) ∧
    wJ3394.S1.reg .r13 = some (.reg .r13) ∧
    wJ3394.S1.reg .r14 = some (.reg .r14) ∧
    wJ3394.S1.mem = [⟨0, 895, 8, (.load 0 1128 8)⟩, ⟨0, 887, 8, (.load 0 1120 8)⟩, ⟨0, 879, 8, (.load 0 1112 8)⟩,
      ⟨0, 871, 8, (.load 0 1104 8)⟩, ⟨0, 864, 8, (.load 0 1097 8)⟩, ⟨0, 856, 8, (.load 0 1089 8)⟩, ⟨0, 848, 8,
      (.load 0 1081 8)⟩, ⟨0, 840, 8, (.load 0 1073 8)⟩, ⟨0, 832, 8, (.load 0 1065 8)⟩, ⟨0, 824, 8, (.load 0 1057
      8)⟩, ⟨0, 816, 8, (.load 0 1049 8)⟩, ⟨0, 808, 8, (.load 0 1041 8)⟩] ∧
    writesWithin wJ3394.S1 scrLim = true := by
  decide +kernel

/-- The ghosts of `wJ3411`'s leaf at `3120` (`(evPg 3120 .rax)`). -/
def wJ3411_σ1_3120 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 8)))]

/-- `wJ3411`'s edge to `3120` (state `S1`), and its dirty ranges. -/
theorem wJ3411_1_3120 :
    edgeOk2 wJ3411_σ1_3120 (evJ 3411) (evPg 3120 .rax) 14 wJ3411.S1
        Serial.writable = true ∧
      ((evJ 3411).dirty ++ Serial.writable).all (covered wJ3411_σ1_3120 [] (evJ 3411) (evPg 3120 .rax)) = true := by
  decide +kernel

/-- `wJ3411`'s state `S1` (to `3120`): registers and writes. -/
theorem wJ3411_f1 :
    wJ3411.S1.reg .rax = some (.var 65) ∧
    wJ3411.S1.reg .rcx = some (.un (.zext .W16) .W32 (.reg .rbx)) ∧
    wJ3411.S1.reg .rsi = some (.var 66) ∧
    wJ3411.S1.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) ∧
    wJ3411.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3411.S1.reg .rbx = some (.reg .rbx) ∧
    wJ3411.S1.reg .r12 = some (.reg .r12) ∧
    wJ3411.S1.reg .r13 = some (.reg .r13) ∧
    wJ3411.S1.reg .r14 = some (.reg .r14) ∧
    wJ3411.S1.mem = [] ∧
    writesWithin wJ3411.S1 scrLim = true := by
  decide +kernel

/-- `wJ3419`'s edge to `3383` (state `S0`), and its dirty ranges. -/
theorem wJ3419_0_3383 :
    edgeOk2 [] (evJ 3419) (evJ 3383) 14 wJ3419.S0
        Serial.writable = true ∧
      ((evJ 3419).dirty ++ Serial.writable).all (covered [] [] (evJ 3419) (evJ 3383)) = true := by
  decide +kernel

/-- `wJ3419`'s edge to `3460` (state `S0`), and its dirty ranges. -/
theorem wJ3419_0_3460 :
    edgeOk2 [] (evJ 3419) (evB 3460 3467) 14 wJ3419.S0
        Serial.writable = true ∧
      ((evJ 3419).dirty ++ Serial.writable).all (covered [] [] (evJ 3419) (evB 3460 3467)) = true := by
  decide +kernel

/-- `wJ3419`'s edge to `3383` (state `S1`), and its dirty ranges. -/
theorem wJ3419_1_3383 :
    edgeOk2 [] (evJ 3419) (evJ 3383) 14 wJ3419.S1
        Serial.writable = true ∧
      ((evJ 3419).dirty ++ Serial.writable).all (covered [] [] (evJ 3419) (evJ 3383)) = true := by
  decide +kernel

/-- `wJ3419`'s state `S0` (to `3383`, `3460`): registers and writes. -/
theorem wJ3419_f0 :
    wJ3419.S0.reg .rax = some (.lit 18446744073709551615) ∧
    wJ3419.S0.reg .rcx = some (.load 0 1040 8) ∧
    wJ3419.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3419.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3419.S0.reg .r12 = some (.reg .r12) ∧
    wJ3419.S0.reg .r13 = some (.reg .r13) ∧
    wJ3419.S0.reg .r14 = some (.reg .r14) ∧
    wJ3419.S0.mem = [] ∧
    writesWithin wJ3419.S0 scrLim = true := by
  decide +kernel

/-- `wJ3419`'s state `S1` (to `3383`): registers and writes. -/
theorem wJ3419_f1 :
    wJ3419.S1.reg .rax = some (.load 0 1032 8) ∧
    wJ3419.S1.reg .rcx = some (.load 0 1040 8) ∧
    wJ3419.S1.reg .rdx = some (.load 0 1072 8) ∧
    wJ3419.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3419.S1.reg .rbx = some (.reg .rbx) ∧
    wJ3419.S1.reg .r12 = some (.reg .r12) ∧
    wJ3419.S1.reg .r13 = some (.reg .r13) ∧
    wJ3419.S1.reg .r14 = some (.reg .r14) ∧
    wJ3419.S1.mem = [⟨0, 504, 8, (.load 0 1040 8)⟩, ⟨0, 512, 8, (.load 0 1072 8)⟩, ⟨0, 520, 8, (.load 0 1064 8)⟩,
      ⟨0, 292, 4, (.load 0 1056 4)⟩] ∧
    writesWithin wJ3419.S1 scrLim = true := by
  decide +kernel

/-- The ghosts of `wJ3437`'s leaf at `3269` (`(evPg 3269 .rax)`). -/
def wJ3437_σ0_3269 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) (.lit 8)))]

/-- `wJ3437`'s edge to `3269` (state `S0`), and its dirty ranges. -/
theorem wJ3437_0_3269 :
    edgeOk2 wJ3437_σ0_3269 (evJ 3437) (evPg 3269 .rax) 14 wJ3437.S0
        Serial.writable = true ∧
      ((evJ 3437).dirty ++ Serial.writable).all (covered wJ3437_σ0_3269 [] (evJ 3437) (evPg 3269 .rax)) = true := by
  decide +kernel

/-- `wJ3437`'s state `S0` (to `3269`): registers and writes. -/
theorem wJ3437_f0 :
    wJ3437.S0.reg .rax = some (.var 65) ∧
    wJ3437.S0.reg .rcx = some (.un (.zext .W16) .W32 (.reg .r12)) ∧
    wJ3437.S0.reg .rsi = some (.var 66) ∧
    wJ3437.S0.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .r12)) (.lit 16)) ∧
    wJ3437.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3437.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3437.S0.reg .r12 = some (.reg .r12) ∧
    wJ3437.S0.reg .r13 = some (.reg .r13) ∧
    wJ3437.S0.reg .r14 = some (.reg .r14) ∧
    wJ3437.S0.mem = [] ∧
    writesWithin wJ3437.S0 scrLim = true := by
  decide +kernel

/-- The ghosts of `wJ3449`'s leaf at `3334` (`(evPg 3334 .rax)`). -/
def wJ3449_σ0_3334 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 8)))]

/-- `wJ3449`'s edge to `3334` (state `S0`), and its dirty ranges. -/
theorem wJ3449_0_3334 :
    edgeOk2 wJ3449_σ0_3334 (evJ 3449) (evPg 3334 .rax) 14 wJ3449.S0
        Serial.writable = true ∧
      ((evJ 3449).dirty ++ Serial.writable).all (covered wJ3449_σ0_3334 [] (evJ 3449) (evPg 3334 .rax)) = true := by
  decide +kernel

/-- `wJ3449`'s state `S0` (to `3334`): registers and writes. -/
theorem wJ3449_f0 :
    wJ3449.S0.reg .rax = some (.var 65) ∧
    wJ3449.S0.reg .rcx = some (.un (.zext .W16) .W32 (.reg .rbx)) ∧
    wJ3449.S0.reg .rsi = some (.var 66) ∧
    wJ3449.S0.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) ∧
    wJ3449.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3449.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3449.S0.reg .r12 = some (.reg .r12) ∧
    wJ3449.S0.reg .r13 = some (.reg .r13) ∧
    wJ3449.S0.reg .r14 = some (.reg .r14) ∧
    wJ3449.S0.mem = [] ∧
    writesWithin wJ3449.S0 scrLim = true := by
  decide +kernel

/-- `wJ3467`'s edge to `3383` (state `S0`), and its dirty ranges. -/
theorem wJ3467_0_3383 :
    edgeOk2 [] (evJ 3467) (evJ 3383) 14 wJ3467.S0
        Serial.writable = true ∧
      ((evJ 3467).dirty ++ Serial.writable).all (covered [] [] (evJ 3467) (evJ 3383)) = true := by
  decide +kernel

/-- `wJ3467`'s edge to `3383` (state `S1`), and its dirty ranges. -/
theorem wJ3467_1_3383 :
    edgeOk2 [] (evJ 3467) (evJ 3383) 14 wJ3467.S1
        Serial.writable = true ∧
      ((evJ 3467).dirty ++ Serial.writable).all (covered [] [] (evJ 3467) (evJ 3383)) = true := by
  decide +kernel

/-- `wJ3467`'s state `S0` (to `3383`): registers and writes. -/
theorem wJ3467_f0 :
    wJ3467.S0.reg .rax = some (.lit 18446744073709551615) ∧
    wJ3467.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3467.S0.reg .rbx = some (.reg .rbx) ∧
    wJ3467.S0.reg .r12 = some (.reg .r12) ∧
    wJ3467.S0.reg .r13 = some (.reg .r13) ∧
    wJ3467.S0.reg .r14 = some (.reg .r14) ∧
    wJ3467.S0.mem = [] ∧
    writesWithin wJ3467.S0 scrLim = true := by
  decide +kernel

/-- `wJ3467`'s state `S1` (to `3383`): registers and writes. -/
theorem wJ3467_f1 :
    wJ3467.S1.reg .rax = some (.load 0 1032 8) ∧
    wJ3467.S1.reg .rcx = some (.load 0 1072 8) ∧
    wJ3467.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wJ3467.S1.reg .rbx = some (.reg .rbx) ∧
    wJ3467.S1.reg .r12 = some (.reg .r12) ∧
    wJ3467.S1.reg .r13 = some (.reg .r13) ∧
    wJ3467.S1.reg .r14 = some (.reg .r14) ∧
    wJ3467.S1.mem = [⟨0, 512, 8, (.load 0 1072 8)⟩, ⟨0, 520, 8, (.load 0 1064 8)⟩, ⟨0, 292, 4, (.load 0 1056 4)⟩,
      ⟨0, 504, 8, (.load 0 1040 8)⟩] ∧
    writesWithin wJ3467.S1 scrLim = true := by
  decide +kernel

/-- `wJ4794`'s edge to `4339` (state `S0`), and its dirty ranges. -/
theorem wJ4794_0_4339 :
    edgeOk2 [] (evJ 4794) cFailA 14 wJ4794.S0
        Serial.writable = true ∧
      ((evJ 4794).dirty ++ Serial.writable).all (covered [] [] (evJ 4794) cFailA) = true := by
  decide +kernel

/-- `wJ4794`'s state `S0` (to `4339`): registers and writes. -/
theorem wJ4794_f0 :
    wJ4794.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wJ4794.S0.reg .rbx = some (.reg .rbx) ∧
    wJ4794.S0.reg .r12 = some (.reg .r12) ∧
    wJ4794.S0.reg .r13 = some (.reg .r13) ∧
    wJ4794.S0.reg .r14 = some (.reg .r14) ∧
    wJ4794.S0.mem = [] ∧
    writesWithin wJ4794.S0 scrLim = true := by
  decide +kernel

/-- `wB3058`'s call of `link`, back at `3064` (state `S0`), and its dirty ranges. -/
theorem wB3058_0_3064 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3058 3064) (evJ 3064) 14
        wB3058.S0 Serial.writable
        [(3, 0, 768)] [] = true ∧
      ((evB 3058 3064).dirty ++ Serial.writable ++ [(3, 0, 768)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3058 3064) (evJ 3064)) = true := by
  decide +kernel

/-- `wB3058`'s state `S0` (to `3064`): registers and writes. -/
theorem wB3058_f0 :
    wB3058.S0.reg .rdx = some (.un .trunc .W32 (.reg .r12)) ∧
    wB3058.S0.reg .rsi = some (.un .trunc .W32 (.reg .rbx)) ∧
    wB3058.S0.reg .rdi = some (.ptr 3 (0)) ∧
    wB3058.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3058.S0.reg .rbx = some (.reg .rbx) ∧
    wB3058.S0.reg .r12 = some (.reg .r12) ∧
    wB3058.S0.reg .r13 = some (.reg .r13) ∧
    wB3058.S0.reg .r14 = some (.reg .r14) ∧
    wB3058.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3058.S0 scrLim = true := by
  decide +kernel

/-- `wB3146`'s call of `spread`, back at `3152` (state `S0`), and its dirty ranges. -/
theorem wB3146_0_3152 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3146 3152) (evB 3152 3166) 14
        wB3146.S0 Serial.writable
        [(3, 0, 768), (0, 1032, 1136)] [] = true ∧
      ((evB 3146 3152).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3146 3152) (evB 3152 3166)) = true := by
  decide +kernel

/-- `wB3146`'s state `S0` (to `3152`): registers and writes. -/
theorem wB3146_f0 :
    wB3146.S0.reg .rcx = some (.ptr 0 (712)) ∧
    wB3146.S0.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧
    wB3146.S0.reg .rsi = some (.ptr 3 (0)) ∧
    wB3146.S0.reg .rdi = some (.ptr 0 (1032)) ∧
    wB3146.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3146.S0.reg .rbx = some (.reg .rbx) ∧
    wB3146.S0.reg .r12 = some (.reg .r12) ∧
    wB3146.S0.reg .r13 = some (.reg .r13) ∧
    wB3146.S0.reg .r14 = some (.reg .r14) ∧
    wB3146.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3146.S0 scrLim = true := by
  decide +kernel

/-- `wB3366`'s call of `spread`, back at `3373` (state `S0`), and its dirty ranges. -/
theorem wB3366_0_3373 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3366 3373) (evJ 3373) 14
        wB3366.S0 Serial.writable
        [(3, 0, 768), (0, 1032, 1136)] [] = true ∧
      ((evB 3366 3373).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3366 3373) (evJ 3373)) = true := by
  decide +kernel

/-- `wB3366`'s state `S0` (to `3373`): registers and writes. -/
theorem wB3366_f0 :
    wB3366.S0.reg .rcx = some (.ptr 0 (808)) ∧
    wB3366.S0.reg .rdx = some (.un .trunc .W32 (.reg .r12)) ∧
    wB3366.S0.reg .rsi = some (.ptr 3 (0)) ∧
    wB3366.S0.reg .rdi = some (.ptr 0 (1032)) ∧
    wB3366.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3366.S0.reg .rbx = some (.reg .rbx) ∧
    wB3366.S0.reg .r12 = some (.reg .r12) ∧
    wB3366.S0.reg .r13 = some (.reg .r13) ∧
    wB3366.S0.reg .r14 = some (.reg .r14) ∧
    wB3366.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3366.S0 scrLim = true := by
  decide +kernel

/-- `wB3460`'s call of `spread`, back at `3467` (state `S0`), and its dirty ranges. -/
theorem wB3460_0_3467 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3460 3467) (evJ 3467) 14
        wB3460.S0 Serial.writable
        [(3, 0, 768), (0, 1032, 1136)] [] = true ∧
      ((evB 3460 3467).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3460 3467) (evJ 3467)) = true := by
  decide +kernel

/-- `wB3460`'s state `S0` (to `3467`): registers and writes. -/
theorem wB3460_f0 :
    wB3460.S0.reg .rcx = some (.ptr 0 (808)) ∧
    wB3460.S0.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧
    wB3460.S0.reg .rsi = some (.ptr 3 (0)) ∧
    wB3460.S0.reg .rdi = some (.ptr 0 (1032)) ∧
    wB3460.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3460.S0.reg .rbx = some (.reg .rbx) ∧
    wB3460.S0.reg .r12 = some (.reg .r12) ∧
    wB3460.S0.reg .r13 = some (.reg .r13) ∧
    wB3460.S0.reg .r14 = some (.reg .r14) ∧
    wB3460.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3460.S0 scrLim = true := by
  decide +kernel

/-- `wB3284`'s call of `conflict`, back at `3291` (state `S0`), and its dirty ranges. -/
theorem wB3284_0_3291 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3284 3291) (evJ 3291) 14
        wB3284.S0 Serial.writable
        [(3, 0, 768), (0, 1032, 1136)] [] = true ∧
      ((evB 3284 3291).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3284 3291) (evJ 3291)) = true := by
  decide +kernel

/-- `wB3284`'s state `S0` (to `3291`): registers and writes. -/
theorem wB3284_f0 :
    wB3284.S0.reg .rcx = some (.ptr 0 (536)) ∧
    wB3284.S0.reg .rdx = some (.un .trunc .W32 (.reg .r12)) ∧
    wB3284.S0.reg .rsi = some (.ptr 3 (0)) ∧
    wB3284.S0.reg .rdi = some (.ptr 0 (1032)) ∧
    wB3284.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3284.S0.reg .rbx = some (.reg .rbx) ∧
    wB3284.S0.reg .r12 = some (.reg .r12) ∧
    wB3284.S0.reg .r13 = some (.reg .r13) ∧
    wB3284.S0.reg .r14 = some (.reg .r14) ∧
    wB3284.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3284.S0 scrLim = true := by
  decide +kernel

/-- `wB3387`'s call of `conflict`, back at `3394` (state `S0`), and its dirty ranges. -/
theorem wB3387_0_3394 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3387 3394) (evJ 3394) 14
        wB3387.S0 Serial.writable
        [(3, 0, 768), (0, 1032, 1136)] [] = true ∧
      ((evB 3387 3394).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3387 3394) (evJ 3394)) = true := by
  decide +kernel

/-- `wB3387`'s state `S0` (to `3394`): registers and writes. -/
theorem wB3387_f0 :
    wB3387.S0.reg .rcx = some (.ptr 0 (456)) ∧
    wB3387.S0.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧
    wB3387.S0.reg .rsi = some (.ptr 3 (0)) ∧
    wB3387.S0.reg .rdi = some (.ptr 0 (1032)) ∧
    wB3387.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3387.S0.reg .rbx = some (.reg .rbx) ∧
    wB3387.S0.reg .r12 = some (.reg .r12) ∧
    wB3387.S0.reg .r13 = some (.reg .r13) ∧
    wB3387.S0.reg .r14 = some (.reg .r14) ∧
    wB3387.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3387.S0 scrLim = true := by
  decide +kernel

/-- `wB3412`'s call of `conflict`, back at `3419` (state `S0`), and its dirty ranges. -/
theorem wB3412_0_3419 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3412 3419) (evJ 3419) 14
        wB3412.S0 Serial.writable
        [(3, 0, 768), (0, 1032, 1136)] [] = true ∧
      ((evB 3412 3419).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3412 3419) (evJ 3419)) = true := by
  decide +kernel

/-- `wB3412`'s state `S0` (to `3419`): registers and writes. -/
theorem wB3412_f0 :
    wB3412.S0.reg .rcx = some (.ptr 0 (536)) ∧
    wB3412.S0.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧
    wB3412.S0.reg .rsi = some (.ptr 3 (0)) ∧
    wB3412.S0.reg .rdi = some (.ptr 0 (1032)) ∧
    wB3412.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3412.S0.reg .rbx = some (.reg .rbx) ∧
    wB3412.S0.reg .r12 = some (.reg .r12) ∧
    wB3412.S0.reg .r13 = some (.reg .r13) ∧
    wB3412.S0.reg .r14 = some (.reg .r14) ∧
    wB3412.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3412.S0 scrLim = true := by
  decide +kernel

/-- `wB3406`'s call of `grow`, back at `3411` (state `S0`), and its dirty ranges. -/
theorem wB3406_0_3411 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3406 3411) (evJ 3411) 14
        wB3406.S0 Serial.writable
        [(3, 0, 768)] [] = true ∧
      ((evB 3406 3411).dirty ++ Serial.writable ++ [(3, 0, 768)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3406 3411) (evJ 3411)) = true := by
  decide +kernel

/-- `wB3406`'s state `S0` (to `3411`): registers and writes. -/
theorem wB3406_f0 :
    wB3406.S0.reg .rsi = some (.reg .rbx) ∧
    wB3406.S0.reg .rdi = some (.ptr 3 (0)) ∧
    wB3406.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3406.S0.reg .rbx = some (.reg .rbx) ∧
    wB3406.S0.reg .r12 = some (.reg .r12) ∧
    wB3406.S0.reg .r13 = some (.reg .r13) ∧
    wB3406.S0.reg .r14 = some (.reg .r14) ∧
    wB3406.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3406.S0 scrLim = true := by
  decide +kernel

/-- `wB3432`'s call of `grow`, back at `3437` (state `S0`), and its dirty ranges. -/
theorem wB3432_0_3437 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3432 3437) (evJ 3437) 14
        wB3432.S0 Serial.writable
        [(3, 0, 768)] [] = true ∧
      ((evB 3432 3437).dirty ++ Serial.writable ++ [(3, 0, 768)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3432 3437) (evJ 3437)) = true := by
  decide +kernel

/-- `wB3432`'s state `S0` (to `3437`): registers and writes. -/
theorem wB3432_f0 :
    wB3432.S0.reg .rsi = some (.reg .r12) ∧
    wB3432.S0.reg .rdi = some (.ptr 3 (0)) ∧
    wB3432.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3432.S0.reg .rbx = some (.reg .rbx) ∧
    wB3432.S0.reg .r12 = some (.reg .r12) ∧
    wB3432.S0.reg .r13 = some (.reg .r13) ∧
    wB3432.S0.reg .r14 = some (.reg .r14) ∧
    wB3432.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3432.S0 scrLim = true := by
  decide +kernel

/-- `wB3444`'s call of `grow`, back at `3449` (state `S0`), and its dirty ranges. -/
theorem wB3444_0_3449 :
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] (evB 3444 3449) (evJ 3449) 14
        wB3444.S0 Serial.writable
        [(3, 0, 768)] [] = true ∧
      ((evB 3444 3449).dirty ++ Serial.writable ++ [(3, 0, 768)]).all
        (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (evB 3444 3449) (evJ 3449)) = true := by
  decide +kernel

/-- `wB3444`'s state `S0` (to `3449`): registers and writes. -/
theorem wB3444_f0 :
    wB3444.S0.reg .rsi = some (.reg .rbx) ∧
    wB3444.S0.reg .rdi = some (.ptr 3 (0)) ∧
    wB3444.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB3444.S0.reg .rbx = some (.reg .rbx) ∧
    wB3444.S0.reg .r12 = some (.reg .r12) ∧
    wB3444.S0.reg .r13 = some (.reg .r13) ∧
    wB3444.S0.reg .r14 = some (.reg .r14) ∧
    wB3444.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB3444.S0 scrLim = true := by
  decide +kernel

/-- `wB3152`'s edge to `3064` (state `S0`), and its dirty ranges. -/
theorem wB3152_0_3064 :
    edgeOk2 [] (evB 3152 3166) (evJ 3064) 14 wB3152.S0
        Serial.writable = true ∧
      ((evB 3152 3166).dirty ++ Serial.writable).all (covered [] [] (evB 3152 3166) (evJ 3064)) = true := by
  decide +kernel

/-- `wB3152`'s call of `drop`, back at `3166` (state `S1`), and its dirty ranges. -/
theorem wB3152_1_3166 :
    callOk2 [] [] [] (evB 3152 3166) (evJ 3166) 14
        wB3152.S1 Serial.writable
        [(0, 536, 640)] [] = true ∧
      ((evB 3152 3166).dirty ++ Serial.writable ++ [(0, 536, 640)]).all
        (covered [] (exOf [] []) (evB 3152 3166) (evJ 3166)) = true := by
  decide +kernel

/-- `wB3152`'s state `S0` (to `3064`): registers and writes. -/
theorem wB3152_f0 :
    wB3152.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wB3152.S0.reg .rbx = some (.reg .rbx) ∧
    wB3152.S0.reg .r12 = some (.reg .r12) ∧
    wB3152.S0.reg .r13 = some (.reg .r13) ∧
    wB3152.S0.reg .r14 = some (.reg .r14) ∧
    wB3152.S0.mem = [] ∧
    writesWithin wB3152.S0 scrLim = true := by
  decide +kernel

/-- `wB3152`'s state `S1` (to `3166`): registers and writes. -/
theorem wB3152_f1 :
    wB3152.S1.reg .rax = some (.load 0 1128 8) ∧
    wB3152.S1.reg .rbx = some (.load 0 1032 8) ∧
    wB3152.S1.reg .rdi = some (.ptr 0 (536)) ∧
    wB3152.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wB3152.S1.reg .r12 = some (.reg .r12) ∧
    wB3152.S1.reg .r13 = some (.reg .r13) ∧
    wB3152.S1.reg .r14 = some (.reg .r14) ∧
    wB3152.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 560, 8, (.load 0 1056 8)⟩, ⟨0, 552, 8, (.load 0 1048 8)⟩, ⟨0, 544, 8,
      (.load 0 1040 8)⟩, ⟨0, 536, 8, (.load 0 1032 8)⟩, ⟨0, 592, 8, (.load 0 1088 8)⟩, ⟨0, 584, 8, (.load 0 1080
      8)⟩, ⟨0, 576, 8, (.load 0 1072 8)⟩, ⟨0, 568, 8, (.load 0 1064 8)⟩, ⟨0, 624, 8, (.load 0 1120 8)⟩, ⟨0, 616, 8,
      (.load 0 1112 8)⟩, ⟨0, 608, 8, (.load 0 1104 8)⟩, ⟨0, 600, 8, (.load 0 1096 8)⟩, ⟨0, 632, 8, (.load 0 1128
      8)⟩] ∧
    writesWithin wB3152.S1 scrLim = true := by
  decide +kernel

/-- `wB4364`'s edge to `4370` (state `S0`), and its dirty ranges. -/
theorem wB4364_0_4370 :
    edgeOk2 [] (evB 4364 4370) (evB 4370 4339) 14 wB4364.S0
        Serial.writable = true ∧
      ((evB 4364 4370).dirty ++ Serial.writable).all (covered [] [] (evB 4364 4370) (evB 4370 4339)) = true := by
  decide +kernel

/-- `wB4364`'s call of `free`, back at `4370` (state `S1`), and its dirty ranges. -/
theorem wB4364_1_4370 :
    callOk2 [] [] [] (evB 4364 4370) (evB 4370 4339) 14
        wB4364.S1 Serial.writable
        [] [] = true ∧
      ((evB 4364 4370).dirty ++ Serial.writable ++ []).all
        (covered [] (exOf [] []) (evB 4364 4370) (evB 4370 4339)) = true := by
  decide +kernel

/-- `wB4364`'s state `S0` (to `4370`): registers and writes. -/
theorem wB4364_f0 :
    wB4364.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wB4364.S0.reg .rbx = some (.reg .rbx) ∧
    wB4364.S0.reg .r12 = some (.reg .r12) ∧
    wB4364.S0.reg .r13 = some (.reg .r13) ∧
    wB4364.S0.reg .r14 = some (.reg .r14) ∧
    wB4364.S0.mem = [] ∧
    writesWithin wB4364.S0 scrLim = true := by
  decide +kernel

/-- `wB4364`'s state `S1` (to `4370`): registers and writes. -/
theorem wB4364_f1 :
    wB4364.S1.reg .rdi = some (.load 0 504 8) ∧
    wB4364.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wB4364.S1.reg .rbx = some (.reg .rbx) ∧
    wB4364.S1.reg .r12 = some (.reg .r12) ∧
    wB4364.S1.reg .r13 = some (.reg .r13) ∧
    wB4364.S1.reg .r14 = some (.reg .r14) ∧
    wB4364.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB4364.S1 scrLim = true := by
  decide +kernel

/-- `wB4370`'s edge to `4339` (state `S0`), and its dirty ranges. -/
theorem wB4370_0_4339 :
    edgeOk2 [] (evB 4370 4339) cFailA 14 wB4370.S0
        Serial.writable = true ∧
      ((evB 4370 4339).dirty ++ Serial.writable).all (covered [] [] (evB 4370 4339) cFailA) = true := by
  decide +kernel

/-- `wB4370`'s edge to `4339` (state `S1`), and its dirty ranges. -/
theorem wB4370_1_4339 :
    edgeOk2 [] (evB 4370 4339) cFailA 14 wB4370.S1
        Serial.writable = true ∧
      ((evB 4370 4339).dirty ++ Serial.writable).all (covered [] [] (evB 4370 4339) cFailA) = true := by
  decide +kernel

/-- `wB4370`'s call of `free`, back at `4339` (state `S2`), and its dirty ranges. -/
theorem wB4370_2_4339 :
    callOk2 [] [] [] (evB 4370 4339) cFailA 14
        wB4370.S2 Serial.writable
        [] [] = true ∧
      ((evB 4370 4339).dirty ++ Serial.writable ++ []).all
        (covered [] (exOf [] []) (evB 4370 4339) cFailA) = true := by
  decide +kernel

/-- `wB4370`'s state `S0` (to `4339`): registers and writes. -/
theorem wB4370_f0 :
    wB4370.S0.reg .rsp = some (.ptr 0 (8)) ∧
    wB4370.S0.reg .rbx = some (.reg .rbx) ∧
    wB4370.S0.reg .r12 = some (.reg .r12) ∧
    wB4370.S0.reg .r13 = some (.reg .r13) ∧
    wB4370.S0.reg .r14 = some (.reg .r14) ∧
    wB4370.S0.mem = [] ∧
    writesWithin wB4370.S0 scrLim = true := by
  decide +kernel

/-- `wB4370`'s state `S1` (to `4339`): registers and writes. -/
theorem wB4370_f1 :
    wB4370.S1.reg .rsp = some (.ptr 0 (8)) ∧
    wB4370.S1.reg .rbx = some (.reg .rbx) ∧
    wB4370.S1.reg .r12 = some (.reg .r12) ∧
    wB4370.S1.reg .r13 = some (.reg .r13) ∧
    wB4370.S1.reg .r14 = some (.reg .r14) ∧
    wB4370.S1.mem = [] ∧
    writesWithin wB4370.S1 scrLim = true := by
  decide +kernel

/-- `wB4370`'s state `S2` (to `4339`): registers and writes. -/
theorem wB4370_f2 :
    wB4370.S2.reg .rdi = some (.load 0 512 8) ∧
    wB4370.S2.reg .rsp = some (.ptr 0 (0)) ∧
    wB4370.S2.reg .rbx = some (.reg .rbx) ∧
    wB4370.S2.reg .r12 = some (.reg .r12) ∧
    wB4370.S2.reg .r13 = some (.reg .r13) ∧
    wB4370.S2.reg .r14 = some (.reg .r14) ∧
    wB4370.S2.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    writesWithin wB4370.S2 scrLim = true := by
  decide +kernel

/-- `wB4781`'s call of `drop`, back at `4794` (state `S0`), and its dirty ranges. -/
theorem wB4781_0_4794 :
    callOk2 [] [] [] (evB 4781 4794) (evJ 4794) 14
        wB4781.S0 Serial.writable
        [(0, 536, 640)] [] = true ∧
      ((evB 4781 4794).dirty ++ Serial.writable ++ [(0, 536, 640)]).all
        (covered [] (exOf [] []) (evB 4781 4794) (evJ 4794)) = true := by
  decide +kernel

/-- `wB4781`'s state `S0` (to `4794`): registers and writes. -/
theorem wB4781_f0 :
    wB4781.S0.reg .rdx = some (.ptr 0 (545)) ∧
    wB4781.S0.reg .rdi = some (.ptr 0 (536)) ∧
    wB4781.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wB4781.S0.reg .rbx = some (.reg .rbx) ∧
    wB4781.S0.reg .r12 = some (.reg .r12) ∧
    wB4781.S0.reg .r13 = some (.reg .r13) ∧
    wB4781.S0.reg .r14 = some (.reg .r14) ∧
    wB4781.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 544, 1, (.un .trunc .W8 (.reg .rax))⟩, ⟨0, 536, 8, (.reg .rcx)⟩, ⟨0,
      569, 8, (.load 0 832 8)⟩, ⟨0, 561, 8, (.load 0 824 8)⟩, ⟨0, 553, 8, (.load 0 816 8)⟩, ⟨0, 545, 8, (.load 0 808
      8)⟩, ⟨0, 601, 8, (.load 0 864 8)⟩, ⟨0, 593, 8, (.load 0 856 8)⟩, ⟨0, 585, 8, (.load 0 848 8)⟩, ⟨0, 577, 8,
      (.load 0 840 8)⟩, ⟨0, 632, 8, (.load 0 895 8)⟩, ⟨0, 624, 8, (.load 0 887 8)⟩, ⟨0, 616, 8, (.load 0 879 8)⟩,
      ⟨0, 608, 8, (.load 0 871 8)⟩] ∧
    writesWithin wB4781.S0 scrLim = true := by
  decide +kernel

/-- The loop's head's leaves write nothing and leave R13 at the next event's byte `8`, R14 as it is. -/
theorem wJ3064_regs : wJ3064.S0.mem = [] ∧
    wJ3064.S0.reg .r13 = some (.bin .add .W64 (.lit 32) (.reg .r13)) ∧ wJ3064.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- The start's leaves write nothing; the second sets R13 and R14 from the `Vec`'s words. -/
theorem wEvents0_regs : wEvents0.S0.mem = [] ∧ wEvents0.S1.mem = [] ∧
    wEvents0.S1.reg .r13 = some (.bin .add .W64 (.lit 8) (.load 13 296 8)) ∧
    wEvents0.S1.reg .r14 = some (.bin .add .W64 (.load 13 296 8) (.bin .shl .W64 (.load 13 304 8) (.lit 5))) := by
  decide +kernel

/-! ## Registers a page's or a cell's step keeps for the next -/

/-- `used` and the pages' count stay in RAX and RSI across the first cell's page. -/
theorem wPg3246_k : wPg3246.S0.reg .rax = some (.reg .rax) ∧ wPg3246.S0.reg .rsi = some (.reg .rsi) := by decide +kernel

/-- `used` and the pages' count stay in RAX and RSI across the second cell's page. -/
theorem wPg3311_k : wPg3311.S0.reg .rax = some (.reg .rax) ∧ wPg3311.S0.reg .rsi = some (.reg .rsi) := by decide +kernel

/-- `used`, the pages' count and the page table stay in RAX, RSI and R8 across the first cell's page (one cell held). -/
theorem wPg3209_k : wPg3209.S0.reg .rax = some (.reg .rax) ∧ wPg3209.S0.reg .rsi = some (.reg .rsi) ∧
    wPg3209.S0.reg .r8 = some (.reg .r8) := by decide +kernel

/-- The first cell stays at `RCX + RDX`, the page table in R8, to the second cell's page. -/
theorem wCl3211_k : wCl3211.S3.reg .rcx = some (.reg .rcx) ∧ wCl3211.S3.reg .rdx = some (.reg .rdx) ∧
    wCl3211.S3.reg .r8 = some (.reg .r8) := by decide +kernel

/-- The first cell stays at `RCX + RDX` across the second one's page. -/
theorem wPg3220_k : wPg3220.S0.reg .rcx = some (.reg .rcx) ∧ wPg3220.S0.reg .rdx = some (.reg .rdx) := by decide +kernel

/-- The step's result stays in RAX to the join's branch. -/
theorem wJ3383_k : wJ3383.S0.reg .rax = some (.reg .rax) := by decide +kernel

/-- `used` stays in RAX from the first cell to the second one's page. -/
theorem wCl3248_k : wCl3248.S2.reg .rax = some (.reg .rax) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
