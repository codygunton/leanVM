module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Edge
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms
import ProverAsm.Heavy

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

Each leaf at a cut of the second half is checked against the cut's template
with its ghosts `σ` (the new windows' bases as the leaf leaves them; the regions past the target's first `p` new at
the edge), its writes within the writable regions and the windows it writes (`lim`). A leaf
whose window writes are not covered by the target's dirty ranges writes outer memory
(`At2.next_out`). -/

@[expose] public section

/-- **`wCounts0`'s edges.** -/
theorem wCounts0_edges :
    edgeOk2 [] cCounts0 (evJ 3551) 14 wCounts0.S0 Serial.writable = true ∧
    edgeOk2 [] cCounts0 (evJ 3496) 14 wCounts0.S1 Serial.writable = true := by
  heavy_decide

/-- `wCounts0`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCounts0_cov :
    (cCounts0.dirty ++ Serial.writable).all (covered [] [] cCounts0 (evJ 3551)) = true ∧
    (cCounts0.dirty ++ Serial.writable).all (covered [] [] cCounts0 (evJ 3496)) = true := by
  heavy_decide

/-- Three times `-tzcnt x`, times 16: the bucket's offset `RAX` from the mask `x`. -/
def off48S (x : Sym) : Sym :=
  .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 x))
    (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 x)) (.lit 2))) (.lit 4)

/-- `R12` after `wCountGroup`: the group after the next. -/
def grpNextS : Sym := .bin .add .W64 (.lit 16) (.reg .r12)

/-- `R15` after `wCountGroup`: the next group's buckets' end. -/
def grpEndS : Sym := .bin .add .W64 (.lit 18446744073709550848) (.reg .r15)

/-- The ghosts of `wCountGroup`'s leaf at `3511` (`cCountBucket`). -/
def wCountGroup_σ1 : List (Nat × Sym) :=
  [(46, .bin .sub .W64 (.bin .add .W64 grpEndS (off48S (SegRun.Worker.mergeGrpS 14))) (.lit 48))]

/-- **`wCountGroup`'s edges.** -/
theorem wCountGroup_edges :
    edgeOk2 [(46, grpNextS)] cCountGroup cCountGroup 14 wCountGroup.S0 Serial.writable = true ∧
    edgeOk2 wCountGroup_σ1 cCountGroup cCountBucket 14 wCountGroup.S1 Serial.writable = true := by
  heavy_decide

/-- `wCountGroup`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCountGroup_cov :
    (cCountGroup.dirty ++ Serial.writable).all (covered [(46, grpNextS)] [] cCountGroup
        cCountGroup) = true ∧
    (cCountGroup.dirty ++ Serial.writable).all (covered wCountGroup_σ1 [] cCountGroup cCountBucket)
        = true := by
  heavy_decide

/-- **`wCountBucket`'s edges.** -/
theorem wCountBucket_edges :
    edgeOk2 [] cCountBucket (evJ 3551) 14 wCountBucket.S0 Serial.writable = true ∧
    edgeOk2 [] cCountBucket (evJ 3496) 14 wCountBucket.S0 Serial.writable = true ∧
    callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] cCountBucket (evJ 3550) 14
        wCountBucket.S1 Serial.writable [(3, 0, 768)] [] = true ∧
    edgeOk2 [] cCountBucket (evJ 3526) 14 wCountBucket.S2 Serial.writable = true ∧
    edgeOk2 [] cCountBucket (evJ 3551) 14 wCountBucket.S3 Serial.writable = true ∧
    edgeOk2 [] cCountBucket (evJ 3496) 14 wCountBucket.S3 Serial.writable = true := by
  heavy_decide

/-- `wCountBucket`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCountBucket_cov :
    (cCountBucket.dirty ++ Serial.writable).all (covered [] [] cCountBucket (evJ 3551)) = true ∧
    (cCountBucket.dirty ++ Serial.writable).all (covered [] [] cCountBucket (evJ 3496)) = true ∧
    (cCountBucket.dirty ++ Serial.writable).all (covered [] [] cCountBucket (evJ 3526)) = true ∧
    (cCountBucket.dirty ++ Serial.writable ++ [(3, 0, 768)]).all
      (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) cCountBucket (evJ 3550)) = true := by
  heavy_decide

/-- The ghosts of `wCountPg`'s leaf at `3539` (`cCountCell`): the page's pointer and the cell's offset. -/
def wCountPg_σ : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.reg .rax) (.lit 5)))]

/-- **`wCountPg`'s edges.** -/
theorem wCountPg_edges :
    edgeOk2 wCountPg_σ cCountPg cCountCell 14 wCountPg.S0
        Serial.writable = true := by
  heavy_decide

/-- `wCountPg`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCountPg_cov :
    (cCountPg.dirty ++ Serial.writable).all (covered wCountPg_σ [] cCountPg cCountCell) = true := by
  heavy_decide

/-- `wCountCell`'s dirty ranges, its writes but the cell's, lie in its targets' dirty ranges. -/
theorem wCountCell_cov :
    (cCountCell.dirty ++ Serial.writable).all (covered [] [] cCountCell (evJ 3551)) = true ∧
    (cCountCell.dirty ++ Serial.writable).all (covered [] [] cCountCell (evJ 3496)) = true := by
  heavy_decide

/-- **`wCountCell`'s edges.** -/
theorem wCountCell_edges :
    edgeOk2 [] cCountCell (evJ 3551) 14 wCountCell.S0 (Serial.writable ++ [(14, 0, 32)]) = true ∧
    edgeOk2 [] cCountCell (evJ 3496) 14 wCountCell.S0 (Serial.writable ++ [(14, 0, 32)]) = true := by
  heavy_decide

/-- **The scan's leaves' registers**: `R14` the items left, `RBP` the group's mask, `R15` its buckets' end, `R12` the
next group. -/
theorem wCounts0_regs :
    wCounts0.S0.mem = [] ∧ wCounts0.S1.mem = [] ∧ wCounts0.S1.reg .r14 = some (.load 13 432 8) ∧
      wCounts0.S1.reg .rbp = some (SegRun.Worker.notGrpS 14) ∧ wCounts0.S1.reg .r15 = some (.var 54) ∧
      wCounts0.S1.reg .r12 = some (.bin .add .W64 (.var 54) (.lit 16)) := by
  heavy_decide

theorem wTJ3496_regs :
    (wTJ3496.S0.mem = [] ∧ wTJ3496.S0.reg .rax = some (off48S (.reg .rbp)) ∧
      wTJ3496.S0.reg .r14 = some (.reg .r14) ∧ wTJ3496.S0.reg .rbp = some (.reg .rbp) ∧
      wTJ3496.S0.reg .r15 = some (.reg .r15) ∧ wTJ3496.S0.reg .r12 = some (.reg .r12)) ∧
    wTJ3496.S1.mem = [] ∧ wTJ3496.S1.reg .r14 = some (.reg .r14) ∧ wTJ3496.S1.reg .rbp = some (.reg .rbp) ∧
      wTJ3496.S1.reg .r15 = some (.reg .r15) ∧ wTJ3496.S1.reg .r12 = some (.reg .r12) := by
  heavy_decide

theorem wCountGroup_regs :
    (wCountGroup.S0.mem = [] ∧ wCountGroup.S0.reg .r14 = some (.reg .r14) ∧
      wCountGroup.S0.reg .rbp = some (SegRun.Worker.mergeGrpS 14) ∧ wCountGroup.S0.reg .r15 = some grpEndS ∧
      wCountGroup.S0.reg .r12 = some grpNextS) ∧
    wCountGroup.S1.mem = [] ∧ wCountGroup.S1.reg .rax = some (off48S (SegRun.Worker.mergeGrpS 14)) ∧
      wCountGroup.S1.reg .r14 = some (.reg .r14) ∧
      wCountGroup.S1.reg .rbp = some (SegRun.Worker.mergeGrpS 14) ∧ wCountGroup.S1.reg .r15 = some grpEndS ∧
      wCountGroup.S1.reg .r12 = some grpNextS := by
  heavy_decide

/-- The registers after an item: one less left, the mask's lowest bit cleared. -/
def itemKept (S : SState) : Bool :=
  S.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    S.reg .rbp == some (.bin .and .W32 (.reg .rbp) (.bin .sub .W32 (.reg .rbp) (.lit 1))) &&
    S.reg .r15 == some (.reg .r15) && S.reg .r12 == some (.reg .r12)

/-- The scan's registers kept. -/
def scanKept (S : SState) : Bool :=
  S.reg .r14 == some (.reg .r14) && S.reg .rbp == some (.reg .rbp) && S.reg .r15 == some (.reg .r15) &&
    S.reg .r12 == some (.reg .r12)

theorem wCountBucket_regs :
    (itemKept wCountBucket.S0 = true ∧ itemKept wCountBucket.S3 = true) ∧
    (scanKept wCountBucket.S1 = true ∧ wCountBucket.S1.reg .rbx = some (.load 14 0 4) ∧
      wCountBucket.S1.reg .r13 = some (.load 14 44 4) ∧ wCountBucket.S1.reg .rsp = some (.ptr 0 0) ∧
      wCountBucket.S1.reg .rdi = some (.ptr 3 0) ∧ wCountBucket.S1.reg .rsi = some (.load 14 0 4)) ∧
    scanKept wCountBucket.S2 = true ∧ wCountBucket.S2.reg .rbx = some (.load 14 0 4) ∧
      wCountBucket.S2.reg .r13 = some (.load 14 44 4) := by
  heavy_decide

/-- **The bucket's leaves write the frame's word `88`** (the cell's count), and the call's its return address. -/
theorem wCountBucket_within :
    (∀ S ∈ [wCountBucket.S0, wCountBucket.S1, wCountBucket.S2, wCountBucket.S3],
      writesWithin S [(0, 0, 8), (0, 96, 100)] = true) ∧
    (∀ x < 4, findWrite 0 (96 + x) wCountBucket.S1.mem = some (.load 14 32 4, x)) ∧
    ∀ x < 4, findWrite 0 (96 + x) wCountBucket.S2.mem = some (.load 14 32 4, x) := by
  heavy_decide

theorem wTJ3550_regs : wTJ3550.S0.mem = [] ∧ scanKept wTJ3550.S0 = true ∧
    wTJ3550.S0.reg .rbx = some (.reg .rbx) ∧ wTJ3550.S0.reg .r13 = some (.reg .r13) := by
  heavy_decide

theorem wTJ3526_regs : wTJ3526.S1.mem = [] ∧ scanKept wTJ3526.S1 = true ∧
    wTJ3526.S1.reg .r13 = some (.reg .r13) ∧ wTJ3526.S1.reg .rax = some (.un (.zext .W16) .W32 (.reg .rbx)) ∧
    wTJ3526.S1.reg .rcx = some (.var 65) ∧ wTJ3526.S1.reg .rdx = some (.ptr 3 0) ∧
    wTJ3526.S1.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) := by
  heavy_decide

theorem wCountPg_regs : wCountPg.S0.mem = [] ∧ scanKept wCountPg.S0 = true ∧
    wCountPg.S0.reg .r13 = some (.bin .add .W32 (.load 0 96 4) (.reg .r13)) ∧
    wCountPg.S0.reg .rax = some (.bin .shl .W32 (.reg .rax) (.lit 5)) ∧
    wCountPg.S0.reg .rcx = some (.load 14 0 8) ∧ wCountPg.S0.reg .rdx = some (.reg .rdx) := by
  heavy_decide

/-- `R13`, the new count, or the counts' maximum if that is greater. -/
def maxCountS : Sym :=
  .un .trunc .W32 (.ite (.or (.cmp .ult .W32 (.reg .r13) (.load 3 760 4)) (.cmp .eq .W32 (.reg .r13) (.load 3 760 4)))
    (.load 3 760 4) (.un .trunc .W32 (.reg .r13)))

/-- **The cell's leaf** writes the cell's count (`R13`) and the counts' maximum. -/
theorem wCountCell_store : itemKept wCountCell.S0 = true ∧
    writesWithin wCountCell.S0 [(14, 24, 28), (3, 760, 764)] = true ∧
    (∀ x < 4, findWrite 14 (24 + x) wCountCell.S0.mem = some (.un .trunc .W32 (.reg .r13), x)) ∧
    ∀ x < 4, findWrite 3 (760 + x) wCountCell.S0.mem = some (maxCountS, x) := by
  heavy_decide

/-- The ghosts of `wCurs4`'s leaf at `3584` (`cCurs4`). -/
def wCurs4_σ0 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.lit 160) (.reg .rdi)),
   (47, .bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.reg .rsi)) (.lit 8)))]

/-- The ghosts of `wCurs4`'s leaf at `3607` (`cCurs1`). -/
def wCurs4_σ2 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.lit 32) (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
      (.bin .add .W64 (.bin .add .W64 (.lit 4) (.reg .rsi))
        (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.reg .rsi)) (.lit 4))) (.lit 8)))),
   (47, .bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.reg .rsi)) (.lit 8)))]

/-- **`wCurs4`'s edges.** -/
theorem wCurs4_edges :
    edgeOk2 wCurs4_σ0 cCurs4 cCurs4 14 wCurs4.S0 (Serial.writable ++ [(14, 0, 128)]) = true ∧
    edgeOk2 [] cCurs4 (evJ 3614) 14 wCurs4.S1 (Serial.writable ++ [(14, 0, 128)]) = true ∧
    edgeOk2 wCurs4_σ2 cCurs4 cCurs1 14 wCurs4.S2 (Serial.writable ++ [(14, 0, 128)]) = true := by
  heavy_decide

/-- The ghosts of `wCurs1`'s leaf at `3607` (`cCurs1`). -/
def wCurs1_σ0 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.lit 40) (.reg .rcx)),
   (47, .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.lit 8)))]

/-- **`wCurs1`'s edges.** -/
theorem wCurs1_edges :
    edgeOk2 wCurs1_σ0 cCurs1 cCurs1 14 wCurs1.S0 (Serial.writable ++ [(14, 0, 8)]) = true ∧
    edgeOk2 [] cCurs1 (evJ 3614) 14 wCurs1.S0 (Serial.writable ++ [(14, 0, 8)]) = true := by
  heavy_decide

/-- The ghosts of `wTJ3496`'s leaf at `3511` (`cCountBucket`). -/
def wTJ3496_σ0 : List (Nat × Sym) :=
  [(46, .bin .sub .W64 (.bin .add .W64 (.reg .r15) (off48S (.reg .rbp))) (.lit 48))]

/-- **`wTJ3496`'s edges.** -/
theorem wTJ3496_edges :
    edgeOk2 wTJ3496_σ0 (evJ 3496) cCountBucket 14 wTJ3496.S0 Serial.writable = true ∧
    edgeOk2 [(46, .reg .r12)] (evJ 3496) cCountGroup 14 wTJ3496.S1 Serial.writable = true := by
  heavy_decide

/-- `wTJ3496`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3496_cov :
    ((evJ 3496).dirty ++ Serial.writable).all (covered wTJ3496_σ0 [] (evJ 3496) cCountBucket) =
        true ∧
    ((evJ 3496).dirty ++ Serial.writable).all (covered [(46, .reg .r12)] [] (evJ 3496) cCountGroup)
        = true := by
  heavy_decide

/-- The ghosts of `wTJ3526`'s leaf at `3536` (`cCountPg`). -/
def wTJ3526_σ1 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.var 65)
      (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.lit 8)))]

/-- **`wTJ3526`'s edges.** -/
theorem wTJ3526_edges :
    edgeOk2 wTJ3526_σ1 (evJ 3526) cCountPg 14 wTJ3526.S1 Serial.writable = true := by
  heavy_decide

/-- `wTJ3526`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3526_cov :
    ((evJ 3526).dirty ++ Serial.writable).all (covered wTJ3526_σ1 [] (evJ 3526) cCountPg) = true := by
  heavy_decide

/-- **`wTJ3550`'s edges.** -/
theorem wTJ3550_edges :
    edgeOk2 [] (evJ 3550) (evJ 3526) 14 wTJ3550.S0 Serial.writable = true := by
  heavy_decide

/-- `wTJ3550`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3550_cov :
    ((evJ 3550).dirty ++ Serial.writable).all (covered [] [] (evJ 3550) (evJ 3526)) = true := by
  heavy_decide

/-- The ghosts of `wTJ3551`'s leaf at `3584` (`cCurs4`). -/
def wTJ3551_σ1 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.load 4 8 8) (.lit 32)), (47, .load 0 136 8)]

/-- The ghosts of `wTJ3551`'s leaf at `3607` (`cCurs1`). -/
def wTJ3551_σ2 : List (Nat × Sym) :=
  [(46, .bin .add .W64 (.lit 32) (.load 4 8 8)), (47, .load 0 136 8)]

/-- **`wTJ3551`'s edges.** -/
theorem wTJ3551_edges :
    edgeOk2 [] (evJ 3551) (evJ 3614) 14 wTJ3551.S0 Serial.writable = true ∧
    edgeOk2 wTJ3551_σ1 (evJ 3551) cCurs4 14 wTJ3551.S1 Serial.writable = true ∧
    edgeOk2 wTJ3551_σ2 (evJ 3551) cCurs1 14 wTJ3551.S2 Serial.writable = true := by
  heavy_decide

/-- `wTJ3551`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3551_cov :
    ((evJ 3551).dirty ++ Serial.writable).all (covered [] [] (evJ 3551) (evJ 3614)) = true ∧
    ((evJ 3551).dirty ++ Serial.writable).all (covered wTJ3551_σ1 [] (evJ 3551) cCurs4) = true ∧
    ((evJ 3551).dirty ++ Serial.writable).all (covered wTJ3551_σ2 [] (evJ 3551) cCurs1) = true := by
  heavy_decide

/-- **`wTJ3614`'s edges.** -/
theorem wTJ3614_edges :
    edgeOk2 [] (evJ 3614) (evJ 3620) 14 wTJ3614.S0 Serial.writable = true ∧
    callOk2 [] [] [] (evJ 3614) (evJ 3620) 14 wTJ3614.S1 Serial.writable [] [] = true := by
  heavy_decide

/-- `wTJ3614`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wTJ3614_cov :
    ((evJ 3614).dirty ++ Serial.writable).all (covered [] [] (evJ 3614) (evJ 3620)) = true := by
  heavy_decide

/-! ## The merge's end: its leaves -/

/-- The cursors moved: `end`'s count (the frame's word `224`) or the streams' if that is less. -/
def cntS : Sym :=
  .ite (.cmp .ult .W64 (.load 0 232 8) (.load 4 16 8)) (.load 0 232 8) (.load 4 16 8)

/-- The counts' maximum: the segment's (output `j`'s word `548`) or the `Mem`'s. -/
def endMaxS : Sym :=
  .un .trunc .W32 (.ite (.and (.not (.cmp .ult .W32 (.load 13 548 4) (.load 3 760 4)))
    (.not (.cmp .eq .W32 (.load 13 548 4) (.load 3 760 4)))) (.load 13 548 4) (.load 3 760 4))

/-- **`wTJ3551`'s leaves**: the maximum, the run's registers stored; a loop's registers. -/
theorem wTJ3551_leaf :
    (∀ T ∈ [wTJ3551.S0, wTJ3551.S1, wTJ3551.S2], T.reg .rsp = some (.ptr 0 8) ∧
      writesWithin T [(3, 760, 764), (4, 276, 284)] = true ∧
      (∀ x < 4, findWrite 3 (760 + x) T.mem = some (endMaxS, x)) ∧
      (∀ x < 4, findWrite 4 (276 + x) T.mem = some (.load 0 692 4, x)) ∧
      ∀ x < 4, findWrite 4 (280 + x) T.mem = some (.un .trunc .W32 (.load 0 952 8), x)) ∧
    (wTJ3551.S1.reg .rax = some (.bin .and .W32 (.un .trunc .W32 cntS) (.lit 3)) ∧
      wTJ3551.S1.reg .rcx = some (.load 4 8 8) ∧
      wTJ3551.S1.reg .rdx = some (.bin .and .W64 cntS (.lit 1152921504606846972)) ∧
      wTJ3551.S1.reg .rsi = some (.lit 0) ∧
      wTJ3551.S1.reg .rdi = some (.bin .add .W64 (.load 4 8 8) (.lit 32))) ∧
    wTJ3551.S2.reg .rax = some (.bin .and .W32 (.un .trunc .W32 cntS) (.lit 3)) ∧
      wTJ3551.S2.reg .rcx = some (.bin .add .W64 (.lit 32) (.load 4 8 8)) ∧
      wTJ3551.S2.reg .rdx = some (.load 0 136 8) ∧ wTJ3551.S2.reg .rsi = some (.lit 0) := by
  heavy_decide

/-- **`wCurs1`'s leaf.** -/
theorem wCurs1_leaf : wCurs1.S0.reg .rsp = some (.ptr 0 8) ∧
    wCurs1.S0.reg .rcx = some (.bin .add .W64 (.lit 40) (.reg .rcx)) ∧
    wCurs1.S0.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧ wCurs1.S0.reg .rdx = some (.reg .rdx) ∧
    wCurs1.S0.reg .rax = some (.reg .rax) ∧ writesWithin wCurs1.S0 [(14, 0, 8)] = true ∧
    ∀ x < 8, findWrite 14 (0 + x) wCurs1.S0.mem = some (.load 15 0 8, x) := by
  heavy_decide

theorem wCurs1_cov :
    (cCurs1.dirty ++ Serial.writable).all (covered wCurs1_σ0 [] cCurs1 cCurs1) = true := by
  heavy_decide

/-- **`wCurs4`'s leaves.** -/
theorem wCurs4_leaf :
    (∀ T ∈ [wCurs4.S0, wCurs4.S1, wCurs4.S2], T.reg .rsp = some (.ptr 0 8) ∧
      writesWithin T [(14, 0, 8), (14, 40, 48), (14, 80, 88), (14, 120, 128)] = true ∧
      ∀ j < 4, ∀ x < 8, findWrite 14 (40 * j + x) T.mem = some (.load 15 (8 * j) 8, x)) ∧
    (wCurs4.S0.reg .rcx = some (.reg .rcx) ∧ wCurs4.S0.reg .rdx = some (.reg .rdx) ∧
      wCurs4.S0.reg .rax = some (.reg .rax) ∧ wCurs4.S0.reg .rsi = some (.bin .add .W64 (.lit 4) (.reg .rsi)) ∧
      wCurs4.S0.reg .rdi = some (.bin .add .W64 (.lit 160) (.reg .rdi))) ∧
    wCurs4.S2.reg .rcx = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
      (.bin .add .W64 (.bin .add .W64 (.lit 4) (.reg .rsi))
        (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.reg .rsi)) (.lit 4))) (.lit 8)))) ∧
      wCurs4.S2.reg .rdx = some (.bin .add .W64 (.load 0 136 8) (.bin .mul .W64
        (.bin .add .W64 (.lit 4) (.reg .rsi)) (.lit 8))) ∧
      wCurs4.S2.reg .rsi = some (.lit 0) ∧ wCurs4.S2.reg .rax = some (.reg .rax) := by
  heavy_decide

theorem wCurs4_cov :
    (cCurs4.dirty ++ Serial.writable).all (covered wCurs4_σ0 [] cCurs4 cCurs4) = true ∧
    (cCurs4.dirty ++ Serial.writable).all (covered wCurs4_σ2 [] cCurs4 cCurs1) = true := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
