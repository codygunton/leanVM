module

public import Bridge.ProverAsm.Statement.Prove
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts

/-!
# `merge`'s head` in `segments::run` (x86-64): the walks from its cuts (`Merge.HeadCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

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

sym_walk wStop4967 := run code jumpTargets [] 4967 stopFr

sym_walk wStop5086 := run code jumpTargets [] 5086 stopFr

/-! ## The edges

Each leaf at a cut of the first half is checked against the cut's template with its ghosts `σ`
(written from `Edge.autoσ`; regions from `14` new at the edge), its writes within the writable
regions and the windows it writes (`lim`). -/

@[expose] public section

/-- **`wHead`'s edges.** -/
theorem wHead_edges :
    edgeOk2 [(50, .load 14 0 8)] cHead cSteps 14 wHead.S1 Serial.writable = true ∧
    callOk2 [(50, .load 14 0 8)] [(.rax, 70)] [] cHead cAllocA 14 wHead.S2 Serial.writable [] [] =
        true := by
  heavy_decide

/-- `wHead`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wHead_cov :
    (cHead.dirty ++ Serial.writable).all (covered [(50, .load 14 0 8)] [] cHead cSteps) = true := by
  heavy_decide

/-- The frame's words `wHead` writes (region 0): the return address's slot (`0`), `A`'s pointer
(`136`, the frame's `128`), `b` (`176`, the frame's `168`) and `j + 1` (`248`, the frame's
`240`). -/
def limH : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 136, 144), (0, 176, 184), (0, 248, 256)]

/-- **`wHead`'s leaves at `2317` and at the call write only `limH`.** -/
theorem wHead_within : writesWithin wHead.S1 limH = true ∧ writesWithin wHead.S2 limH = true := by
  heavy_decide

/-- **`wHead`'s call of `__rust_alloc`**: RSP `R - 8`, RDI the frame's word `312` (`8 nn`), RSI
`8`. -/
theorem wHead_callRegs :
    wHead.S2.reg .rsp = some (.ptr 0 0) ∧ wHead.S2.reg .rdi = some (.load 0 320 8) ∧
      wHead.S2.reg .rsi = some (.lit 8) := by
  heavy_decide

/-- **`wHead`'s call leaf writes `j + 1` at the frame's word `240`** (region `0`'s `248`): the load
there is `j1`'s eight bytes. -/
theorem wHead_load248 : loadSym wHead.S2.mem 0 248 8 = mkBytes j1 0 8 := by
  heavy_decide

/-- **`wHead`'s leaf at `2317` (`nn = 0`) writes `j + 1` at the frame's word `240`** too. -/
theorem wHead_load248_0 : loadSym wHead.S1.mem 0 248 8 = mkBytes j1 0 8 := by
  heavy_decide

/-- `wHead`'s dirty ranges lie in `cAllocA`'s, past the call (its result `70`). -/
theorem wHead_covA :
    (cHead.dirty ++ Serial.writable).all (covered [(50, .load 14 0 8)] [70] cHead cAllocA) = true := by
  heavy_decide

/-- **`4967`, `__rust_alloc`'s null result for `end`'s block**: one call,
`raw_vec::handle_error` with R14, the alignment. -/
theorem wStop4967_ok : ∃ lf l i, run code jumpTargets [] 4967 stopFr = some [lf] ∧
    lf.stop = .call l i ∧ l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ lf.S.reg .rdi = some (.reg .r14) :=
  ⟨_, _, _, wStop4967, rfl, rfl, by decide +kernel⟩

/-- `wAllocA`'s leaf at `4967`: R14 the alignment `8`. -/
theorem wAllocA_r14 : wAllocA.S0.reg .r14 = some (.lit 8) := by
  heavy_decide

/-- `wAllocA`'s leaf at `4967`: RSP `R`. -/
theorem wAllocA_rsp0 : wAllocA.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- The frame's word `wAllocA`'s leaves into the loops write: `A`'s pointer (`136`, the frame's
`128`). -/
def limA : List (Nat × Nat × Nat) := [(0, 136, 144)]

/-- **`wAllocA`'s leaves at `2275` and `2306` write only `limA`.** -/
theorem wAllocA_within : writesWithin wAllocA.S1 limA = true ∧ writesWithin wAllocA.S2 limA = true := by
  heavy_decide

/-- **`wAllocA`'s leaves into the loops store `A`** (ghost `70`) at the frame's word `128`. -/
theorem wAllocA_store :
    (∀ i < 8, findWrite 0 (136 + i) wAllocA.S1.mem = some (.var 70, i)) ∧
    (∀ i < 8, findWrite 0 (136 + i) wAllocA.S2.mem = some (.var 70, i)) := by
  heavy_decide

/-- The ghosts of `wAllocA`'s leaf at `2275` (`cVecA`). `A`'s window is from `A` itself (ghost `70`):
the ghosts are over `cAllocA`'s memory, where the frame's word `128` is not yet `A` (the leaf
stores it). -/
def wAllocA_σ1 : List (Nat × Sym) :=
  [(71, .lit 0),
   (46, .bin .add .W64 (.load 0 264 8) (.lit 0)),
   (47, .bin .add .W64 (.load 0 488 8) (.lit 0)),
   (48, .bin .add .W64 (.var 70) (.lit 0))]

/-- The ghosts of `wAllocA`'s leaf at `2306` (`cOneA`). -/
def wAllocA_σ2 : List (Nat × Sym) :=
  [(72, .lit 0),
   (46, .bin .add .W64 (.load 0 264 8) (.bin .mul .W64 (.lit 0) (.lit 8))),
   (47, .bin .add .W64 (.load 0 488 8) (.bin .mul .W64 (.lit 0) (.lit 8))),
   (48, .bin .add .W64 (.var 70) (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- **`wAllocA`'s edges.** -/
theorem wAllocA_edges :
    edgeOk2 wAllocA_σ1 cAllocA cVecA 14 wAllocA.S1 Serial.writable = true ∧
    edgeOk2 wAllocA_σ2 cAllocA cOneA 14 wAllocA.S2 Serial.writable = true := by
  heavy_decide

/-- `wAllocA`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wAllocA_cov :
    (cAllocA.dirty ++ Serial.writable).all (covered wAllocA_σ1 [] cAllocA cVecA) = true ∧
    (cAllocA.dirty ++ Serial.writable).all (covered wAllocA_σ2 [] cAllocA cOneA) = true := by
  heavy_decide

/-- The ghosts of `wVecA`'s leaf at `2275` (`cVecA`). -/
def wVecA_σ0 : List (Nat × Sym) :=
  [(71, .bin .add .W64 (.lit 64) (.var 71)),
   (46, .bin .add .W64 (.load 0 264 8) (.bin .add .W64 (.lit 64) (.var 71))),
   (47, .bin .add .W64 (.load 0 488 8) (.bin .add .W64 (.lit 64) (.var 71))),
   (48, .bin .add .W64 (.load 0 136 8) (.bin .add .W64 (.lit 64) (.var 71)))]

/-- The ghosts of `wVecA`'s leaf at `2306` (`cOneA`). -/
def wVecA_σ1 : List (Nat × Sym) :=
  [(72, .load 0 960 8),
   (46, .bin .add .W64 (.load 0 264 8) (.bin .mul .W64 (.load 0 960 8) (.lit 8))),
   (47, .bin .add .W64 (.load 0 488 8) (.bin .mul .W64 (.load 0 960 8) (.lit 8))),
   (48, .bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.load 0 960 8) (.lit 8)))]

/-- **`wVecA`'s edges.** -/
theorem wVecA_edges :
    edgeOk2 wVecA_σ0 cVecA cVecA 14 wVecA.S0 (Serial.writable ++ [(16, 0, 64)]) = true ∧
    edgeOk2 [] cVecA cSteps 14 wVecA.S1 (Serial.writable ++ [(16, 0, 64)]) = true ∧
    edgeOk2 wVecA_σ1 cVecA cOneA 14 wVecA.S1 (Serial.writable ++ [(16, 0, 64)]) = true := by
  heavy_decide

/-- **The copy loops' stores** into `A`'s window (region `16`): eight lanes (`laneA`) at each of
`wVecA`'s leaves, one entry (`oneA`) at `wOneA`'s; nothing else (`[(16, 0, 64)]`, `[(16, 0, 8)]`). -/
theorem loopA_stores :
    (∀ j < 8, ∀ i < 8, findWrite 16 (8 * j + i) wVecA.S0.mem = some (laneA (8 * j), i)) ∧
    (∀ j < 8, ∀ i < 8, findWrite 16 (8 * j + i) wVecA.S1.mem = some (laneA (8 * j), i)) ∧
    (∀ i < 8, findWrite 16 i wOneA.S0.mem = some (oneA, i)) ∧
    writesWithin wVecA.S0 [(16, 0, 64)] = true ∧ writesWithin wVecA.S1 [(16, 0, 64)] = true ∧
    writesWithin wOneA.S0 [(16, 0, 8)] = true := by
  heavy_decide

/-- The ghosts of `wOneA`'s leaf at `2306` (`cOneA`). -/
def wOneA_σ0 : List (Nat × Sym) :=
  [(72, .bin .add .W64 (.var 72) (.lit 1)),
   (46, .bin .add .W64 (.load 0 264 8) (.bin .mul .W64 (.bin .add .W64 (.var 72) (.lit 1)) (.lit 8))),
   (47, .bin .add .W64 (.load 0 488 8) (.bin .mul .W64 (.bin .add .W64 (.var 72) (.lit 1)) (.lit 8))),
   (48, .bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.bin .add .W64 (.var 72) (.lit 1)) (.lit 8)))]

/-- **`wOneA`'s edges.** -/
theorem wOneA_edges :
    edgeOk2 wOneA_σ0 cOneA cOneA 14 wOneA.S0 (Serial.writable ++ [(16, 0, 8)]) = true ∧
    edgeOk2 [] cOneA cSteps 14 wOneA.S0 (Serial.writable ++ [(16, 0, 8)]) = true := by
  heavy_decide

/-- **The copy loops' frame ranges lie in their targets' dirty ranges** (`wVecA`'s and `wOneA`'s
leaves; `A`'s window, region `16`, is outer memory, not a dirty range). -/
theorem loopA_cov :
    (cVecA.dirty ++ Serial.writable).all (covered wVecA_σ0 [] cVecA cVecA) = true ∧
    (cVecA.dirty ++ Serial.writable).all (covered [] [] cVecA cSteps) = true ∧
    (cVecA.dirty ++ Serial.writable).all (covered wVecA_σ1 [] cVecA cOneA) = true ∧
    (cOneA.dirty ++ Serial.writable).all (covered wOneA_σ0 [] cOneA cOneA) = true ∧
    (cOneA.dirty ++ Serial.writable).all (covered [] [] cOneA cSteps) = true := by
  heavy_decide

/-- **`wSteps`'s edges.** -/
theorem wSteps_edges :
    edgeOk2 [] cSteps cFailA 14 wSteps.S0 Serial.writable = true ∧
    edgeOk2 [(73, .lit 8)] cSteps cCmp 14 wSteps.S1 Serial.writable = true ∧
    callOk2 [] [(.rax, 73)] [] cSteps cAllocB 14 wSteps.S2 Serial.writable [] [] = true := by
  heavy_decide

/-- `wSteps`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wSteps_cov :
    (cSteps.dirty ++ Serial.writable).all (covered [] [] cSteps cFailA) = true ∧
    (cSteps.dirty ++ Serial.writable).all (covered [(73, .lit 8)] [] cSteps cCmp) = true := by
  heavy_decide

/-- `wSteps`'s dirty ranges lie in `cAllocB`'s, past the call (its result `73`). -/
theorem wSteps_covB :
    (cSteps.dirty ++ Serial.writable).all (covered [] [73] cSteps cAllocB) = true := by
  heavy_decide

/-- What `wSteps`'s leaves write: the return address's slot (`0`), the run's `fp` (`96`, the
frame's `88`, four bytes) and `run.steps` (the `Run`, region `4`, at `264`). -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 96, 100), (4, 264, 272)]

/-- **`wSteps`'s leaves write only `limS`.** -/
theorem wSteps_within : writesWithin wSteps.S0 limS = true ∧ writesWithin wSteps.S1 limS = true ∧
    writesWithin wSteps.S2 limS = true := by
  heavy_decide

/-- **`wSteps`'s call of `__rust_alloc`**: RSP `R - 8`, RDI `8 len` (`len` ghost `52`), RSI `8`. -/
theorem wSteps_callRegs :
    wSteps.S2.reg .rsp = some (.ptr 0 0) ∧
      wSteps.S2.reg .rdi = some (.bin .mul .W64 (.var 52) (.lit 8)) ∧
      wSteps.S2.reg .rsi = some (.lit 8) := by
  heavy_decide

/-- **`wSteps`'s leaves store `run.steps + r.steps`** at the `Run`'s word `264` (region `4`): the
load there is the sum's eight bytes (`Merge.stepsSum`: output `j`'s word `264` plus the `Run`'s). -/
theorem wSteps_store :
    loadSym wSteps.S0.mem 4 264 8 = mkBytes (.bin .add .W64 (.load 13 264 8) (.load 4 264 8)) 0 8 ∧
    loadSym wSteps.S1.mem 4 264 8 = mkBytes (.bin .add .W64 (.load 13 264 8) (.load 4 264 8)) 0 8 ∧
    loadSym wSteps.S2.mem 4 264 8 = mkBytes (.bin .add .W64 (.load 13 264 8) (.load 4 264 8)) 0 8 := by
  heavy_decide

/-- **`5086`, `__rust_alloc`'s null result for `start_of(r)`'s block**: one call, as
`4967`'s. -/
theorem wStop5086_ok : ∃ lf l i, run code jumpTargets [] 5086 stopFr = some [lf] ∧
    lf.stop = .call l i ∧ l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ lf.S.reg .rdi = some (.lit 8) :=
  ⟨_, _, _, wStop5086, rfl, rfl, by decide +kernel⟩

/-- `wAllocB`'s leaf at `5086`: RSP `R`. -/
theorem wAllocB_rsp0 : wAllocB.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **`wAllocB`'s leaves into the loops write nothing.** -/
theorem wAllocB_within : writesWithin wAllocB.S1 [] = true ∧ writesWithin wAllocB.S2 [] = true ∧
    writesWithin wAllocB.S3 [] = true := by
  heavy_decide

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
    edgeOk2 wAllocB_σ1 cAllocB cVecB16 14 wAllocB.S1 Serial.writable = true ∧
    edgeOk2 wAllocB_σ2 cAllocB cVecB4 14 wAllocB.S2 Serial.writable = true ∧
    edgeOk2 wAllocB_σ3 cAllocB cOneB 14 wAllocB.S3 Serial.writable = true := by
  heavy_decide

/-- `wAllocB`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wAllocB_cov :
    (cAllocB.dirty ++ Serial.writable).all (covered wAllocB_σ1 [] cAllocB cVecB16) = true ∧
    (cAllocB.dirty ++ Serial.writable).all (covered wAllocB_σ2 [] cAllocB cVecB4) = true ∧
    (cAllocB.dirty ++ Serial.writable).all (covered wAllocB_σ3 [] cAllocB cOneB) = true := by
  heavy_decide

/-- The ghosts of `wVecB16`'s leaf at `2363` (`cVecB16`). -/
def wVecB16_σ0 : List (Nat × Sym) :=
  [(74, .bin .add .W64 (.lit 16) (.var 74)),
   (75, .bin .add .W64 (.lit 640) (.var 75)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 640) (.var 75)) (.lit 632)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .add .W64 (.lit 16) (.var 74)) (.lit 8)))]

/-- The ghosts of `wVecB16`'s leaf at `2430` (`cOneB`). -/
def wVecB16_σ1 : List (Nat × Sym) :=
  [(74, .var 76),
   (75, .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.var 76) (.lit 8)))]

/-- The ghosts of `wVecB16`'s leaf at `2413` (`cVecB4`). -/
def wVecB16_σ2 : List (Nat × Sym) :=
  [(74, .var 76),
   (75, .bin .add .W64 (.lit 152) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))),
   (76, .bin .sub .W64 (.var 52) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)) (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 52)) (.lit 3)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 152) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))) (.lit 152)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.var 76) (.lit 8)))]

/-- **`wVecB16`'s edges.** -/
theorem wVecB16_edges :
    edgeOk2 wVecB16_σ0 cVecB16 cVecB16 14 wVecB16.S0 (Serial.writable ++ [(15, 0, 128)]) = true ∧
    edgeOk2 wVecB16_σ1 cVecB16 cOneB 14 wVecB16.S1 (Serial.writable ++ [(15, 0, 128)]) = true ∧
    edgeOk2 wVecB16_σ2 cVecB16 cVecB4 14 wVecB16.S2 (Serial.writable ++ [(15, 0, 128)]) = true := by
  heavy_decide

/-- The ghosts of `wVecB4`'s leaf at `2413` (`cVecB4`). -/
def wVecB4_σ0 : List (Nat × Sym) :=
  [(74, .bin .add .W64 (.lit 4) (.var 74)),
   (75, .bin .add .W64 (.lit 160) (.var 75)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 160) (.var 75)) (.lit 152)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 74)) (.lit 8)))]

/-- The ghosts of `wVecB4`'s leaf at `2430` (`cOneB`). -/
def wVecB4_σ1 : List (Nat × Sym) :=
  [(74, .var 76),
   (75, .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 (.var 76) (.bin .mul .W64 (.var 76) (.lit 4))) (.lit 8)))) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.var 76) (.lit 8)))]

/-- **`wVecB4`'s edges.** -/
theorem wVecB4_edges :
    edgeOk2 wVecB4_σ0 cVecB4 cVecB4 14 wVecB4.S0 (Serial.writable ++ [(15, 0, 32)]) = true ∧
    edgeOk2 wVecB4_σ1 cVecB4 cOneB 14 wVecB4.S1 (Serial.writable ++ [(15, 0, 32)]) = true := by
  heavy_decide

/-- The ghosts of `wOneB`'s leaf at `2430` (`cOneB`). -/
def wOneB_σ0 : List (Nat × Sym) :=
  [(74, .bin .add .W64 (.var 74) (.lit 1)),
   (75, .bin .add .W64 (.lit 40) (.var 75)),
   (46, .bin .sub .W64 (.bin .add .W64 (.lit 40) (.var 75)) (.lit 32)),
   (47, .bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .add .W64 (.var 74) (.lit 1)) (.lit 8)))]

/-- **`wOneB`'s edges.** -/
theorem wOneB_edges :
    edgeOk2 wOneB_σ0 cOneB cOneB 14 wOneB.S0 (Serial.writable ++ [(15, 0, 8)]) = true ∧
    edgeOk2 [] cOneB cCmp 14 wOneB.S0 (Serial.writable ++ [(15, 0, 8)]) = true := by
  heavy_decide

/-- **`wCmp`'s edges.** -/
theorem wCmp_edges :
    edgeOk2 [] cCmp cFailB 14 wCmp.S0 Serial.writable = true ∧
    edgeOk2 [] cCmp cFailB 14 wCmp.S1 Serial.writable = true ∧
    edgeOk2 [] cCmp cFailB 14 wCmp.S2 Serial.writable = true ∧
    callOk2 [] [] [] cCmp cBcmp 14 wCmp.S3 Serial.writable [] [] = true := by
  heavy_decide

/-- `wCmp`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wCmp_cov :
    (cCmp.dirty ++ Serial.writable).all (covered [] [] cCmp cFailB) = true ∧
    (cCmp.dirty ++ Serial.writable).all (covered [] [] cCmp cFailB) = true ∧
    (cCmp.dirty ++ Serial.writable).all (covered [] [] cCmp cFailB) = true := by
  heavy_decide

/-- `wCmp`'s dirty ranges lie in `cBcmp`'s, past the call. -/
theorem wCmp_covB :
    (cCmp.dirty ++ Serial.writable).all (covered [] [] cCmp cBcmp) = true := by
  heavy_decide

/-- **`wBcmp`'s edges**: the seeds stage's window (`cSeeds0`) is not theirs, but `cSeedsIn`'s. -/
theorem wBcmp_edges :
    edgeOk2 [] cBcmp cFailB 14 wBcmp.S0 Serial.writable = true ∧
    edgeOk2 [] cBcmp cSeedsIn 14 wBcmp.S1 Serial.writable = true ∧
    callOk2 [] [] [] cBcmp cSeedsIn 14 wBcmp.S2 Serial.writable [] [] = true := by
  heavy_decide

/-- What `wCmp`'s leaves write: the return address's slot (`0`), the frame's words `684` (four
bytes, region `0`'s `692`) and `944` (region `0`'s `952`). -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 692, 696), (0, 952, 960)]

/-- **`wCmp`'s leaves write only `limC`.** -/
theorem wCmp_within : writesWithin wCmp.S0 limC = true ∧ writesWithin wCmp.S1 limC = true ∧
    writesWithin wCmp.S2 limC = true ∧ writesWithin wCmp.S3 limC = true := by
  heavy_decide

/-- **`wCmp`'s call leaf stores `start(b)`'s `fp` and `next_free`** at the frame's words `684` and `944`. -/
theorem wCmp_endStores :
    (∀ i < 4, findWrite 0 (692 + i) wCmp.S3.mem =
      some (.bin .add .W32 (.load 0 904 4) (.bin .mul .W32 (.load 0 708 4) b2), i)) ∧
    (∀ i < 4, findWrite 0 (952 + i) wCmp.S3.mem =
      some (.bin .add .W32 (.load 0 704 4) (.bin .mul .W32 b2 (.load 0 700 4)), i)) := by
  heavy_decide

/-- **`wCmp`'s call of `bcmp`**: RSP `R - 8`, RDI `B` (ghost `73`), RSI `A` (the frame's word
`128`), RDX `8 len` (`len` ghost `52`). -/
theorem wCmp_callRegs :
    wCmp.S3.reg .rsp = some (.ptr 0 0) ∧ wCmp.S3.reg .rdi = some (.var 73) ∧
      wCmp.S3.reg .rsi = some (.load 0 136 8) ∧
      wCmp.S3.reg .rdx = some (.bin .mul .W64 (.var 52) (.lit 8)) := by
  heavy_decide

/-- **`wBcmp`'s leaves at `4332` and `2462` write nothing; its call leaf only the return
address's slot.** -/
theorem wBcmp_within : writesWithin wBcmp.S0 [] = true ∧ writesWithin wBcmp.S1 [] = true ∧
    writesWithin wBcmp.S2 [(0, 0, 8)] = true := by
  heavy_decide

/-- **`wBcmp`'s call of `free`**: RSP `R - 8`, RDI `B` (ghost `73`). -/
theorem wBcmp_callRegs :
    wBcmp.S2.reg .rsp = some (.ptr 0 0) ∧ wBcmp.S2.reg .rdi = some (.var 73) := by
  heavy_decide

/-- `wBcmp`'s dirty ranges and writes lie in its targets' dirty ranges. -/
theorem wBcmp_cov :
    (cBcmp.dirty ++ Serial.writable).all (covered [] [] cBcmp cFailB) = true ∧
    (cBcmp.dirty ++ Serial.writable).all (covered [] [] cBcmp cSeedsIn) = true := by
  heavy_decide

/-- **`wSteps`'s leaves at `cCmp` and at the call copy output `j`'s `next_free`** (its word `280`,
four bytes) into the frame's word `88` (region `0`'s `96`), which `wCmp` compares. -/
theorem wSteps_store88 :
    (∀ i < 4, findWrite 0 (96 + i) wSteps.S1.mem = some (.load 13 280 4, i)) ∧
    (∀ i < 4, findWrite 0 (96 + i) wSteps.S2.mem = some (.load 13 280 4, i)) := by
  heavy_decide

/-- **`wVecB16`'s stores** into `B`'s window (region `15`): entry `u` the word at `40 u + 32` of
the streams' window (region `14`, stream `u`'s `next`), sixteen at each leaf; nothing else. -/
theorem wVecB16_stores :
    (∀ u < 16, ∀ i < 8, findWrite 15 (8 * u + i) wVecB16.S0.mem = some (.load 14 (40 * u + 32) 8, i)) ∧
    (∀ u < 16, ∀ i < 8, findWrite 15 (8 * u + i) wVecB16.S1.mem = some (.load 14 (40 * u + 32) 8, i)) ∧
    (∀ u < 16, ∀ i < 8, findWrite 15 (8 * u + i) wVecB16.S2.mem = some (.load 14 (40 * u + 32) 8, i)) ∧
    writesWithin wVecB16.S0 [(15, 0, 128)] = true ∧ writesWithin wVecB16.S1 [(15, 0, 128)] = true ∧
    writesWithin wVecB16.S2 [(15, 0, 128)] = true := by
  heavy_decide

/-- **`wVecB4`'s stores**: four entries at each leaf, as `wVecB16_stores`. -/
theorem wVecB4_stores :
    (∀ u < 4, ∀ i < 8, findWrite 15 (8 * u + i) wVecB4.S0.mem = some (.load 14 (40 * u + 32) 8, i)) ∧
    (∀ u < 4, ∀ i < 8, findWrite 15 (8 * u + i) wVecB4.S1.mem = some (.load 14 (40 * u + 32) 8, i)) ∧
    writesWithin wVecB4.S0 [(15, 0, 32)] = true ∧ writesWithin wVecB4.S1 [(15, 0, 32)] = true := by
  heavy_decide

/-- **`wOneB`'s store**: one entry (both leaves share their state `wOneB.S0`). -/
theorem wOneB_stores :
    (∀ u < 1, ∀ i < 8, findWrite 15 (8 * u + i) wOneB.S0.mem = some (.load 14 (40 * u + 32) 8, i)) ∧
    writesWithin wOneB.S0 [(15, 0, 8)] = true := by
  heavy_decide

/-- **The copy loops' frame ranges lie in their targets' dirty ranges** (`B`'s window, region
`15`, is outer memory, not a dirty range). -/
theorem loopB_cov :
    (cVecB16.dirty ++ Serial.writable).all (covered wVecB16_σ0 [] cVecB16 cVecB16) = true ∧
    (cVecB16.dirty ++ Serial.writable).all (covered wVecB16_σ1 [] cVecB16 cOneB) = true ∧
    (cVecB16.dirty ++ Serial.writable).all (covered wVecB16_σ2 [] cVecB16 cVecB4) = true ∧
    (cVecB4.dirty ++ Serial.writable).all (covered wVecB4_σ0 [] cVecB4 cVecB4) = true ∧
    (cVecB4.dirty ++ Serial.writable).all (covered wVecB4_σ1 [] cVecB4 cOneB) = true ∧
    (cOneB.dirty ++ Serial.writable).all (covered wOneB_σ0 [] cOneB cOneB) = true ∧
    (cOneB.dirty ++ Serial.writable).all (covered [] [] cOneB cCmp) = true := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
