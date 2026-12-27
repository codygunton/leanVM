module

public import ProverX64V3Clmul.Ntt.Transform.Tls1
public import ProverX64V3Clmul.Ntt.Transform.GaCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Ntt.Transform.Tls1
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.GaCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: the walks from 439 to the first gathered pass's dispatch's edges

| walk | from | leaves |
| --- | --- | --- |
| `w439` | 439 | 461 |
| `w461` | 461 | 1896 (`num_ntts` zero), the divisions at 490 (`divl`) and 485 (`divq`) |
| `w486`, `w491` | after each division | 602, nine times: the source's kind (its tag) and the stream test |
| `w602` | 602 | 722 (fewer than two tasks), 722 (one thread), 619 |
| `w722` | 722 | 452 (no task), 728 |

`w602` has no leaf at 1497 (`IN_TASK` set) nor at 758 (`TOPOLOGY`'s `Once` word nonzero): `c602` knows both words `0`,
and the executor folds the two tests. The leaves of a pass that reads the lanes are the states `2` and `3` of `w486` and
`w491` (`LeafL`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The walks' cuts: the passes' loop's and the stops. -/
def gCuts : List Nat := [461, 602, 457, 816] ++ stopSites

/-! ## 439 to the pass's head -/

sym_walk w439 := run AdditiveNttF64Transform.code jt gCuts c439.i c439.S

/-- The edge into the pass's head: its layer `start`, `IN_TASK`'s address (RAX's block and the byte's offset), the
source's tag `3`. -/
def σ461 : List (Nat × Sym) :=
  [(80, .var 2), (81, .bin .add .W64 (.var 30) (.label ProverAsm.Runtime.inTaskDtpoffLabel)), (82, .lit 3)]

theorem w439_0 : edgeOk2 σ461 c439 c461 7 w439.S0 limF = true := by
  decide +kernel

theorem w439_cov : (c439.dirty ++ limF).all (covered σ461 [] c439 c461) = true := by
  decide +kernel

theorem w439_inh : inherits σ461 [] c439.toCut c461.toCut 7 = true := by
  decide +kernel

theorem w439_w : writesWithin w439.S0 limF = true := by
  decide +kernel

/-! ## The pass's setup -/

sym_walk w461 := run AdditiveNttF64Transform.code jt gCuts c461k.i c461k.S

sym_walk w486 := run AdditiveNttF64Transform.code jt gCuts 486 (afterDiv 90 91 w461.S1)

sym_walk w491 := run AdditiveNttF64Transform.code jt gCuts 491 (afterDiv 92 93 w461.S1)

/-- The divisions at 485 (`divq`) and 490 (`divl`), by R11. -/
theorem code_div461 : AdditiveNttF64Transform.code[485]? = some (divDir .W64 .r11) ∧
    AdditiveNttF64Transform.code[490]? = some (divDir .W32 .r11) := by
  decide +kernel

/-- At the divisions: RAX the window's length, RDX `0`, R11 its `num_ntts`. -/
theorem w461_div : w461.S1.reg .rax = some (.load 1 8 8) ∧ w461.S1.reg .rdx = some (.lit 0) ∧
    w461.S1.reg .r11 = some (.load 1 16 8) := by
  decide +kernel

/-- `c461k`'s state reads none of its divisions' ghosts, `90` to `93`. -/
theorem c461k_free : stFree (some 90) c461k.S = true ∧ stFree (some 91) c461k.S = true ∧
    stFree (some 92) c461k.S = true ∧ stFree (some 93) c461k.S = true := by
  decide +kernel

/-- The edge into `c602`: R12, R14, RBX, R15 and the pass's words. -/
def σ602 (S : SState) : List (Nat × Sym) :=
  [(83, regV S .r12), (84, regV S .r14), (85, regV S .rbx), (86, regV S .r15), (100, memV S 0 88),
    (101, memV S 0 144), (130, memV S 0 16), (131, memV S 0 520)] ++
    (List.range 24).map fun i => (106 + i, memV S 0 (328 + 8 * i))

/-- The pass's layers: `min(max_g, deep_start - layer)`. -/
def gaG : Sym :=
  .ite (.cmp .ult .W64 (.var 27) (.bin .sub .W64 (.var 26) (.var 80))) (.var 27) (.bin .sub .W64 (.var 26) (.var 80))

/-- `log_step`: `log_d - layer - g`. -/
def gaLs : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 21) (.var 80)) gaG

/-- The source's tag is `3` (`Lanes`). -/
def gaT3 : SBool := .cmp .eq .W64 (.var 82) (.lit 3)

/-- The setup's second test of the tag: `tag - 1 < 2` fails. -/
abbrev tagLowB : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.var 82) (.lit 18446744073709551615)) (.lit 2))

/-- The batch's registers at a leaf: R15 `8` or `1` and RBX's low byte `1` or `0` under one test. -/
def tagOk (S : SState) : Bool :=
  match regV S .r15, regV S .rbx with
  | .ite c (.lit 8) (.lit 1), .bin .merge .W8 _ (.ite c' (.lit 1) (.lit 0)) => decide (c' = c)
  | _, _ => false

/-- **A leaf into `c602` of a pass that reads the lanes**: its edge, the pass's layers, step and batch. -/
def LeafL (S : SState) : Prop :=
  edgeOk2 (σ602 S) c461k c602 8 S dirtyG = true ∧
    (c461k.dirty ++ dirtyG).all (covered (σ602 S) [] c461k c602) = true ∧ regV S .r12 = gaG ∧
    regV S .r14 = .bin .shl .W64 (.lit 1) gaLs ∧ regV S .r15 = .ite gaT3 (.lit 8) (.lit 1) ∧ tagOk S = true

theorem w486L_2 : LeafL w486.S2 := by
  unfold LeafL
  decide +kernel

theorem w486L_3 : LeafL w486.S3 := by
  unfold LeafL
  decide +kernel

theorem w491L_2 : LeafL w491.S2 := by
  unfold LeafL
  decide +kernel

theorem w491L_3 : LeafL w491.S3 := by
  unfold LeafL
  decide +kernel

/-! ## The dispatch's head -/

sym_walk w602 := run AdditiveNttF64Transform.code jt [619, 722, 758, 1497] c602.i c602.S

/-- The batch's bit: RBX's low byte merged into R13's `0`. -/
def gaB : Sym := .bin .merge .W8 (.lit 0) (.un .trunc .W8 (.var 85))

/-- The task count: the step shifted right by `3` for a pass that reads the lanes. -/
def gaN : Sym := .bin .shr .W64 (.var 84) (.un .trunc .W32 (.bin .add .W64 gaB (.bin .mul .W64 gaB (.lit 2))))

/-- `TOPOLOGY`'s thread count, as the head adds it. -/
def topoN : Sym := .bin .add .W64 (.load 5 8 8) (.load 5 0 8)

/-- The edge out of the head: the task count. -/
def σ87 : List (Nat × Sym) := [(87, gaN)]

theorem w602_0 : edgeOk2 σ87 c602 c722 8 w602.S0 dirtyG = true := by
  decide +kernel

theorem w602_1 : edgeOk2 σ87 c602 c722 8 w602.S1 dirtyG = true := by
  decide +kernel

theorem w602_2 : edgeOk2 σ87 c602 c619 8 w602.S1 dirtyG = true := by
  decide +kernel

theorem w602_cov : (c602.dirty ++ dirtyG).all (covered σ87 [] c602 c722) = true ∧
    (c602.dirty ++ dirtyG).all (covered σ87 [] c602 c619) = true := by
  decide +kernel

/-! ## The inline path -/

sym_walk w722 := run AdditiveNttF64Transform.code jt [452, 728] c722.i c722.S

theorem w722_1 : edgeOk2 [] c722 c728 8 w722.S1 dirtyG = true := by
  decide +kernel

theorem w722_cov : (c722.dirty ++ dirtyG).all (covered [] [] c722 c728) = true := by
  decide +kernel

/-- Directive 728 is the call of the pass's task closure. -/
theorem code_728 : AdditiveNttF64Transform.code[728]? =
    some (.instr (.regular .W64 .W64 (.call (.rel (.sub
      (.label "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_")
      .after_current_instruction))))) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
