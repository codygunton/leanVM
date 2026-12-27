module

public import ProverX64V3Clmul.Ntt.Transform.MdCuts
public import ProverX64V3Clmul.Ntt.Transform.GaWalks
public import ProverX64V3Clmul.Ntt.Transform.Plan2
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.Ntt.Transform.MdCuts
public meta import ProverX64V3Clmul.Ntt.Transform.TpAfter
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: the walks from 820 to the deep pass's dispatch (1021)

| walk | from | leaves |
| --- | --- | --- |
| `w820t` | 820, after a transpose | the call of `replicate` (840) |
| `w820r` | 820, after a gathered pass | 842 |
| `w841` | 841 | 842 |
| `w842` | 842 | 1160 (no deep pass), 892 (`log_d < 12`), 1538 (a stop), 892 |
| `w892` | 892 | 1559 (a stop), the divisions at 974 (`divq`) and 1009 (`divl`) |
| `w975`, `w1010` | after each division | 1021 |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The walks' cuts. -/
def mCuts : List Nat := [841, 842, 892, 1021, 1160] ++ stopSites

sym_walk w820t := run AdditiveNttF64Transform.code jt mCuts c820c.i c820c.S

sym_walk w820r := run AdditiveNttF64Transform.code jt mCuts c820r.i c820r.S

sym_walk w841 := run AdditiveNttF64Transform.code jt mCuts c841.i c841.S

sym_walk w842 := run AdditiveNttF64Transform.code jt mCuts c842v.i c842v.S

sym_walk w892 := run AdditiveNttF64Transform.code jt mCuts c892.i c892.S

sym_walk w1010 := run AdditiveNttF64Transform.code jt mCuts 1010 (afterDiv 56 57 w892.S1)

sym_walk w975 := run AdditiveNttF64Transform.code jt mCuts 975 (afterDiv 58 59 w892.S1)

/-! ## 820 to 842 -/

/-- The source's word at `8`, ghost `100`. -/
def σ842 (s : Sym) : List (Nat × Sym) := [(100, s)]

theorem w820t_0 : callOk2 [] [] [] c820c c841 8 w820t.S0 dirtyM [] [] = true ∧
    (c820c.dirty ++ dirtyM ++ []).all (covered [] (exOf [] []) c820c c841) = true := by
  decide +kernel

/-- The arguments of `replicate`: RSP the frame's base, the window's words and their count, the message (none), its
words. -/
theorem w820t_regs : w820t.S0.reg .rsp = some (.ptr 0 0) ∧ w820t.S0.reg .rdi = some (.load 1 0 8) ∧
    w820t.S0.reg .rsi = some (.load 1 8 8) ∧ w820t.S0.reg .rdx = some (.lit 0) ∧
    w820t.S0.reg .rcx = some (.bin .shr .W64 (.load 1 8 8) (.var 2)) := by
  decide +kernel

theorem w820r_0 : edgeOk2 (σ842 (.load 3 8 8)) c820r c842 8 w820r.S0 dirtyM = true ∧
    (c820r.dirty ++ dirtyM).all (covered (σ842 (.load 3 8 8)) [] c820r c842) = true := by
  decide +kernel

theorem w841_0 : edgeOk2 (σ842 (.lit 0)) c841 c842 8 w841.S0 dirtyM = true ∧
    (c841.dirty ++ dirtyM).all (covered (σ842 (.lit 0)) [] c841 c842) = true := by
  decide +kernel

/-! ## 842 to 1160 and 892 -/

/-- `0 < deep_start` in RCX's low byte. -/
def dsPosS : Sym :=
  .bin .merge .W8 (.reg .rcx)
    (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0))) (.lit 1) (.lit 0))

/-- `deep_start < log_d` in RAX's low byte. -/
def dsLtS : Sym :=
  .bin .merge .W8 (.reg .rax)
    (.ite (.and (.not (.cmp .ult .W64 (.var 21) (.var 26))) (.not (.cmp .eq .W64 (.var 21) (.var 26)))) (.lit 1)
      (.lit 0))

/-- The deep pass fuses rows, as a byte: `0 < deep_start` and `deep_start < log_d`. -/
def fuseS : Sym := .bin .and .W8 dsPosS dsLtS

/-- The deep pass's sink, ghost `83`: the sink's data, or `0`. -/
def sinkS : Sym := .ite (.not (.cmp .eq .W8 fuseS (.lit 0))) (.var 9) (.lit 0)

/-- The defer flag, RBP's low byte, ghost `84`: R14 is `0`, so it is `fuseS`. -/
def deferS : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.var 21) (.lit 1))
    (.bin .and .W8 (.bin .merge .W8 (.var 21) (.lit 1)) (.bin .merge .W8 dsPosS fuseS))

/-- The edge into `c892`, `par` the value of `par_log`. -/
def σ892 (par : Sym) : List (Nat × Sym) :=
  [(83, sinkS), (84, deferS), (85, .bin .sub .W64 (.var 21) (.var 26)), (86, par), (87, .load 6 0 8)]

/-- The edge into `c1160m`. -/
def σ1160 : List (Nat × Sym) := [(84, deferS), (87, .load 6 0 8)]

theorem w842_0 : edgeOk2 σ1160 c842v c1160m 8 w842.S0 dirtyM = true ∧
    (c842v.dirty ++ dirtyM).all (covered σ1160 [] c842v c1160m) = true := by
  decide +kernel

theorem w842_1 : edgeOk2 (σ892 (.lit 0)) c842v c892 8 w842.S1 dirtyM = true ∧
    (c842v.dirty ++ dirtyM).all (covered (σ892 (.lit 0)) [] c842v c892) = true := by
  decide +kernel

theorem w842_3 : edgeOk2 (σ892 parS) c842v c892 8 w842.S3 dirtyM = true ∧
    (c842v.dirty ++ dirtyM).all (covered (σ892 parS) [] c842v c892) = true := by
  decide +kernel

/-! ## 892 to 1021 -/

/-- `log_d - par_log`. -/
def restS1 : Sym := .bin .sub .W64 (.var 21) (.var 86)

/-- `min(max_g, log_d - par_log)`. -/
def capS : Sym := .ite (.not (.cmp .ult .W64 restS1 (.var 27))) (.var 27) restS1

/-- `log_task = max(log_d - deep_start, min(max_g, log_d - par_log))`. -/
def ltS : Sym := .ite (.or (.cmp .ult .W64 capS (.var 85)) (.cmp .eq .W64 capS (.var 85))) (.var 85) capS

/-- `log_task` as a shift's count. -/
def ltShS : Sym := .bin .and .W32 (.un .trunc .W32 ltS) (.lit 63)

/-- A task's words, `num_ntts << log_task`. -/
def mdChunkS : Sym := .bin .shl .W64 (.var 29) ltShS

/-- The division rounded up: the quotient `q`, and one more unless the remainder `r` is `0`. -/
def ceilS (q r : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 q (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 r (.lit 1)) (.lit 1) (.lit 0))

/-- The edge into `c1021`, `n` the task count. -/
def σ1021 (n : Sym) : List (Nat × Sym) :=
  [(88, n), (89, ltS), (90, mdChunkS), (91, .bin .sub .W64 (.var 21) ltS), (92, .bin .shr .W64 (.load 1 24 8) ltShS),
    (93, .load 1 0 8), (94, .load 1 8 8), (95, .un .trunc .W8 (.var 84))]

theorem w1010_0 : edgeOk2 (σ1021 (ceilS (.un .trunc .W32 (.var 56)) (.var 57))) c892 c1021 8 w1010.S0 dirtyM = true ∧
    (c892.dirty ++ dirtyM).all (covered (σ1021 (ceilS (.un .trunc .W32 (.var 56)) (.var 57))) [] c892 c1021) =
      true := by
  decide +kernel

theorem w975_0 : edgeOk2 (σ1021 (ceilS (.var 58) (.var 59))) c892 c1021 8 w975.S0 dirtyM = true ∧
    (c892.dirty ++ dirtyM).all (covered (σ1021 (ceilS (.var 58) (.var 59))) [] c892 c1021) = true := by
  decide +kernel

/-- The divisions at 974 (`divq`) and 1009 (`divl`), by RCX. -/
theorem code_div892 : AdditiveNttF64Transform.code[974]? = some (divDir .W64 .rcx) ∧
    AdditiveNttF64Transform.code[1009]? = some (divDir .W32 .rcx) := by
  decide +kernel

/-- At the divisions: RAX the window's length, RDX `0`, RCX a task's words. -/
theorem w892_div : w892.S1.reg .rax = some (.load 1 8 8) ∧ w892.S1.reg .rdx = some (.lit 0) ∧
    w892.S1.reg .rcx = some mdChunkS := by
  decide +kernel

/-- `c892`'s state reads none of its divisions' ghosts, `56` to `59`. -/
theorem c892_free : stFree (some 56) c892.S = true ∧ stFree (some 57) c892.S = true ∧
    stFree (some 58) c892.S = true ∧ stFree (some 59) c892.S = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
