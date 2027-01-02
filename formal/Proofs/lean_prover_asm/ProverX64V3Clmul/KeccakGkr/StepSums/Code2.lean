module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Code
public import ProverX64V3Clmul.KeccakGkr.StepSums.Walks2
public meta import ProverX64V3Clmul.KeccakGkr.StepSums.Code
public meta import ProverX64V3Clmul.KeccakGkr.StepSums.Walks2
import all ProverX64V3Clmul.KeccakGkr.StepSums.Walks2
import ProverAsm.Heavy

/-!
# `step_sums::<2>`'s sums trampoline: its walks as `TrampCode`
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums.K2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.StepSums
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04

@[expose] public section

/-- `step_sums::<2>`'s trampoline. -/
def tramp : TrampCode L2 code where
  jt := jumpTable code
  E0 := wE.S0
  E1 := wE.S1
  S15 := w15.S0
  S21p := w21.S0
  S21a := w21.S1
  S21b := w21.S2
  S35 := w35.S0
  S41e := w41.S0
  S41 := w41.S1
  S69a := w69.S0
  S69b := w69.S1
  S69 := w69.S2
  S98b := w98.S0
  S98 := w98.S1
  S8 := w115.S0
  S16 := w115.S1
  S32 := w115.S2
  C32 := w127.S0
  R32 := w133.S0
  C16 := w135.S0
  R16 := w142.S0
  C8 := w144.S0
  R8 := w153.S0
  C64 := w155.S0
  S164 := w164.S0
  X0 := w170.S0
  X1 := w170.S1
  S192 := w192.S0
  cnBad := [(.and (.not (.cmp .ult .W64 (.load 11 0 8) (.lit 1))) (.not (.cmp .eq .W64 (.load 11 0 8) (.lit 1))), true)]
  cnGood := [(.and (.not (.cmp .ult .W64 (.load 11 0 8) (.lit 1))) (.not (.cmp .eq .W64 (.load 11 0 8) (.lit 1))), false)]
  bad env h hc := by
    have h1 := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h1
    change _ < 2 at h
    simp only [Sym.eval] at h
    generalize env.load 11 0 8 = v at h h1
    have hv : v = 0#64 ∨ v = 1#64 := by
      rcases (show v.toNat = 0 ∨ v.toNat = 1 by omega) with e | e
      · exact .inl (BitVec.eq_of_toNat_eq e)
      · exact .inr (BitVec.eq_of_toNat_eq e)
    revert h1
    rcases hv with rfl | rfl <;> decide
  wE := wE
  w15 := w15
  w21 := w21
  w35 := w35
  w41 := w41
  w69 := w69
  w98 := w98
  w115 := w115
  w127 := w127
  w133 := w133
  w135 := w135
  w142 := w142
  w144 := w144
  w153 := w153
  w155 := w155
  w164 := w164
  w170 := w170
  w192 := w192
  ok_wE := ok_wE
  ok_w15_end := ok_w15_end
  ok_w15 := ok_w15
  ok_w21_32 := ok_w21_32
  ok_w21_64 := ok_w21_64
  ok_w35 := ok_w35
  ok_w69_none := ok_w69_none
  ok_w69 := ok_w69
  ok_w98 := ok_w98
  ok_w115_8 := ok_w115_8
  ok_w115_16 := ok_w115_16
  ok_w115_64 := ok_w115_64
  ok_w115_32 := ok_w115_32
  ok_w133 := ok_w133
  ok_w142 := ok_w142
  ok_w153 := ok_w153
  ok_w164 := ok_w164
  ok_w170_block := ok_w170_block
  ok_w170_group := ok_w170_group
  ok_w170_task := ok_w170_task
  ok_w41 := ok_w41
  ok_w127 := ok_w127
  ok_w135 := ok_w135
  ok_w144 := ok_w144
  ok_w155 := ok_w155
  ok_w192 := ok_w192
  d34 := by decide +kernel
  d40 := by decide +kernel
  a41 := by decide +kernel
  a127 := by decide +kernel
  a135 := by decide +kernel
  a144 := by decide +kernel
  a155 := by decide +kernel
  q133 := by decide +kernel
  q142 := by decide +kernel
  q153 := by decide +kernel
  q164 := by decide +kernel
  xor0 := by decide +kernel
  xor1 := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.StepSums.K2
