module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): what the leaves of the cursors' loops store
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top

public section

/-- `wAv`'s leaves store sixteen cursors. -/
theorem av_store : ∀ T ∈ [wAv.S0, wAv.S1, wAv.S2], ∀ j < 16, ∀ x < 8,
    findWrite 14 (8 * j + x) T.mem = some (.load 13 (40 * j) 8, x) := by
  decide +kernel

/-- `wAq`'s leaves store four cursors. -/
theorem aq_store : ∀ T ∈ [wAq.S0, wAq.S1], ∀ j < 4, ∀ x < 8,
    findWrite 14 (8 * j + x) T.mem = some (.load 13 (40 * j) 8, x) := by
  decide +kernel

/-- `wAo`'s leaves store a cursor. -/
theorem ao_store : ∀ j < 1, ∀ x < 8, findWrite 14 (8 * j + x) wAo.S0.mem = some (.load 13 (40 * j) 8, x) := by
  decide +kernel

/-- `k - 2`'s high half. -/
@[expose] def k2hi : Sym := .bin .shr .W64 k2S (.lit 32)

/-- **`wBv`'s store at byte `o`**: `at2.cursors[i] + dcur[i] (k - 2)` from the windows 13 and 14, the product from its
32-bit halves (`vpmuludq`). -/
@[expose] def laneK (o : Nat) : Sym :=
  .bin .add .W64
    (.bin .add .W64 (.bin .mul .W64 (Merge.lo32 (.load 14 o 8)) (Merge.lo32 k2S))
      (.bin .shl .W64
        (.bin .add .W64 (.bin .mul .W64 (Merge.lo32 (.load 14 o 8)) (Merge.lo32 k2hi))
          (.bin .mul .W64 (Merge.lo32 (.bin .shr .W64 (.load 14 o 8) (.lit 32))) (Merge.lo32 k2S)))
        (.lit 32)))
    (.load 13 o 8)

/-- **`wBo`'s store.** -/
@[expose] def oneK : Sym := .bin .add .W64 (.load 13 0 8) (.bin .mul .W64 (.load 14 0 8) k2S)

/-- `wBv`'s leaves store eight predicted cursors. -/
theorem bv_store : ∀ T ∈ [wBv.S0, wBv.S1, wBv.S2], ∀ j < 8, ∀ x < 8,
    findWrite 15 (8 * j + x) T.mem = some (laneK (8 * j), x) := by
  decide +kernel

/-- `wBo`'s leaves store one. -/
theorem bo_store : ∀ T ∈ [wBo.S0, wBo.S1], ∀ j < 1, ∀ x < 8, findWrite 15 (8 * j + x) T.mem = some (oneK, x) := by
  decide +kernel

/-- `m`'s value. -/
@[expose] def minS : Sym := .ite (.cmp .ult .W64 (.var 213) (.var 209)) (.var 213) (.var 209)

/-- `malloc`'s argument at 1274. -/
theorem bj_rdi : wBj.S2.reg .rdi = some (.bin .mul .W64 minS (.lit 8)) := by
  decide +kernel

/-- The arguments of 1339's `bcmp` and of the `free`s that follow. -/
theorem cmp_regs : (wCmp.S2.reg .rdi = some (.var 227) ∧ wCmp.S2.reg .rsi = some (.var 243) ∧
      wCmp.S2.reg .rdx = some (.bin .mul .W64 (.var 224) (.lit 8))) ∧
    wCmp.S1.reg .rdi = some (.var 243) ∧ wBc.S1.reg .rdi = some (.var 243) ∧ wBc.S3.reg .rdi = some (.var 243) ∧
    wF1.S0.reg .rdi = some (.var 227) ∧ wD184.S0.reg .rdi = some (.var 269) := by
  decide +kernel

/-- The registers of the loop of eight: its end (RSI) and the entries it stores (RAX). -/
theorem bv_regs : (wBm.S1.reg .rsi = some (.bin .and .W64 (.bin .mul .W64 (.var 316) (.lit 8)) (.lit 9223372036854775744)) ∧
    wBm.S1.reg .rax = some (.bin .and .W64 (.lit 1152921504606846968) (.var 316))) ∧
    wBv.S0.reg .rsi = some (.reg .rsi) ∧ wBv.S0.reg .rax = some (.reg .rax) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
