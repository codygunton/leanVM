module

public import ProverAsm.Layout.X64.Build.Sources.Extend
import ProverAsm.Heavy

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: the three extensions of a turn

For each of the six tables, the push list, the pull list and the count list get their entries (`push_run`, `pull_run`,
`count_run`). The checks of the walks are evaluated by the kernel for each table.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HeapRun
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- The push list's extension for table `t`. -/
def xA (t : Nat) : Ext := ⟨0, sPush t, nPush t, t + 2, 1272, 6, cHead t, cA1 t, cA2 t, cA3 t false, cA3 t true, cB t⟩

/-- The pull list's. -/
def xB (t : Nat) : Ext := ⟨1, sPush t, nPush t, t + 2, 1720, 7, cB t, cB1 t, cB2 t, cB3 t false, cB3 t true, cC t⟩

/-- The count list's. -/
def xC (t : Nat) : Ext := ⟨2, sCnt t, nCnt t, t + 2, 328, 8, cD t, cC1 t, cC2 t, cC3 t false, cC3 t true, cE t⟩

/-- The branch of an element whose columns have the capacity `2 ^ 64 - 1`: the end of the iterator, not taken. -/
def noElem : List (SBool × Bool) := [(.cmp .eq .W64 (.var 40) (.lit 18446744073709551615), true)]

theorem xA_ok : ∀ t < 6, (xA t).ok noElem = true := by decide +kernel

theorem xB_ok : ∀ t < 6, (xB t).ok [] = true := by decide +kernel

theorem xC_ok : ∀ t < 6, (xC t).ok [] = true := by decide +kernel

end

end ProverAsm.Layout.X64.Sources
