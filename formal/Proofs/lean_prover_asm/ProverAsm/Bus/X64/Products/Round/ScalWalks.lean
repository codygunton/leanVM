module

public import ProverAsm.Bus.X64.Products.Round.ScalCuts
public import ProverAsm.Bus.X64.Products.Kit.Stops
public import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Heavy

/-!
# The fold of a tree below 1024 rows: the walks
-/

namespace ProverAsm.Bus.X64.Products.Round.Scal

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

public section

open ProverAsm.Bus.X64.Products.Round.Last (at0 tr)

theorem head_ok : ∀ t < 3, walkOk code jumpTargets cuts (atHead t) (wHead t) = true ∧ stays wrF (wHead t) = true := by decide +kernel

theorem null_ok : walkOk code jumpTargets cuts atNull wNull = true ∧ stays [(0, 3072)] wNull = true := by decide +kernel

theorem block_ok : ∀ t < 3, walkOk code jumpTargets cuts (atBlock t) (wBlock t) = true ∧ stays wrF (wBlock t) = true := by decide +kernel

theorem rows_ok : walkOk code jumpTargets cuts atRows wRows = true ∧ stays wrF wRows = true := by decide +kernel

theorem pairs_ok : ∀ t < 3, walkOk code jumpTargets cuts (atPairs t) (wPairs t) = true ∧ stays wrF (wPairs t) = true := by decide +kernel

theorem task_ok : walkOk code jumpTargets cuts atTask wTask = true ∧ stays wrF wTask = true := by decide +kernel

theorem sum_ok : walkOk code jumpTargets cuts atSum wSum = true ∧ stays wrF wSum = true := by decide +kernel

/-- The registers and the words of the three frees. -/
@[expose] def keep1 (t : Nat) : List (Reg64 × Sym) := [(.rbx, at0 (tr t)), (.r14, .reg .r14), (.r15, .reg .r15)]
@[expose, inherit_doc keep1] def keep2 (t : Nat) : List (Reg64 × Sym) := [(.rbx, at0 (tr t)), (.r15, .reg .r15)]
@[expose, inherit_doc keep1] def keep3 : List (Reg64 × Sym) := [(.r14, .var 22), (.r15, .reg .r15)]

theorem free_ok : ∀ t < 3, (walkOk code jumpTargets cuts (atFree 7028 7035 (tr t) [] [(48, at0 (tr t))]) (wFree 7035 (keep1 t)) = true ∧ stays [] (wFree 7035 (keep1 t)) = true) ∧
    walkOk code jumpTargets cuts (atFree 7045 7050 (tr t + 72) [(.rbx, at0 (tr t))] []) (wFree 7050 (keep2 t)) = true ∧ stays [] (wFree 7050 (keep2 t)) = true := by decide +kernel

theorem free3_ok : walkOk code jumpTargets cuts (atFree 7056 7062 1344 [] [(1440, .var 22)]) (wFree 7062 keep3) = true ∧ stays [] (wFree 7062 keep3) = true := by decide +kernel

theorem store_ok : ∀ t < 3, walkOk code jumpTargets cuts (atStore t) (wStore t) = true ∧ stays (wr t) (wStore t) = true := by decide +kernel

theorem ones_ok : ∀ t < 3, walkOk code jumpTargets cuts (atOnes t) (wOnes t) = true ∧ stays (wr t) (wOnes t) = true := by decide +kernel

theorem next_ok : ∀ t < 3, walkOk code jumpTargets cuts (atNext t) (wNext t) = true ∧ stays (wr t) (wNext t) = true := by decide +kernel

theorem move_ok : walkOk code jumpTargets cuts atMove wMove = true ∧ stays moveL wMove = true := by decide +kernel

/-- The call at 6393. -/
theorem alloc_called : (calls.any fun c ↦ c == (6393, some rustAllocLabel)) = true := by decide +kernel

theorem wr_clear : (∀ t < 3, ProverAsm.Bus.X64.Products.Frame.roundClearT (wr t) = true) ∧ ProverAsm.Bus.X64.Products.Frame.roundClear moveL = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Round.Scal
