module

public import ProverAsm.Bus.X64.Products.Round.LastCuts
public import ProverAsm.Bus.X64.Products.Kit.Stops
public import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Heavy

/-!
# The last round's fold of a tree: its walks (x86-64)
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

public section

theorem in_ok : ∀ t < 3, walkOk code jumpTargets cuts (atIn t) (wIn t) = true ∧ stays (wr t) (wIn t) = true := by decide +kernel

theorem len_ok : ∀ t < 3, ∀ z < 2, walkOk code jumpTargets cuts (atLen t z) (wLen t z) = true ∧ stays (wr t) (wLen t z) = true := by decide +kernel

theorem block_ok : ∀ t < 3, walkOk code jumpTargets cuts (atBlock t) (wBlock t) = true ∧ stays (wr t) (wBlock t) = true := by decide +kernel

theorem null_ok : walkOk code jumpTargets cuts atNull wNull = true ∧ stays [(0, 3072)] wNull = true := by decide +kernel

theorem call_ok : ∀ t < 3, ∀ z < 2, walkOk code jumpTargets cuts (atCall t z) (wCall t z) = true ∧ stays (wr t) (wCall t z) = true := by decide +kernel

theorem even_ok : ∀ t < 3, walkOk code jumpTargets cuts (atEven t) (wEven t) = true ∧ stays [] (wEven t) = true := by decide +kernel

theorem free_ok : ∀ t < 3, (walkOk code jumpTargets cuts (atFree t 6056 6062 (tr t)) (wFree t 6062 6062) = true ∧ stays [] (wFree t 6062 6062) = true) ∧
    walkOk code jumpTargets cuts (atFree t 6072 6077 (tr t + 72)) (wFree t 6077 5475) = true ∧ stays [] (wFree t 6077 5475) = true := by decide +kernel

theorem fold_ok : ∀ t < 3, walkOk code jumpTargets cuts (atFold t) (wFold t) = true ∧ stays (wr t) (wFold t) = true := by decide +kernel

theorem jump_ok : walkOk code jumpTargets cuts atJump wJump = true ∧ stays [] wJump = true := by decide +kernel

theorem end_ok : ∀ t < 3, walkOk code jumpTargets cuts (atEnd t) (wEnd t) = true ∧ stays (wr t) (wEnd t) = true := by decide +kernel

/-- The odd row's walk has one leaf, as `oddOk` has it. -/
theorem odd_leaf : ∀ t < 3, (match run code jumpTargets cuts (odd t).i (odd t).S with | some [lf] => oddOk t lf | _ => false) = true := by decide +kernel

theorem last_called : (calls.any fun c ↦ c == (5513, some rustAllocLabel)) = true := by decide +kernel

/-- The code writes none of the words of a round. -/
theorem wr_clear : ∀ t < 3, ProverAsm.Bus.X64.Products.Frame.roundClearT (wr t) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Round.Last
