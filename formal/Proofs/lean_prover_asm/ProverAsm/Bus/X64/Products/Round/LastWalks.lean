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

theorem in_ok : ∀ t < 3, walkOk code jumpTargets cuts (atIn t) (wIn t) = true ∧ stays [(1216, 1240)] (wIn t) = true := by decide +kernel

theorem len_ok : ∀ t < 3, ∀ z < 2, walkOk code jumpTargets cuts (atLen t z) (wLen t z) = true ∧ stays wrF (wLen t z) = true := by decide +kernel

theorem block_ok : ∀ t < 3, walkOk code jumpTargets cuts (atBlock t) (wBlock t) = true ∧ stays wrF (wBlock t) = true := by decide +kernel

theorem null_ok : walkOk code jumpTargets cuts atNull wNull = true ∧ stays [(0, 3072)] wNull = true := by decide +kernel

theorem call_ok : ∀ t < 3, ∀ z < 2, walkOk code jumpTargets cuts (atCall t z) (wCall t z) = true ∧ stays wrF (wCall t z) = true := by decide +kernel

theorem even_ok : ∀ t < 3, walkOk code jumpTargets cuts (atEven t) (wEven t) = true ∧ stays [] (wEven t) = true := by decide +kernel

theorem free_ok : ∀ t < 3, (walkOk code jumpTargets cuts (atFree t 6056 6062 (tr t)) (wFree t 6062 6062) = true ∧ stays [] (wFree t 6062 6062) = true) ∧
    walkOk code jumpTargets cuts (atFree t 6072 6077 (tr t + 72)) (wFree t 6077 5475) = true ∧ stays [] (wFree t 6077 5475) = true := by decide +kernel

theorem fold_ok : ∀ t < 3, walkOk code jumpTargets cuts (atFold t) (wFold t) = true ∧ stays (wr t) (wFold t) = true := by decide +kernel

theorem jump_ok : walkOk code jumpTargets cuts atJump wJump = true ∧ stays [] wJump = true := by decide +kernel

theorem next_ok : ∀ t < 2, walkOk code jumpTargets cuts (atEnd t) (wNext t) = true ∧ stays (wr t) (wNext t) = true := by decide +kernel

theorem done_ok : walkOk code jumpTargets cuts (atEnd 2) wDone = true ∧ stays (wr 2) wDone = true := by decide +kernel

/-- The odd row's walk has one leaf, as `oddOk` has it. -/
theorem odd_leaf : ∀ t < 3, (match run code jumpTargets cuts (odd t).i (odd t).S with | some [lf] => oddOk t lf | _ => false) = true := by decide +kernel

theorem last_called : (calls.any fun c ↦ c == (5513, some rustAllocLabel)) = true := by decide +kernel

/-- The code writes none of the words of a round. -/
theorem wr_clear : ∀ t < 3, ProverAsm.Bus.X64.Products.Frame.roundClearT (wr t) = true := by decide +kernel

/-- What the code writes before the free of the old values leaves the state of the tree, and the whole fold its groups. -/
theorem wr_state : ∀ t < 3, clear wrF (tr t) 104 = true ∧ clear (wr t) (tr t + 24) 48 = true ∧ within wrF (wr t) = true ∧ clear [(672, 696), (tr t, tr t + 24), (tr t + 96, tr t + 104)] (tr t + 72) 24 = true ∧
    clear [(tr t + 72, tr t + 96)] (tr t) 24 = true ∧ clear [(tr t + 72, tr t + 96)] (tr t + 96) 8 = true ∧ (∀ o ∈ [56, 1440, 2864, 2880], clear [(672, 696), (tr t, tr t + 24), (tr t + 96, tr t + 104)] o 8 = true) := by decide

/-- A tree's state is apart from what the fold of another writes. -/
theorem wr_other : ∀ t < 3, ∀ s < 3, s ≠ t → clear (wr t) (1808 + 104 * s) 104 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Round.Last
