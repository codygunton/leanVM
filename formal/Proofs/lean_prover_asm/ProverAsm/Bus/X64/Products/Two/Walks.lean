module

public import ProverAsm.Bus.X64.Products.Two.Cuts
import ProverAsm.Heavy

/-!
# A step of two levels: the walks of the three `LayerState::new` (x86-64)
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64.Sym ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

public section

theorem h_ok : ∀ t < 3, walkOk code jumpTargets cuts (atH t) (wantsH t) = true := by decide +kernel

theorem grown_ok : ∀ t < 3, walkOk code jumpTargets cuts (atGrown t) (wantsG t) = true := by decide +kernel

theorem f_ok : ∀ t < 3, ∀ c < 3, walkOk code jumpTargets cuts (atF t (c + 1)) (wantsF t (c + 1)) = true := by decide +kernel

theorem fill_ok : ∀ t < 3, ∀ c ∈ [2, 3], walkOk code jumpTargets [2121, 2218, 2310] (atFill t c) (wantsL t c) = true := by decide +kernel

theorem t_ok : walkOk code jumpTargets cuts atTake wantsT = true := by decide +kernel

theorem j_ok : ∀ t < 3, walkOk code jumpTargets cuts (atJ t) (wantsJ t) = true := by decide +kernel

/-- The paths stay in the stretch. -/
theorem stays_ok : ∀ t < 3, stays padL (wantsH t) = true ∧ stays padL (wantsG t) = true ∧ ∀ c < 4, stays padL (wantsF t c) = true ∧ stays padL (wantsL t c) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two
