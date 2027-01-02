module

public import ProverAsm.Bus.X64.Products.Two.RunsCuts
import ProverAsm.Heavy

/-!
# A step of two levels: the walks of the loops over the runs of ones (x86-64)
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64.Sym ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

public section

theorem shift_ok : walkOk code jumpTargets runCuts atShift wShift = true ∧ stays [(160, 168), (224, 232)] wShift = true := by decide +kernel

theorem run_ok : ∀ t < 3, walkOk code jumpTargets runCuts (atRun (co t)) (wRun (co t)) = true ∧ walkOk code jumpTargets runCuts (atNone (co t)) (wNone (co t)) = true := by decide +kernel

theorem first_ok : ∀ t < 3, walkOk code jumpTargets runCuts (atOk (co t)) (wOk (co t)) = true ∧ walkOk code jumpTargets runCuts (atNull (co t)) wNull = true := by decide +kernel

theorem loop_ok : ∀ t < 3, walkOk code jumpTargets runCuts (atLoop (co t)) (wLoop (co t)) = true ∧ walkOk code jumpTargets runCuts (atEnd (co t)) (wEnd (co t)) = true := by decide +kernel

theorem push_ok : ∀ t < 3, walkOk code jumpTargets runCuts (atPush (co t)) (wPush (co t)) = true ∧ walkOk code jumpTargets runCuts (atFull (co t)) (wFull (co t)) = true := by decide +kernel

theorem grew_ok : ∀ t < 3, walkOk code jumpTargets runCuts (atGrew (co t)) (wGrew (co t)) = true ∧ walkOk code jumpTargets runCuts (atStuck (co t)) wStuck = true := by decide +kernel

theorem fin_ok : ∀ t < 3, walkOk code jumpTargets runCuts (atFin t) (wFin t) = true := by decide +kernel

/-- The paths stay in the stretch. -/
theorem runs_stay : ∀ t < 3, (stays [] (wRun (co t)) && stays [] (wNone (co t)) && stays [] (wOk (co t)) && stays [] (wLoop (co t)) && stays [] (wEnd (co t)) && stays [] (wPush (co t)) && stays [(40, 64), (96, 104)] (wFull (co t)) &&
    stays [] (wGrew (co t)) && stays [(1880 + 104 * t, 1904 + 104 * t)] (wFin t)) = true ∧ stays [(0, 3072)] wNull = true ∧ stays [(0, 3072)] wStuck = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two
