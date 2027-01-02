module

public import ProverAsm.Bus.X64.Products.Halve.Cuts
public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Heavy

/-!
# The loops that halve a tree's runs of ones: their walks (x86-64)
-/

namespace ProverAsm.Bus.X64.Products.Halve

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

public section

theorem run_ok : ∀ t < 3, walkOk code jumpTargets cuts (atRun (hv t)) (wRun (hv t)) = true ∧ walkOk code jumpTargets cuts (atNone (hv t)) (wNone (hv t)) = true := by decide +kernel

theorem first_ok : ∀ t < 3, walkOk code jumpTargets cuts (atOk (hv t)) (wOk (hv t)) = true ∧ walkOk code jumpTargets cuts (atNull (hv t)) (wNull (hv t)) = true := by decide +kernel

theorem loop_ok : ∀ t < 3, walkOk code jumpTargets cuts (atLoop (hv t)) (wLoop (hv t)) = true ∧ walkOk code jumpTargets cuts (atEnd (hv t)) (wEnd (hv t)) = true := by decide +kernel

theorem push_ok : ∀ t < 3, walkOk code jumpTargets cuts (atPush (hv t)) (wPush (hv t)) = true ∧ walkOk code jumpTargets cuts (atFull (hv t)) (wFull (hv t)) = true := by decide +kernel

theorem grew_ok : ∀ t < 3, walkOk code jumpTargets cuts (atGrew (hv t)) (wGrew (hv t)) = true ∧ walkOk code jumpTargets cuts (atStuck (hv t)) (wStuck (hv t)) = true := by decide +kernel

/-- The paths stay in the stretch. -/
theorem runs_stay : ∀ t < 3, (stays [((hv t).oEnd, (hv t).oEnd + 8)] (wRun (hv t)) && stays [] (wNone (hv t)) && stays [] (wOk (hv t)) && stays [] (wLoop (hv t)) && stays [] (wEnd (hv t)) && stays [] (wPush (hv t)) && stays (hv t).wg (wFull (hv t)) &&
    stays [] (wGrew (hv t))) = true ∧ stays [(0, 3072)] (wNull (hv t)) = true ∧ stays [(0, 3072)] (wStuck (hv t)) = true := by decide +kernel

/-- The places' registers and words. -/
theorem hv_ok : ∀ t < 3, (hv t).oEnd + 8 ≤ 3072 ∧ (hv t).oKept + 8 ≤ 3072 ∧ clear (hv t).wg (hv t).oEnd 8 = true ∧ 0 < (hv t).ret1 ∧ 0 < (hv t).ret2 ∧
    ([(hv t).lo1, (hv t).hi1, (hv t).next, (stayR (hv t)).1, (hv t).lo, (hv t).hi, (hv t).cap].all calleeSaved) = true ∧ (∀ p ∈ (hv t).back.toList, clear (hv t).wr p.2 8 = true ∧ p.2 + 8 ≤ 3072) := by decide

theorem run_calls : ∀ t < 3, (calls.any fun c ↦ c == ((hv t).ret1 - 1, some "malloc@GOTPCREL")) = true ∧ (calls.any fun c ↦ c == ((hv t).ret2 - 1, some rustReallocLabel)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Halve
