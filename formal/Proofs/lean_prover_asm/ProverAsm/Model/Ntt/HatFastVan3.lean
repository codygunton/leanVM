import ProverAsm.Model.Ntt.HatFastDefs
import Mathlib.Tactic.IntervalCases

/-!
# The specification's `Ŵ` table as a constant: rows 48 to 62 of the `vanRow` check

Part of `ProverAsm.Model.Ntt.HatFast`, split so that the parts build side by side; each row is its own decision (`decide +kernel`).
-/

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vanStep_48 : ∀ c, 48 ≤ c → c < 63 → VanStepAt c := by
  intro c h1 h2
  interval_cases c <;> decide +kernel

end ProverAsm.Model.Ntt
