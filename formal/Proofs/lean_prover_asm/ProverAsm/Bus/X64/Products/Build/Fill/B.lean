module

public import ProverAsm.Bus.X64.Products.Build.Wants
import ProverAsm.Heavy

/-!
# A tree's levels: the walks that fill the `Vec`, for the depths 32 to 41

`Build/Fill.lean` has the whole.
-/

namespace ProverAsm.Bus.X64.Products.Build

open ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option maxHeartbeats 2000000 in
public theorem fill_okB : ∀ D < 42, 32 ≤ D → walkOk code jumpTargets [510] (fill D) (wFill D) = true ∧ staysB wrB (wFill D) = true := by decide +kernel

end ProverAsm.Bus.X64.Products.Build
