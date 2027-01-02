module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadsDef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadsDef
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The padding rows' loop in `prove_layer`, the checks of its walks (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open Round

set_option Elab.async false

public section

theorem saRun : ∃ lv, run code jumpTargets [9985, 4621] 4604 saS = some lv ∧ lv.all (fun lf ↦ [toSA, toSA1, toSA2, toSA3].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem sbRun : ∃ lv, run code jumpTargets [4661, 4951] 4635 sbS = some lv ∧ lv.all (fun lf ↦ [toSB1, toSB2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem scAll : ((List.range 2).all fun s ↦ ranOk code jumpTargets [] 4661 (scS s) fun lf ↦ [toSC s].any (·.ok lf)) = true := by heavy_decide
theorem sdAll : ((List.range 2).all fun s ↦ ranOk code jumpTargets [] 4668 (sdS s) fun lf ↦ [toSD s].any (·.ok lf)) = true := by heavy_decide
theorem seRun : ∃ lv, run code jumpTargets [4682] 4679 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toSE].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem sfAll : ((List.range 2).all fun s ↦ ranOk code jumpTargets [4661, 4951] 4948 (sfS s) fun lf ↦ [toSF s].any (·.ok lf)) = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
