module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MatDef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MatDef
import ProverAsm.Heavy

/-!
# The matrices of `RowMaps` in `prove_layer`, the checks of its walks (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open Round

set_option Elab.async false

public section

theorem qaRun : ∃ lv, run code jumpTargets [4081] 4054 (sS (ctFx qaC) [] [] [] [] [] [] (ctW 1 qaC) (alF qaL)) = some lv ∧ lv.all (fun lf ↦ [toQA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qbRun : ∃ lv, run code jumpTargets [4405] 4081 sQB = some lv ∧ lv.all (fun lf ↦ [toQB].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qcAll : ((List.range 32).all fun t ↦ ranOk code jumpTargets [4081, 4427] 4405 (sQC t) fun lf ↦ [toQC t].any (·.ok lf)) = true := by heavy_decide
theorem qcRun {t : Nat} (ht : t < 32) : ∃ lv, run code jumpTargets [4081, 4427] 4405 (sQC t) = some lv ∧ lv.all (fun lf ↦ [toQC t].any (·.ok lf)) = true :=
  ranOk_get (List.all_eq_true.mp qcAll t (List.mem_range.mpr ht))

theorem qa_ok : ctOk qaC = true := by heavy_decide
theorem qb_ok : ctOk qbC = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
