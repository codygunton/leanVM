module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NibDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NibNet
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NibNet
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NibDef
import ProverAsm.Heavy

/-!
# The nibbles' tables of `RowMaps` in `prove_layer`, the checks of its walks (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open Round

set_option Elab.async false

public section

theorem raRun : ∃ lv, run code jumpTargets [4439] 4427 (sS (ctFx raC) [] [] [] [] [] [] (ctW 1 raC) (alF [48] ++ [alignFact 1 32, alignFact 2 32])) = some lv ∧ lv.all (fun lf ↦ [toRA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem rbAll : ((List.range 32).all fun t ↦ ranOk code jumpTargets [4455] 4439 (sRB t) fun lf ↦ [toRB t].any (·.ok lf)) = true := by heavy_decide
theorem rcAll : ((List.range 24).all fun j ↦ ranOk code jumpTargets [4457] 4455 (sS [] [] [] [(.rax, .lit (8 * j))] [] [] (rRV rR8) [] []) fun lf ↦ [toRC j].any (·.ok lf)) = true := by heavy_decide
theorem rdRun : ∃ lv, runA code jumpTargets [4564] netA 20 4457 sRD = some lv ∧ lv.all (fun lf ↦ [toRD netOk].any (·.ok lf)) = true := ranA_get (by heavy_decide)
theorem reAll : ((List.range 24).all fun j ↦ ranOk code jumpTargets [4455, 4568] 4564 (sRE j) fun lf ↦ [toRE j].any (·.ok lf)) = true := by heavy_decide
theorem rfAll : ((List.range 32).all fun t ↦ ranOk code jumpTargets [] 4568 (sS [.got "memcpy"] [] [] [(.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * t))] [] [] [] [] []) fun lf ↦ [toRF t].any (·.ok lf)) = true := by heavy_decide
theorem rgAll : ((List.range 32).all fun t ↦ ranOk code jumpTargets [] 4576 (sS [] [] [] [(.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * (t + 1))), (.r15, .ptr 0 3024), (.rbx, .label "memcpy")] [] [] [] [] []) fun lf ↦ [toRG t].any (·.ok lf)) = true := by
  heavy_decide
theorem rhAll : ((List.range 32).all fun t ↦ ranOk code jumpTargets [4439, 4593] 4583 (sS (ctFx raC) [] [] [(.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * (t + 1)))] [] [] []
    (ctW 1 raC ++ (List.range 4).map fun j ↦ ⟨0, 48 + 8 * j, 8, .lit ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0)⟩) (alF [48] ++ [alignFact 1 32, alignFact 2 32])) fun lf ↦ [toRH t].any (·.ok lf)) = true := by heavy_decide
theorem riRun : ∃ lv, run code jumpTargets [] 4593 (sS [.got "memcpy"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRI].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem rjRun : ∃ lv, run code jumpTargets [] 4599 (sS [.got "free"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRJ].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem rkRun : ∃ lv, run code jumpTargets [] 4602 (sS [] [] [] [(.rbx, .label "free")] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRK].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
