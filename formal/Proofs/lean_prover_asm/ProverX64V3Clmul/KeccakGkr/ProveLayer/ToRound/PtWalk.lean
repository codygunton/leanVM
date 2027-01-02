module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtDef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtDef
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The first table's point, tasks and slots in `prove_layer`, the checks of the walks (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (topologyLabel callsIn)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open Round hiding toSA toSB toSC toSD toSE toSF toSG toSH

set_option Elab.async false

public section

theorem qpRun : ∃ lv, run code jumpTargets [10244] 4951 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toP1 true, toP1 false, toP1'].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qaRun' : ∃ lv, run code jumpTargets [4993, 4998, 10604] 4983 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLA true, toLA false, { stop := .at 10604, conds := [(Round.tzC 1120, true)] }].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qbRun' (b0 : Bool) : ∃ lv, run code jumpTargets [5010, 5015] (if b0 then 4999 else 4994) (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLB true, toLB false].any (·.ok lf)) = true := by
  cases b0 <;> exact ranOk_get (by heavy_decide)
theorem qcRun' (b : Bool) : ∃ lv, run code jumpTargets [9988, 10130, 5070, 5121] (if b then 5016 else 5011) (sS [.got "posix_memalign"] [] [20] [] [(.label topologyLabel, 2, 0)] [] [] [] []) = some lv ∧
    lv.all (fun lf ↦ toLC.any (·.ok lf)) = true := by
  cases b <;> exact ranOk_get (by heavy_decide)
theorem qdRun : ∃ lv, run code jumpTargets [5152, 5163, 5176] 5088 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toLD.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qeRun : ∃ lv, run code jumpTargets [5152, 5163, 5176] 5152 (sS [] [2560] [] [(.rsi, .ptr 1 0)] [] [] [] [] []) = some lv ∧
    lv.all (fun lf ↦ [toLE 5152 [(e4C, true)], toLE 5176 [(e4C, false), (r4C, true)], toLE 5163 [(e4C, false), (r4C, false)]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qfRun : ∃ lv, run code jumpTargets [5171] 5163 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLF].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem qgRun : ∃ lv, run code jumpTargets [5171, 5176] 5171 (sS [] [8] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLG 5171 true, toLG 5176 false].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)
theorem qhRun : ∃ lv, run code jumpTargets [5188] 5176 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLH].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem qd64 : ProverProveLayer.code[4993]? = some (divDir .W64 .rsi) ∧ ProverProveLayer.code[5010]? = some (divDir .W64 .rsi) := by decide +kernel
theorem qd32 : ProverProveLayer.code[4998]? = some (divDir .W32 .rsi) ∧ ProverProveLayer.code[5015]? = some (divDir .W32 .rsi) := by decide +kernel

theorem call_4982 : (4982, some ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel) ∈ callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := by heavy_decide
theorem call_5087 : (5087, some "posix_memalign@GOTPCREL") ∈ callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
