module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Cev
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
import ProverAsm.Heavy

/-!
# `Round::new` in `prove_layer`, the checks of its walks (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Round

set_option Elab.async false

@[expose] public section

/-- The values of a loop's counter `j` in RCX. -/
def cxOf (j : Nat) (r : Reg64) : Option (BitVec 64) := if r = .rcx then some (BitVec.ofNat 64 j) else none

/-- The index's values from `lo` on. -/
def alongChk (lo n : Nat) : Bool := (List.range n).all fun j ↦
  decide (cev (cxOf (lo + j)) (fun _ ↦ none) alongS = some (BitVec.ofNat 64 (keccakAlong (lo + j) 2))) && decide (keccakAlong (lo + j) 2 < 1600)

end

public section

theorem naRun : ∃ lv, run code jumpTargets [] 3418 (sS [.got "calloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nbRun : ∃ lv, run code jumpTargets [10568] 3428 (sS [.got "calloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNB, toNull 10568].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nb0Run : ∃ lv, run code jumpTargets [] 10568 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10573 [(848, 856)]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ncRun : ∃ lv, run code jumpTargets [3470, 10574] 3435 (sS [.red] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNC, toNull 10574].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nc0Run : ∃ lv, run code jumpTargets [] 10574 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10578 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ndRun : ∃ lv, run code jumpTargets [3556, 10454, 10457] 3470 sND = some lv ∧ lv.all (fun lf ↦ [toND, toNP false, toNP true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem neRun : ∃ lv, run code jumpTargets [3470, 3583] 3556 sNE = some lv ∧ lv.all (fun lf ↦ [toNE false, toNE true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nfRun : ∃ lv, run code jumpTargets [] 3583 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNF].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ngRun : ∃ lv, run code jumpTargets [] 3588 (sS [.got "calloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNG].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nhRun : ∃ lv, run code jumpTargets [3601, 10579] 3591 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNH, toNull 10579].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem nh0Run : ∃ lv, run code jumpTargets [] 10579 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10583 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem niRun : ∃ lv, run code jumpTargets [3601, 3652, 10464, 10467] 3601 sNI = some lv ∧ lv.all (fun lf ↦ [toNI false, toNI true, toNQ false, toNQ true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem njRun : ∃ lv, run code jumpTargets [] 3652 (sS [.got "free"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toNJ].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem along0 : alongChk 0 800 = true := by decide +kernel
theorem along1 : alongChk 800 800 = true := by decide +kernel

theorem call_3427 : (3427, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_3434 : (3434, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_3587 : (3587, some PolyEvalNew.entryLabel) ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem call_3590 : (3590, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide

section
variable [Kraken.Labels] {env : Env} {j : Nat}

/-- **The index that the code computes is `along j 2`**, a position. -/
theorem along_ok (hj : j < 1600) (h : env.regs .rcx = BitVec.ofNat 64 j) : alongS.eval env = BitVec.ofNat 64 (keccakAlong j 2) ∧ keccakAlong j 2 < 1600 := by
  have key : ∀ {lo n i : Nat}, alongChk lo n = true → i < n → cev (cxOf (lo + i)) (fun _ ↦ none) alongS = some (BitVec.ofNat 64 (keccakAlong (lo + i) 2)) ∧ keccakAlong (lo + i) 2 < 1600 := fun h hi ↦ by
    have := List.all_eq_true.mp h _ (List.mem_range.mpr hi)
    rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  have hc : cev (cxOf j) (fun _ ↦ none) alongS = some (BitVec.ofNat 64 (keccakAlong j 2)) ∧ keccakAlong j 2 < 1600 := by
    by_cases h8 : j < 800
    · have := key along0 h8
      rwa [Nat.zero_add] at this
    · have := key along1 (show j - 800 < 800 by omega)
      rwa [show 800 + (j - 800) = j by omega] at this
  refine ⟨cev_sound (fun r x hx ↦ ?_) (fun _ _ hx ↦ by cases hx) _ hc.1, hc.2⟩
  unfold cxOf at hx
  split at hx
  · rename_i e; cases hx; rw [e, h]
  · cases hx

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
