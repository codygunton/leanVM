module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadWalk
import ProverAsm.Heavy

/-!
# The first table's groups that are padding alone: the walks (x86-64)

As `PadWalk`, for the code from `5465` to `5638`, with the sums at `11456` and the four slices at `5312`. RBX has the number of weights, R13 the first segment's, R15 the segment. The sums over the weights are at `firstAt`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (roundAddLabel)

set_option Elab.async false

@[expose] public section

/-- No group is padding alone. -/
abbrev npF : SBool := .or (.cmp .ult .W64 (fL 160) (.reg .r15)) (.cmp .eq .W64 (fL 160) (.reg .r15))
/-- The number of the padding rows, as the code divides the words of them. -/
abbrev two5 : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 7870610804782742023) (fL 416)) (.lit 11)
/-- At `5638`, or at the division, of 64 bits or of 32 (`b`). -/
def toYA (b : Bool) : To where
  stop := .at (if b then 5512 else 5479)
  regs := [(.rax, fL 1264), (.rbx, .bin .sub .W64 (fL 160) (.reg .r15)), (.rdx, .lit 0), (.rsi, fL 160), (.rdi, two5)] ++ keepRs [.r15]
  conds := [(npF, false), (smC (fL 1264) (fL 160), b)]
def toYAs : List To := [{ stop := .at 5638, conds := [(npF, true)] }, toYA true, toYA false]

/-- The number of segments, after the division. -/
abbrev sgF : Sym := .ite (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.reg .rax) (.reg .rdi)
/-- At the loop's head (`5526`), or past it where there is no segment. -/
def toYB : List To := [{ stop := .at 5638, conds := [(.cmp .eq .W64 (.bin .and .W64 sgF sgF) (.lit 0), true)], fr := [(48, 56)] },
  { stop := .at 5526
    regs := [(.r12, .bin .and .W64 (.reg .rbx) (.lit 18446744073709551608)), (.r13, .bin .add .W64 (fL 1256) (.bin .shl .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 3))), (.r15, .lit 0)] ++ keepRs [.rbx, .rsi]
    words := [(0, 48, sgF)]
    fr := [(48, 56)] }]

/-- The padding row, and the turn's weights. -/
abbrev pdF : Sym := .bin .add .W64 (fL 464) (.bin .mul .W64 (.reg .r15) (.lit 38400))
abbrev wtF : Sym := .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .r15) (.reg .rsi)) (.bin .mul .W64 (.bin .mul .W64 (.reg .r15) (.reg .rsi)) (.lit 2))) (.lit 8))
/-- A turn's head, towards the eights (`b`) or towards the ones. -/
def toYC (b : Bool) : To where
  stop := .at (if b then 5558 else 5615)
  regs := [(.rax, wtF), (.rcx, .lit 0)] ++ (if b then [] else [(.rdx, .lit 0)]) ++ keepRs [.rbx, .r12, .r13, .r15]
  words := (List.range 4).flatMap fun j ↦ [(0, 5328 + 16 * j, pdF), (0, 5336 + 16 * j, .lit 4800)]
  fr := [(5328, 5392)]
  conds := [(.not (.cmp .ult .W64 (.reg .rbx) (.lit 8)), b)]
  more S := (if b then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]).all fun r ↦ (List.range (if b then 4 else 2)).all fun j ↦ laneIs S r j (· = .lit 0)

/-- At the call of `Round::add`. -/
def toYG : To where
  stop := .call roundAddLabel 5634
  rsp := 8
  regs := [(.rdi, .ptr 0 1152), (.rsi, .ptr 0 11472), (.rdx, .ptr 0 5328), (.rcx, .ptr 0 3024)] ++ keepRs [.rbx, .r12, .r13, .r15]
  words := [(0, 3024, .vreg .mm0 0), (0, 3032, .vreg .mm0 1), (0, 3040, .reg .rcx)]
  fr := [(3024, 3048)]

/-- After the call, the next segment (`b`) or the end. -/
def toYH (b : Bool) : To where
  stop := .at (if b then 5526 else 5638)
  regs := [(.r15, .bin .add .W64 (.reg .r15) (.lit 1)), (.rsi, fL 160)] ++ keepRs [.rbx, .r12, .r13]
  conds := [(.cmp .ult .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (fL 32), b)]

end

public section

theorem yaRun : ∃ lv, run code jumpTargets [5479, 5512, 5638] 5465 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toYAs.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ybRun (b : Bool) : ∃ lv, run code jumpTargets [5526, 5638] (if b then 5513 else 5480) (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toYB.any (·.ok lf)) = true := by
  cases b <;> exact ranOk_get (by heavy_decide)
theorem ycRun : ∃ lv, run code jumpTargets [5558, 5615] 5526 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toYC true, toYC false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ygRun : ∃ lv, run code jumpTargets [] 5625 (sS [] [] [] [] [] [.mm0] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toYG].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem yhRun : ∃ lv, run code jumpTargets [5526, 5638] 5634 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toYH true, toYH false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms ycRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
