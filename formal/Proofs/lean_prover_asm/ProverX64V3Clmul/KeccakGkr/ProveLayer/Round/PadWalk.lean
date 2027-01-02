module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SumWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SwapWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SumWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SwapWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroWalk
import ProverAsm.Heavy

/-!
# The groups that are padding alone: the walks (x86-64)

After the slots' sums (`7357`) each segment's groups without a row of the table add the padding row, four times, at the sum of their weights:

- `gaRun`, `gbRun`: the number of segments, by a division, and the loop's registers;
- `gcRun`: a turn's head (`7425`): the four slices and where the weights are;
- `SumAt`, `SumAt.Ok`: eight weights more, in six vector registers, and one weight more, here (`padAt`, from `7457`) and after the first table's pass (`firstAt`, from `5558`);
- `ggRun`, `ghRun`: the call of `Round::add`, and the next turn or the end (`7538`).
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
abbrev npC : SBool := .or (.cmp .ult .W64 (fL 352) (fL 192)) (.cmp .eq .W64 (fL 352) (fL 192))
/-- At `7538`, or at the division, of 64 bits or of 32 (`b`). -/
def toGA (b : Bool) : To where
  stop := .at (if b then 7402 else 7368)
  regs := [(.rax, fL 1024), (.rcx, .bin .sub .W64 (fL 352) (fL 192)), (.rdx, .lit 0), (.rsi, fL 352), (.rdi, fL 192)]
  conds := [(npC, false), (smC (fL 1024) (fL 352), b)]
def toGAs : List To := [{ stop := .at 7538, conds := [(npC, true)] }, toGA true, toGA false]

/-- The number of segments, after the division. -/
abbrev sgS (b : Bool) : Sym := let q : Sym := if b then .un .trunc .W32 (.reg .rax) else .reg .rax; .ite (.not (.cmp .ult .W64 q (fL 1408))) (fL 1408) q
/-- The bytes of a segment's weights, and their number. -/
abbrev byS : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rcx) (.lit 3)) (.lit 2))
abbrev nuS : Sym := .bin .mul .W64 (.bin .shr .W64 byS (.lit 3)) (.lit 12297829382473034411)
/-- At the loop's head (`7425`), or past it where there is no segment. -/
def toGB (b : Bool) : List To := [{ stop := .at 7538, conds := [(.cmp .eq .W64 (.bin .and .W64 (sgS b) (sgS b)) (.lit 0), true)] },
  { stop := .at 7425
    regs := [(.rbx, .lit 0), (.r12, .bin .and .W64 (.lit 1152921504606846968) nuS), (.r13, nuS), (.r15, sgS b), (.rsi, .reg .rsi)]
    words := [(0, 208, byS), (0, 112, .bin .add .W64 (fL 1016) (.bin .shl .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi) (.lit 2))) (.lit 3)))]
    fr := [(112, 120), (208, 216)] }]

/-- The padding row, and the turn's weights. -/
abbrev pdR : Sym := .bin .add .W64 (fL 64) (.bin .mul .W64 (.reg .rbx) (.lit 38400))
abbrev wtA : Sym := .bin .add .W64 (fL 96) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .rbx) (.reg .rsi)) (.bin .mul .W64 (.bin .mul .W64 (.reg .rbx) (.reg .rsi)) (.lit 2))) (.lit 8))
/-- A turn's head, towards the eights (`b`) or towards the ones. -/
def toGC (b : Bool) : To where
  stop := .at (if b then 7457 else 7514)
  regs := [(.rax, wtA), (.rcx, .lit 0)] ++ (if b then [] else [(.rdx, .lit 0)]) ++ keepRs [.rbx, .r12, .r13, .r15]
  words := (List.range 4).flatMap fun j ↦ [(0, 11472 + 16 * j, pdR), (0, 11480 + 16 * j, .lit 4800)]
  fr := [(11472, 11536)]
  conds := [(.not (.cmp .ult .W64 (fL 192) (.lit 192)), b)]
  more S := (if b then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]).all fun r ↦ (List.range (if b then 4 else 2)).all fun j ↦ laneIs S r j (· = .lit 0)

/-- **Where the code adds elements up** in six vector registers: at eight more, at the ones that are left, at one more, at the sum; the register with their number. -/
structure SumAt where
  eights : Nat
  rest : Nat
  one : Nat
  sum : Nat
  rn : Reg64

/-- In a fold's pass, and in the first table's. -/
def padAt : SumAt := ⟨7457, 7514, 7517, 7524, .r13⟩
def firstAt : SumAt := ⟨5558, 5615, 5618, 5625, .rbx⟩

/-- Where the eights' next element is. -/
abbrev vcA : List (Sym × Nat × Int) := [(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8)), 1, 0)]
/-- The registers of an eight's sums: for limb `t`, the elements of the lower four and of the upper four. -/
def vcR (t h : Nat) : RegMm := [[RegMm.mm0, .mm1], [.mm2, .mm3], [.mm4, .mm5]].getD t [] |>.getD h .mm0
/-- The leaves: elements `0` to `7` in memory, the eight sums `8` to `15` in the registers. -/
def vcL : List (Sym × List Nat) := ((List.range 8).flatMap fun e ↦ (List.range 3).map fun t ↦ (.load 1 (24 * e + 8 * t) 8, [3 * e + t])) ++
  (List.range 2).flatMap fun h ↦ (List.range 4).flatMap fun q ↦ (List.range 3).map fun t ↦ (.vreg (vcR t h) q, [3 * (8 + 4 * h + q) + t])
/-- The eight sums with an element more. -/
def vcOk (S : SState) : Bool := (List.range 2).all fun h ↦ (List.range 4).all fun q ↦ (List.range 3).all fun t ↦ laneIs S (vcR t h) q (isX vcL [3 * (4 * h + q) + t, 3 * (8 + 4 * h + q) + t])
/-- All of them added up, the high limb in RCX. -/
def vcEnd (S : SState) : Bool := laneIs S .mm0 0 (isX vcL (limbs (List.range 16) 0)) && laneIs S .mm0 1 (isX vcL (limbs (List.range 16) 1)) && regIs S .rcx (isX vcL (limbs (List.range 16) 2))

abbrev vcC : SBool := .not (.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 8) (.reg .rcx)))
/-- After eight elements: the next eight, the ones, or the sum. -/
def toGD (A : SumAt) : List To := [{ stop := .at A.eights, conds := [(vcC, true)], regs := [(.rcx, .bin .add .W64 (.lit 8) (.reg .rcx))] ++ keepRs [.rax, .rbx, .r12, .r13, .r15], more := vcOk },
  { stop := .at A.sum, conds := [(.cmp .eq .W64 (.reg A.rn) (.reg .r12), true), (vcC, false)], regs := keepRs [.rax, .rbx, .r12, .r13, .r15], more := vcEnd },
  { stop := .at A.rest, conds := [(.cmp .eq .W64 (.reg A.rn) (.reg .r12), false), (vcC, false)], regs := [(.rdx, .reg .r12)] ++ keepRs [.rax, .rbx, .r12, .r13, .r15], more := vcEnd }]

def toGE (A : SumAt) : To := { stop := .at A.one, regs := [(.rsi, .bin .sub .W64 (.reg A.rn) (.reg .rdx))] ++ keepRs [.rax, .rbx, .rcx, .rdx, .r12, .r13, .r15], more := fun S ↦ laneIs S .mm0 0 (· = .vreg .mm0 0) && laneIs S .mm0 1 (· = .vreg .mm0 1) }

abbrev onA : List (Sym × Nat × Int) := [(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8)), 1, 0)]
/-- One element more, and the next one (`b`) or the sum. -/
def toGF (A : SumAt) (b : Bool) : To where
  stop := .at (if b then A.one else A.sum)
  regs := [(.rcx, .bin .xor .W64 (.reg .rcx) (.load 1 16 8)), (.rdx, .bin .add .W64 (.reg .rdx) (.lit 1)), (.rsi, .bin .sub .W64 (.reg .rsi) (.lit 1))] ++ keepRs [.rax, .rbx, .r12, .r13, .r15]
  conds := [(.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rsi) (.lit 1)) (.lit 0)), b)]
  more S := laneIs S .mm0 0 (· = .bin .xor .W64 (.vreg .mm0 0) (.load 1 0 8)) && laneIs S .mm0 1 (· = .bin .xor .W64 (.vreg .mm0 1) (.load 1 8 8))

/-- At the call of `Round::add`. -/
def toGG : To where
  stop := .call roundAddLabel 7533
  rsp := 8
  regs := [(.rdi, .ptr 0 1152), (.rsi, .ptr 0 2448), (.rdx, .ptr 0 11472), (.rcx, .ptr 0 49872)] ++ keepRs [.rbx, .r12, .r13, .r15]
  words := [(0, 49872, .vreg .mm0 0), (0, 49880, .vreg .mm0 1), (0, 49888, .reg .rcx)]
  fr := [(49872, 49896)]

/-- **The walks of these places.** -/
structure SumAt.Ok (A : SumAt) : Prop where
  eight : ∃ lv, run code jumpTargets [A.eights, A.rest, A.sum] A.eights (sS [] [] [192] [] vcA [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] [] [] []) = some lv ∧ lv.all (fun lf ↦ (toGD A).any (·.ok lf)) = true
  ones : ∃ lv, run code jumpTargets [A.one, A.sum] A.rest (sS [] [] [] [] [] [.mm0] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toGE A].any (·.ok lf)) = true
  one : ∃ lv, run code jumpTargets [A.one, A.sum] A.one (sS [] [] [24] [] onA [.mm0] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toGF A true, toGF A false].any (·.ok lf)) = true
  rn : A.rn ∈ [Reg64.rbx, .r12, .r13, .r15]

/-- After the call, the next segment (`b`) or the end. -/
def toGH (b : Bool) : To where
  stop := .at (if b then 7425 else 7538)
  regs := [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rsi, fL 352)] ++ keepRs [.r12, .r13, .r15]
  conds := [(.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .r15), b)]

end

public section

theorem gaRun : ∃ lv, run code jumpTargets [7368, 7402, 7538] 7357 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toGAs.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem gbRun (b : Bool) : ∃ lv, run code jumpTargets [7425, 7538] (if b then 7403 else 7369) (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ (toGB b).any (·.ok lf)) = true := by
  cases b <;> exact ranOk_get (by heavy_decide)
theorem gcRun : ∃ lv, run code jumpTargets [7457, 7514] 7425 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toGC true, toGC false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem padAt_ok : padAt.Ok := ⟨ranOk_get (by heavy_decide), ranOk_get (by heavy_decide), ranOk_get (by heavy_decide), by simp [padAt]⟩
theorem firstAt_ok : firstAt.Ok := ⟨ranOk_get (by heavy_decide), ranOk_get (by heavy_decide), ranOk_get (by heavy_decide), by simp [firstAt]⟩
theorem ggRun : ∃ lv, run code jumpTargets [] 7524 (sS [] [] [] [] [] [.mm0] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toGG].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ghRun : ∃ lv, run code jumpTargets [7425, 7538] 7533 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toGH true, toGH false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms padAt_ok
#guard_axioms firstAt_ok

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
