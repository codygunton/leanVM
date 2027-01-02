module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
import ProverAsm.Heavy

/-!
# The first table's sums in the field: the walks (x86-64)

From `5638` to `5878` the code evaluates the eight sums at `11456`, `72` bytes each, at the layer's point, with `PolyEval`'s table, as in `EvalWalk`, in eight loops of their own.

- `fvV`, `fvR`: where value `q` is when its loop ends: its low limbs in a vector register, its high one in a register;
- `fvH`: where the high limb of value `p` is after the first `s` loops: three of them go to the frame, as their registers are used again;
- `toFv`, `fvRun`: the walk for value `q`, from `fvP q` to `fvP (q + 1)`;
- `fwRun`: to `5907`, with the sums of the values that the code multiplies by the coordinate.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- The registers of value `q`. -/
def fvV (q : Nat) : RegMm := [RegMm.mm4, .mm5, .mm0, .mm1, .mm6, .mm7, .mm8, .mm9].getD q .mm0
def fvR (q : Nat) : Reg64 := [Reg64.r11, .rbx, .rdx, .rsi, .r13, .r12, .r12, .r11].getD q .rax
/-- The word of the frame where its high limb goes, and the loop after which it is there. -/
def fvW (q : Nat) : Nat := [1216, 448].getD q 416
def fvS (q : Nat) : Nat := [3, 3, 9, 9, 9, 7, 9, 9].getD q 9
/-- Where the high limb of value `p` is after the first `s` loops. -/
def fvH (s p : Nat) : Sym := if fvS p ≤ s then fL (fvW p) else .reg (fvR p)
/-- Where value `q` begins, and where all are ready. -/
def fvP (q : Nat) : Nat := [5638, 5680, 5708, 5738, 5766, 5794, 5822, 5851, 5878].getD q 0

/-- The registers that all but the first walk find. -/
def fvK (q : Nat) : List (Reg64 × Sym) := if q = 0 then [] else [(.rax, .ptr 1 0), (.rcx, .lit 442368)]
/-- The high limbs that the walk for value `q` stores. -/
def fvM (q : Nat) : List Nat := if q = 2 then [0, 1] else if q = 6 then [5] else []

/-- After value `q`. -/
def toFv (q : Nat) : To where
  stop := .at (fvP (q + 1))
  regs := (.r15, if q = 0 then fL 560 else .reg .r15) :: (if q = 7 then [] else fvK (q + 1)) ++ [(fvR q, zS 1 (zW (11472 + 72 * q)) 2 72)] ++ ((List.range q).filter fun p ↦ decide (q + 1 < fvS p)).map fun p ↦ (fvR p, .reg (fvR p))
  words := (fvM q).map fun p ↦ (0, fvW p + 16, .reg (fvR p))
  fr := (5328, 5400) :: (fvM q).map fun p ↦ (fvW p + 16, fvW p + 24)
  more S := laneIs S (fvV q) 0 (· = zS 1 (zW (11472 + 72 * q)) 0 72) && laneIs S (fvV q) 1 (· = zS 1 (zW (11472 + 72 * q)) 1 72) &&
    (List.range q).all fun p ↦ laneIs S (fvV p) 0 (· = .vreg (fvV p) 0) && laneIs S (fvV p) 1 (· = .vreg (fvV p) 1)

/-- Where the code stores `32` bytes of the sum is aligned. -/
abbrev fvA : List (Sym × Nat) := [alignFactAt 0 5328 32, alignFactAt 0 5360 32]

/-- The start of the walk for value `q`. -/
def fvI (q : Nat) : SState := sS [] [] [442368] (fvK q) [] ((List.range q).map fvV) [] (if q = 0 then [⟨0, 1168, 8, .lit 72⟩, ⟨0, 1160, 8, .ptr 1 0⟩] else []) (fvA ++ (List.range 72).map fun j ↦ (zI (zW (11472 + 72 * q)) j, 766))

end

public section

theorem fvRun0 : ∃ lv, run code jumpTargets [fvP 1] (fvP 0) (fvI 0) = some lv ∧ lv.all (fun lf ↦ [toFv 0].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun1 : ∃ lv, run code jumpTargets [fvP 2] (fvP 1) (fvI 1) = some lv ∧ lv.all (fun lf ↦ [toFv 1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun2 : ∃ lv, run code jumpTargets [fvP 3] (fvP 2) (fvI 2) = some lv ∧ lv.all (fun lf ↦ [toFv 2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun3 : ∃ lv, run code jumpTargets [fvP 4] (fvP 3) (fvI 3) = some lv ∧ lv.all (fun lf ↦ [toFv 3].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun4 : ∃ lv, run code jumpTargets [fvP 5] (fvP 4) (fvI 4) = some lv ∧ lv.all (fun lf ↦ [toFv 4].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun5 : ∃ lv, run code jumpTargets [fvP 6] (fvP 5) (fvI 5) = some lv ∧ lv.all (fun lf ↦ [toFv 5].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun6 : ∃ lv, run code jumpTargets [fvP 7] (fvP 6) (fvI 6) = some lv ∧ lv.all (fun lf ↦ [toFv 6].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun7 : ∃ lv, run code jumpTargets [fvP 8] (fvP 7) (fvI 7) = some lv ∧ lv.all (fun lf ↦ [toFv 7].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem fvRun {q : Nat} (hq : q < 8) : ∃ lv, run code jumpTargets [fvP (q + 1)] (fvP q) (fvI q) = some lv ∧ lv.all (fun lf ↦ [toFv q].any (·.ok lf)) = true := by
  interval_cases q
  exacts [fvRun0, fvRun1, fvRun2, fvRun3, fvRun4, fvRun5, fvRun6, fvRun7]

end

#guard_axioms fvRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
