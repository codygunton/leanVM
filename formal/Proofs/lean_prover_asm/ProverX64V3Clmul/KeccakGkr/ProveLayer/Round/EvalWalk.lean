module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadWalk
import ProverAsm.Heavy

/-!
# The pass's sums in the field: the walks (x86-64)

From `7538` to `7776` the code evaluates the eight sums at `2432`, `72` bytes each, at the layer's point, with `PolyEval`'s table: `72` lookups for each.

- `evV`, `evR`: where value `q` is: its low limbs in a vector register, its high one in a register, of value `0` in the frame;
- `toEv`, `evRun`: the walk for value `q`, from `evP q` to `evP (q + 1)`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- The registers of value `q`. -/
def evV (q : Nat) : RegMm := [RegMm.mm0, .mm1, .mm4, .mm6, .mm2, .mm3, .mm5, .mm7].getD q .mm0
def evR (q : Nat) : Reg64 := [Reg64.rax, .rcx, .rdi, .r8, .r9, .r10, .r11, .rbx].getD q .rax
/-- Where value `q` begins, and where all are ready. -/
def evP (q : Nat) : Nat := [7538, 7580, 7609, 7637, 7665, 7693, 7721, 7749, 7776].getD q 0

/-- The registers that all but the first walk find. -/
def evK (q : Nat) : List (Reg64 × Sym) := if q = 0 then [] else [(.rdx, .ptr 1 16), (.rsi, .lit 442368)] ++ if q = 1 ∨ q = 7 then [] else [(.rax, .ptr 0 2520)]

/-- After value `q`. -/
def toEv (q : Nat) : To where
  stop := .at (evP (q + 1))
  regs := (if q = 7 then [] else evK (q + 1)) ++ (if q = 0 then [] else [(evR q, zS 1 (zW (2448 + 72 * q)) 2 72)]) ++ keepRs ((List.range q).tail.map evR)
  words := if q = 0 then [(0, 112, zS 1 (zW 2448) 2 72)] else []
  fr := (if q = 0 then [(112, 120)] else []) ++ [(11472, 11544)]
  more S := laneIs S (evV q) 0 (· = zS 1 (zW (2448 + 72 * q)) 0 72) && laneIs S (evV q) 1 (· = zS 1 (zW (2448 + 72 * q)) 1 72) &&
    (List.range q).all fun p ↦ laneIs S (evV p) 0 (· = .vreg (evV p) 0) && laneIs S (evV p) 1 (· = .vreg (evV p) 1)

/-- Where the code stores `32` bytes of the sum is aligned. -/
abbrev evA : List (Sym × Nat) := [alignFactAt 0 11472 32, alignFactAt 0 11504 32]

/-- The start of the walk for value `q`. -/
def evS (q : Nat) : SState := sS [] [] [442368] (evK q) [] ((List.range q).map evV) [] (if q = 0 then [⟨0, 1168, 8, .lit 72⟩, ⟨0, 1160, 8, .ptr 1 0⟩] else []) (evA ++ (List.range 72).map fun j ↦ (zI (zW (2448 + 72 * q)) j, 766))

end

public section

theorem evRun0 : ∃ lv, run code jumpTargets [evP 1] (evP 0) (evS 0) = some lv ∧ lv.all (fun lf ↦ [toEv 0].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun1 : ∃ lv, run code jumpTargets [evP 2] (evP 1) (evS 1) = some lv ∧ lv.all (fun lf ↦ [toEv 1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun2 : ∃ lv, run code jumpTargets [evP 3] (evP 2) (evS 2) = some lv ∧ lv.all (fun lf ↦ [toEv 2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun3 : ∃ lv, run code jumpTargets [evP 4] (evP 3) (evS 3) = some lv ∧ lv.all (fun lf ↦ [toEv 3].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun4 : ∃ lv, run code jumpTargets [evP 5] (evP 4) (evS 4) = some lv ∧ lv.all (fun lf ↦ [toEv 4].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun5 : ∃ lv, run code jumpTargets [evP 6] (evP 5) (evS 5) = some lv ∧ lv.all (fun lf ↦ [toEv 5].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun6 : ∃ lv, run code jumpTargets [evP 7] (evP 6) (evS 6) = some lv ∧ lv.all (fun lf ↦ [toEv 6].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun7 : ∃ lv, run code jumpTargets [evP 8] (evP 7) (evS 7) = some lv ∧ lv.all (fun lf ↦ [toEv 7].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem evRun {q : Nat} (hq : q < 8) : ∃ lv, run code jumpTargets [evP (q + 1)] (evP q) (evS q) = some lv ∧ lv.all (fun lf ↦ [toEv q].any (·.ok lf)) = true := by
  interval_cases q
  exacts [evRun0, evRun1, evRun2, evRun3, evRun4, evRun5, evRun6, evRun7]

end

#guard_axioms evRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
