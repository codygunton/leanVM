module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Body12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Loop12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Odd12

/-!
# `Closure12`: a pair of rows, and the last single row

- `Els`: the ghosts of the inputs are the inputs of the steps `s`, `s + 1`; `row_el`: then the elements of `elG` are the steps' rows;
- `o697`, `o932`: the ends' ghosts are the rows' and the sums' words.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

@[expose] public section

/-- The inputs of step `s`, whose names are `i0` (`mu`), `i0 + 3`, ..., and `pack`'s. -/
structure Els (I : OpenIn) (g : Nat → BitVec 64) (s i0 : Nat) : Prop where
  mu : inG g i0 = I.mu (s % 16)
  pack : inG g 2 = I.pack (s / 16)
  eq : inG g (3 + i0) = I.eq s
  ins : inG g (5 + i0) = I.inputSums s
  s0 : inG g (7 + i0) = I.sums s 0
  s1 : inG g (9 + i0) = I.sums s 1
  gam : inG g 11 = I.gamma

/-- The ghosts of the rows' words and of the sums' at `c697` (in the registers and the frame), and of the row's at `c932`. -/
def gr697 (i : Nat) : Nat :=
  [212, 213, 214, 109, 110, 111, 115, 116, 117, 215, 216, 217, 218, 219, 220, 112, 113, 114, 118, 119, 120, 221, 222, 223].getD i 0
def ga697 (i : Nat) : Nat := [200, 201, 202, 204, 205, 206, 203, 207, 208, 209, 210, 211].getD i 0
def gr932 (i : Nat) : Nat := [200, 201, 202, 109, 110, 111, 115, 116, 117, 203, 204, 205].getD i 0

/-- The rows' names. -/
def names2 : List (List Nat) := [[24, 3, 5, 28], [25, 4, 6, 29]]

end

public section

theorem o697 : outC D e697 names2 gr697 ga697 = true := by decide +kernel

theorem o697s : outC D e697 names2 gr697 (224 + ·) = true := by decide +kernel

theorem o932 : outC D e932 [[24, 3, 5, 28]] gr932 id = true := by decide +kernel

/-- The rows' words at the cuts. -/
theorem r697 : (List.range 24).all (fun j ↦ decide (⟨21, 8 * j, 8, .var (gr697 j)⟩ ∈ c697.S.known)) = true := by decide +kernel

theorem r932 : (List.range 12).all (fun j ↦ decide (⟨21, 8 * j, 8, .var (gr932 j)⟩ ∈ c932.S.known)) = true := by decide +kernel

/-- The inputs' words at the cuts. -/
theorem r188 : pairW.all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c188.S.known)) = true := by decide +kernel

theorem r751 : oddW.all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c751.S.known)) = true := by decide +kernel

/-- **The elements are the step's row.** -/
theorem row_el {A : OpenAddrs} {I : OpenIn} {n s : Nat} {g : Nat → BitVec 64} :
    (Els I g s 0 → rowOf (elG g) [24, 3, 5, 28] = (openSrc A n I).row s) ∧
      (Els I g s 1 → rowOf (elG g) [25, 4, 6, 29] = (openSrc A n I).row s) := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩ <;> obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h <;> fin_cases k
  · show mul (inG g 0) (inG g 2) = _; rw [h1, h2]; rfl
  · exact h3
  · exact h4
  · show mul (inG g 11) ((inG g 7).add (mul (inG g 11) (inG g 9))) = _; rw [show inG g 7 = _ from h5, show inG g 9 = _ from h6, h7]; rfl
  · show mul (inG g 1) (inG g 2) = _; rw [h1, h2]; rfl
  · exact h3
  · exact h4
  · show mul (inG g 11) ((inG g 8).add (mul (inG g 11) (inG g 10))) = _; rw [show inG g 8 = _ from h5, show inG g 10 = _ from h6, h7]; rfl

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
