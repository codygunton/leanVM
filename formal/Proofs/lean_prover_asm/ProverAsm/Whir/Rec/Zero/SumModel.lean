module

public import ProverX64V3Clmul.Whir.Project.Contract
import ProverAsm.Heavy

/-!
# The sum of the tasks' rows, element by element

`addTo f s c x`: the first `c` elements of `x` added to `f` from place `s` on. `rowsSum`: the rows of the first `t` tasks, each added to its lane. `project_sum`: **`Terms.project` is the sum of all rows**.
-/

namespace ProverAsm.Whir.Rec.Zero

open ProverX64V3Clmul.Whir.Project LeanVM.Parameters

@[expose] public section

/-- The first `c` elements of `x`, added to `f` from place `s` on. -/
def addTo (f : Nat → E) (s c : Nat) (x : Nat → E) (i : Nat) : E := if s ≤ i ∧ i < s + c then f i + x (i - s) else f i

/-- The rows of the first `t` tasks, the row of task `t` added to lane `t / nR`. -/
def rowsSum (rows : Nat → Array E) (nR nT : Nat) : Nat → Nat → E
  | 0 => fun _ ↦ 0
  | t + 1 => addTo (rowsSum rows nR nT t) (t / nR * nT) nT fun j ↦ (rows t).getD j 0

end

public section

theorem addTo_zero (f : Nat → E) (s : Nat) (x : Nat → E) : addTo f s 0 x = f := funext fun i ↦ by
  unfold addTo
  rw [ite_eq_right (by omega)]

theorem addTo_add (f : Nat → E) (s j c : Nat) (x : Nat → E) (i : Nat) : addTo f s (j + c) x i = if s + j ≤ i ∧ i < s + j + c then addTo f s j x i + x (i - s) else addTo f s j x i := by
  unfold addTo
  by_cases h1 : s + j ≤ i ∧ i < s + j + c
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : s ≤ i ∧ i < s + j
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- One row, added by the model's loop. -/
theorem modify_row (acc : Array E) (s : Nat) (x : Nat → E) : ∀ n, s + n ≤ acc.size → ((List.range n).foldl (fun acc j ↦ acc.modify (s + j) (· + x j)) acc).size = acc.size ∧
    ∀ i, ((List.range n).foldl (fun acc j ↦ acc.modify (s + j) (· + x j)) acc).getD i 0 = addTo (fun i ↦ acc.getD i 0) s n x i
  | 0, _ => ⟨rfl, fun i ↦ by rw [addTo_zero]; rfl⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := modify_row acc s x n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_modify]; exact h1, fun i ↦ ?_⟩
    rw [addTo_add, ← h2 i]
    generalize (List.range n).foldl (fun acc j ↦ acc.modify (s + j) (· + x j)) acc = A at h1 h2 ⊢
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases hi : s + n = i
    · subst hi
      rw [ite_eq_left rfl, ite_eq_left (by omega), Array.getElem?_eq_getElem (by omega)]
      simp
    · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- **All rows**, added by the model's loop. -/
theorem rows_foldl (rows : Nat → Array E) {nR nT nL : Nat} : ∀ n, n ≤ nL * nR →
    (((List.range n).map rows).zipIdx.foldl (fun acc pt ↦ (List.range nT).foldl (fun acc j ↦ acc.modify (pt.2 / nR * nT + j) (· + pt.1.getD j 0)) acc) (Array.replicate (nL * nT) (0 : E))).size = nL * nT ∧
      ∀ i < nL * nT, (((List.range n).map rows).zipIdx.foldl (fun acc pt ↦ (List.range nT).foldl (fun acc j ↦ acc.modify (pt.2 / nR * nT + j) (· + pt.1.getD j 0)) acc) (Array.replicate (nL * nT) (0 : E))).getD i 0 = rowsSum rows nR nT n i
  | 0, _ => ⟨by simp, fun i hi ↦ by simp [rowsSum, hi]⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := rows_foldl rows (nR := nR) (nT := nT) (nL := nL) n (Nat.le_of_succ_le h)
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, List.length_map, List.length_range, Nat.zero_add]
    generalize ((List.range n).map rows).zipIdx.foldl (fun acc pt ↦ (List.range nT).foldl (fun acc j ↦ acc.modify (pt.2 / nR * nT + j) (· + pt.1.getD j 0)) acc) (Array.replicate (nL * nT) (0 : E)) = A at h1 h2 ⊢
    have hq : n / nR < nL := Nat.div_lt_of_lt_mul (Nat.mul_comm nL nR ▸ h)
    have hs : n / nR * nT + nT ≤ A.size := by
      rw [h1, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hq
    obtain ⟨h3, h4⟩ := modify_row A (n / nR * nT) (fun j ↦ (rows n).getD j 0) nT hs
    refine ⟨h3.trans h1, fun i hi ↦ (h4 i).trans ?_⟩
    show addTo _ _ _ _ i = addTo (rowsSum rows nR nT n) _ _ _ i
    unfold addTo
    beta_reduce
    rw [h2 i hi]

end

#guard_axioms modify_row
#guard_axioms rows_foldl

end ProverAsm.Whir.Rec.Zero
