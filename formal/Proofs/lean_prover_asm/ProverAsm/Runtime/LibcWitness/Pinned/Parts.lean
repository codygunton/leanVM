module

public import ProverAsm.Runtime.LibcWitness.Common

/-!
# The parts of placed code are placed
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64

public section

variable [Host] {k : Nat}

/-- The two parts of placed code are placed. -/
theorem placed_append {a b : List Directive} (h : NativeRustcX64.Placed (a ++ b) k) :
    NativeRustcX64.Placed a k ∧ NativeRustcX64.Placed b (k + a.length) := by
  refine ⟨⟨h.1.append.1, fun j hj ↦ ?_⟩, h.1.append.2, fun j hj ↦ ?_⟩
  · have := h.2 j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at this
  · have := h.2 (a.length + j) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
    simp only [Nat.add_sub_cancel_left] at this
    unfold labelFirst at this ⊢
    rwa [Nat.add_assoc]

/-- A block of placed code is placed. -/
theorem placed_block {a b : List Directive} {i : Nat} (h : NativeRustcX64.Placed a k) (hb : b.IsInfixAt a i) (hne : b ≠ []) :
    NativeRustcX64.Placed b (k + i) := by
  refine ⟨hb.trans h.1 hne, fun j hj ↦ ?_⟩
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.isInfixAt_iff_getElem?.1 hb j hj)
  have := h.2 (i + j) hi
  rw [e] at this
  unfold labelFirst at this ⊢
  rwa [Nat.add_assoc]

end

end ProverAsm.Runtime.LibcWitness
