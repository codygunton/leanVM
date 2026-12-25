module

public import ProverAsm.Witness.EntryImg.Secs

/-!
# The joint witness: the constants (`proverConstants`, in its eleven lists) and the relative words' targets (`proverRelroTargets`)

One `decide +kernel` per named list (`RoIn`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open ProverAsm.Statement ProverAsm.Statement.X64

theorem ro_proverConstants0 : ∀ t ∈ proverConstants0, RoIn t := by decide +kernel

theorem ro_proverConstants1 : ∀ t ∈ proverConstants1, RoIn t := by decide +kernel

theorem ro_proverConstants2 : ∀ t ∈ proverConstants2, RoIn t := by decide +kernel

theorem ro_proverConstants3 : ∀ t ∈ proverConstants3, RoIn t := by decide +kernel

theorem ro_proverConstants4 : ∀ t ∈ proverConstants4, RoIn t := by decide +kernel

theorem ro_proverConstants5 : ∀ t ∈ proverConstants5, RoIn t := by decide +kernel

theorem ro_proverConstants6 : ∀ t ∈ proverConstants6, RoIn t := by decide +kernel

theorem ro_proverConstants7 : ∀ t ∈ proverConstants7, RoIn t := by decide +kernel

theorem ro_proverConstants8 : ∀ t ∈ proverConstants8, RoIn t := by decide +kernel

theorem ro_proverConstants9 : ∀ t ∈ proverConstants9, RoIn t := by decide +kernel

theorem ro_proverConstants10 : ∀ t ∈ proverConstants10, RoIn t := by decide +kernel

theorem ro_proverRelroTargets0 : ∀ t ∈ proverRelroTargets0, RoIn t := by decide +kernel

theorem ro_proverConstants : ∀ t ∈ proverConstants, RoIn t := by
  rw [proverConstants, List.forall_mem_flatten]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ro_proverConstants0, ro_proverConstants1, ro_proverConstants2, ro_proverConstants3, ro_proverConstants4, ro_proverConstants5, ro_proverConstants6, ro_proverConstants7, ro_proverConstants8, ro_proverConstants9,
    ro_proverConstants10⟩

theorem ro_proverRelroTargets : ∀ t ∈ proverRelroTargets, RoIn t := by
  rw [proverRelroTargets, List.forall_mem_flatten]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ro_proverRelroTargets0

end ProverAsm.Witness.EntryImg

end
