module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: the constants (`proverConstants`, in its ten lists) and the relative words' targets (`proverRelroTargets`) at the read-only window

One `decide +kernel` per named list (`RoAt`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem ro_proverConstants0 : ∀ t ∈ proverConstants0, RoAt t := by decide +kernel

theorem ro_proverConstants1 : ∀ t ∈ proverConstants1, RoAt t := by decide +kernel

theorem ro_proverConstants2 : ∀ t ∈ proverConstants2, RoAt t := by decide +kernel

theorem ro_proverConstants3 : ∀ t ∈ proverConstants3, RoAt t := by decide +kernel

theorem ro_proverConstants4 : ∀ t ∈ proverConstants4, RoAt t := by decide +kernel

theorem ro_proverConstants5 : ∀ t ∈ proverConstants5, RoAt t := by decide +kernel

theorem ro_proverConstants6 : ∀ t ∈ proverConstants6, RoAt t := by decide +kernel

theorem ro_proverConstants7 : ∀ t ∈ proverConstants7, RoAt t := by decide +kernel

theorem ro_proverConstants8 : ∀ t ∈ proverConstants8, RoAt t := by decide +kernel

theorem ro_proverConstants9 : ∀ t ∈ proverConstants9, RoAt t := by decide +kernel

theorem ro_proverRelroTargets0 : ∀ t ∈ proverRelroTargets0, RoAt t := by decide +kernel

theorem ro_proverConstants : ∀ t ∈ proverConstants, RoAt t := by
  rw [proverConstants, List.forall_mem_flatten]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ro_proverConstants0, ro_proverConstants1, ro_proverConstants2, ro_proverConstants3, ro_proverConstants4, ro_proverConstants5, ro_proverConstants6, ro_proverConstants7, ro_proverConstants8, ro_proverConstants9⟩

theorem ro_proverRelroTargets : ∀ t ∈ proverRelroTargets, RoAt t := by
  rw [proverRelroTargets, List.forall_mem_flatten]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ro_proverRelroTargets0

end ProverAsm.Witness.EntryImg

end
