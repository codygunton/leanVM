module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: every relocated table at the relocated window

One `decide +kernel` per list of `proverRelro` (`RelAt`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem rel_proverRelro0 : ∀ t ∈ proverRelro0, RelAt t := by decide +kernel

theorem rel_proverRelro1 : ∀ t ∈ proverRelro1, RelAt t := by decide +kernel

theorem rel_proverRelro2 : ∀ t ∈ proverRelro2, RelAt t := by decide +kernel

theorem rel_proverRelro3 : ∀ t ∈ proverRelro3, RelAt t := by decide +kernel

theorem rel_proverRelro4 : ∀ t ∈ proverRelro4, RelAt t := by decide +kernel

/-- Every relocated table is at the relocated window. -/
theorem relro_at : ∀ t ∈ proverRelro, RelAt t := by
  rw [proverRelro, List.forall_mem_flatten]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨rel_proverRelro0, rel_proverRelro1, rel_proverRelro2, rel_proverRelro3, rel_proverRelro4⟩

end ProverAsm.Witness.EntryImg

end
