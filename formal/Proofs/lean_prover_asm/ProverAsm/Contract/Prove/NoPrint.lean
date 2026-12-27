module

public import Bridge.ProverAsm.Statement.Layout
import ProverAsm.Heavy

/-!
# A legal input holds no print hint

The shim turns a hint record of kind `15` into `RHint::Print` (`rustc_prover/shim/src/lib.rs`), and the executor prints
for it. `Encodes`, the part of `InputAt` that relates the records to the input, gives each record the kind of a `Hint`
(`hintKind`), and each of these is below `15`. So a call on a legal input reaches no print by a hint (`no_print`).
-/

namespace ProverAsm.Contract.Prove

open ProverAsm.Statement
open LeanVM LeanVM.Semantics LeanVM.Arithmetization LeanVM.Prover.Exec

@[expose] public section

/-- No hint has the kind `15`. -/
theorem hintKind_lt (h : Hint) : hintKind h < 15 := by
  cases h <;> exact Nat.le_of_ble_eq_true rfl

/-- **Each hint record of a legal input has a kind below `15`**, the kind of `RHint::Print`. -/
theorem no_print {x : Input} {A : Areas} (h : Encodes x A) : ∀ r ∈ A.hints, ∃ k, r[1]? = some k ∧ k < 15 := by
  obtain ⟨-, ⟨hs, -, -, ⟨hlen, hp⟩, -⟩, -⟩ := h
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < (hintList hs).length := by rw [← hlen]; exact hi
  obtain ⟨p, -, -, -, e⟩ := hp i hi hi'
  exact ⟨hintKind (hintList hs)[i].2, (congrArg (·[1]?) e).trans rfl, hintKind_lt _⟩

end

#guard_axioms no_print

end ProverAsm.Contract.Prove
