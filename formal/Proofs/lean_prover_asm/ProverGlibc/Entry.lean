module

public import ProverGlibc.Block
import ProverAsm.Heavy

/-!
# The entry of a library function

A library built for indirect-branch tracking starts each function with `endbr64`; Debian's 2.41 does not. The proofs are of the body that follows, so that they serve both. `enter`: from the
function's names to the body.
-/

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `endbr64`. -/
def endbr : Directive := .instr (.regular .W64 .W64 .endbr64)

/-- What may stand before a function's body: its names, and `endbr64` or nothing. -/
def IsEntry (names : List Label) (pre : List Directive) : Prop := pre = names.map .label ∨ pre = names.map .label ++ [endbr]

end

public section

variable [Host]

/-- The labels at one place have one address. -/
theorem addrOf_labels : ∀ {names : List Label} {k j : Nat}, (names.map Kraken.Directive.label).IsInfixAt Host.prog k → j ≤ names.length → Host.addrOf (k + j) = Host.addrOf k
  | _, _, 0, _, _ => rfl
  | [], _, j + 1, _, hj => absurd hj (by simp)
  | l :: ls, k, j + 1, h, hj => by
    have h0 : Host.prog[k]? = some (.label l) := h.cons.1
    have h1 : Host.addrOf (k + 1) = Host.addrOf k := (Host.addrOf_succ h0).trans (by
      have : Host.layout.size k = 0 := by unfold Kraken.Layout.size; rw [h0]
      rw [this]; exact Int64.add_zero _)
    rw [← h1, show k + (j + 1) = k + 1 + j by omega]
    exact addrOf_labels h.cons.2 (Nat.le_of_succ_le_succ hj)

/-- The code after a prefix is placed after it. -/
theorem placed_after {pre code : List Directive} {k : Nat} (h : Placed (pre ++ code) k) : Placed code (k + pre.length) := by
  refine ⟨h.1.append.2, fun j hj ↦ ?_⟩
  have := h.2 (pre.length + j) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  unfold labelFirst at this ⊢
  split at this
  · next l hl => rw [hl]; dsimp only; rw [Nat.add_assoc]; exact this
  · trivial

/-- **From a function's name to its body.** -/
theorem enter {names : List Label} {pre code : List Directive} {k : Nat} (hpre : IsEntry names pre) (h : Placed (pre ++ code) k) :
    Placed code (k + pre.length) ∧ (∀ l ∈ names, Kraken.label! l = Host.addrOf k) ∧
      ∀ {R : MachineState → Prop} {m : MachineData}, Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + pre.length)⟩ → Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ := by
  have hl : (names.map Kraken.Directive.label).IsInfixAt Host.prog k := by
    rcases hpre with rfl | rfl
    · exact h.1.append.1
    · exact h.1.append.1.append.1
  refine ⟨placed_after h, fun l hm ↦ ?_, fun {R m} hR ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    rw [← addrOf_labels hl (Nat.le_of_lt hj)]
    refine h.label (j := j) ?_
    rcases hpre with rfl | rfl <;> simp [List.getElem?_append, hj]
  · have hz := addrOf_labels hl (Nat.le_refl _)
    rcases hpre with rfl | rfl
    · rw [List.length_map, hz] at hR
      exact hR
    · have hd : [endbr].IsInfixAt Host.prog (k + names.length) := by
        have := h.1.append.1.append.2
        rwa [List.length_map] at this
      rw [← hz]
      refine Eventually.bind (Host.eventually_of_interp hd (post := fun s ↦ s = ⟨m, Host.addrOf (k + names.length + 1)⟩) rfl) ?_
      rintro _ rfl
      rw [List.length_append, List.length_map, List.length_singleton, ← Nat.add_assoc] at hR
      exact hR

end

end ProverGlibc
