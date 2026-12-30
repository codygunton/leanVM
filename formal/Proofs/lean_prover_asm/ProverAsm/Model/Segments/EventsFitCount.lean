module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Model.Segments.EventsFit
import ProverAsm.Heavy

/-!
# `eventsFit` from the number of hints

A hint of a valid input looks at no more than 65 cells (`hintReads_le`): `log2Ceil` at its `nbits`, 64 at most, and a pointer. So a valid input has `eventsFit` if no pc has more
than 16,519,104 hints (`eventsFit_of_length`), and so if its struct names no more hint records than that (`eventsFit_of_records`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Prover
open ProverAsm.Statement (Input ValidInput Encodes Areas Hint.Shaped hintList)
open ProverAsm.Model.Execute (destReads startReads)

public section

private theorem destReads_le : ∀ b, destReads b ≤ 1
  | .stack _ => Nat.zero_le _
  | .heap _ => Nat.le_refl _

private theorem startReads_le : ∀ o, startReads o ≤ 1
  | none => Nat.zero_le _
  | some _ => Nat.le_refl _

/-- **A hint of a compiled shape looks at 65 cells at most.** -/
theorem hintReads_le (h : Exec.Hint) (hs : Hint.Shaped h) : hintReads h ≤ 65 := by
  cases h with
  | log2Ceil b _ _ _ => exact Nat.add_le_add hs (destReads_le b)
  | bitDecompose _ b _ => exact Nat.le_trans (Nat.add_le_add_right (destReads_le b) 1) (by decide)
  | bitDecomposeExp _ b _ => exact Nat.le_trans (Nat.add_le_add_right (destReads_le b) 1) (by decide)
  | digitDecomposeExp _ d _ _ _ _ c =>
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (destReads_le d) (startReads_le c)) 1) (by decide)
  | windowsExp _ d _ _ _ _ => exact Nat.le_trans (Nat.add_le_add_right (destReads_le d) 1) (by decide)
  | _ => first | exact Nat.zero_le _ | exact Nat.le_add_left 1 64

private theorem sum_le {l : List Exec.Hint} (h : ∀ k ∈ l, Hint.Shaped k) : (l.map hintReads).sum ≤ 65 * l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have h1 := hintReads_le a (h a List.mem_cons_self)
    have h2 := ih fun k hk ↦ h k (List.mem_cons_of_mem _ hk)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **A valid input with at most 16,519,104 hints at each pc has `eventsFit`.** -/
theorem eventsFit_of_length {x : Input} (hv : ValidInput x) (h : ∀ e ∈ x.adv.hints, e.2.length ≤ 16519104) : eventsFit x.adv = true :=
  List.all_eq_true.2 fun e he ↦ decide_eq_true (by
    have h1 := sum_le fun k hk ↦ (hv.2.2.1 e he).2 k hk
    have h2 := h e he
    omega)

private theorem length_le_hintList {hs : List (Nat × List Exec.Hint)} {e : Nat × List Exec.Hint} (he : e ∈ hs) : e.2.length ≤ (hintList hs).length := by
  induction hs with
  | nil => cases he
  | cons a t ih =>
    rw [hintList, List.flatMap_cons, List.length_append, List.length_map]
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih he) (Nat.le_add_left ..)

/-- **A valid input whose struct names at most 16,519,104 hint records has `eventsFit`.** `A`: the areas that spell `x` (`InputAt`). -/
theorem eventsFit_of_records {x : Input} {A : Areas} (hv : ValidInput x) (hE : Encodes x A) (h : A.hints.length ≤ 16519104) : eventsFit x.adv = true :=
  eventsFit_of_length hv fun e he ↦ by
    obtain ⟨-, ⟨hs, hp, -, ⟨hl, -⟩, -⟩, -⟩ := hE
    by_cases h0 : e.2 = []
    · rw [h0]
      exact Nat.zero_le _
    · have hm : e ∈ hs := hp.mem_iff.2 (List.mem_filter.2 ⟨he, by simpa using h0⟩)
      have := length_le_hintList hm
      omega

end

#guard_axioms hintReads_le
#guard_axioms eventsFit_of_length
#guard_axioms eventsFit_of_records

end ProverAsm.Model.Segments
