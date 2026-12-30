module

public import ProverAsm.Model.Segments.E3Facts
import ProverAsm.Heavy

/-!
# The stream that the predicted loop pops

`prep_stream`: it is one of the streams at the dispatch's start: `predict` asks that its cursor moves by one in an iteration.
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (WalkState Plan GPowTable)

public section

/-- `predict` gives a stream that has a cursor in both iterations. -/
theorem predict_stream {A : Type} {pc stream : Nat} {at1 : Start} {len : Nat} {at2 : Start} {args : Option (List A)} {p : Prediction A}
    (h : predict pc stream at1 len at2 args = some p) : p.stream < p.dcur.length := by
  unfold predict at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rename_i hs
        rcases args with _ | args
        · cases h
        · simp only [Option.map_some, Option.some.injEq] at h
          rw [← h]
          have h1 : (List.zipWith (· - ·) at2.cursors at1.cursors).getD stream 0 = 1 := by
            by_contra hne
            exact hs (.inl hne)
          by_contra hge
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
          cases h1

variable {T : Type} [GPowTable T] {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg} {n : Nat}

/-- **The loop's stream is one of the dispatch start's.** -/
theorem prep_stream (hq : prep (execDriver plan) threads s (.ready p n v)) :
    p.stream < min v.2.1.streams.size (min p.at2.cursors.length p.dcur.length) := by
  unfold prep at hq
  split at hq
  · exact hq.elim
  · rcases walkThen_cases hq with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, -, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, hwu, hu⟩
    · cases he
    · cases hu
    split at hu
    · cases hu
    · rename_i p' hp
      split at hu
      · cases hu
      · rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', hr, hk, -⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            obtain ⟨hat2, hdcur⟩ := predict_cursors hp
            have hs := predict_stream hp
            have huv := congrArg Array.size (reaches_entries hr)
            simp only [Execute.Run.entries, Array.size_map] at huv
            rw [hdcur, List.length_zipWith] at hs
            simp only [List.length_zipWith, hat2, hdcur, Driver.startOf, execDriver, execInterp, Execute.interpCursors, Array.length_toList, Array.size_map] at hs ⊢
            omega
          · cases hk

end

#guard_axioms prep_stream

end ProverAsm.Model.Segments
