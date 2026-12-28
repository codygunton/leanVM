module

public import ProverAsm.Model.Segments.SegEmits

/-!
# The rows of a walk that reaches the program's end

`WalkRows.never_of_halt`: a walk that ends at the program's end has not stopped on its way, so its
rows are those of the walk with no stop.
-/

namespace ProverAsm.Model.Segments

public section

variable {S Er α : Type}

/-- **A walk to the program's end has the rows of the walk with no stop.** -/
theorem WalkRows.never_of_halt {I : Interp S Er} {row : S → α} {stop : Stop} {s t : S} {rs : List α}
    (h : WalkRows I row stop s rs) (hw : Walk I stop s (.ok (false, t))) :
    WalkRows I row .never s rs := by
  induction h with
  | done hd =>
    cases hw with
    | halt hh => exact .done (.inl (by rw [hh]; simp))
    | next hh hr hs _ =>
      rcases hd with hd | hd | ⟨e, hd⟩
      · exact absurd hh hd
      · rw [hr] at hd; cases hd
      · rw [hs] at hd; cases hd
  | next hh hr hs _ ih =>
    cases hw with
    | halt hh' => rw [hh] at hh'; cases hh'
    | next _ _ hs' hw' =>
      rw [hs] at hs'
      cases hs'
      exact .next hh rfl hs (ih hw')

end

end ProverAsm.Model.Segments
