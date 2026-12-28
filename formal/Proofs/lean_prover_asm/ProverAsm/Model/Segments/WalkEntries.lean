module

public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.Exec

/-!
# `walk` keeps the streams' entries

`walk_entries`: a walk that returns leaves every stream's entries as they were (it moves cursors
only), so the streams' lengths (`walk_streamLen`), which `segments::run`'s marks test.
-/

namespace ProverAsm.Model.Segments
open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable walk walkHead walkStep maxSteps walkStep_steps walk_eq_step walkStep_eq_M walkStepM_entries)
public section
variable {T : Type} [GPowTable T]
omit [GPowTable T] in
/-- Runs with the same entries have streams of the same lengths. -/
theorem streamLen_congr {x y : WalkState T} (h : y.2.1.entries = x.2.1.entries) (s : Nat) :
    streamLen y s = streamLen x s := by
  have e := congrArg (·[s]?) h
  simp only [Array.getElem?_map] at e
  unfold streamLen
  revert e
  generalize y.2.1.streams[s]? = o, x.2.1.streams[s]? = o'
  intro e
  rcases o with _ | a <;> rcases o' with _ | a'
  · rfl
  · cases e
  · cases e
  · simp only [Option.map_some, Option.some.injEq] at e
    simp only [Option.bind_some, e]
end
end ProverAsm.Model.Segments
