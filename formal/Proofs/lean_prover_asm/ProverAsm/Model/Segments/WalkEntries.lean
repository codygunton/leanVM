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

/-- **A walk that returns keeps the streams' entries.** -/
theorem walk_entries (plan : Plan) (stop : Execute.Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    ∀ {b : Bool} {m' : Mem T} {r' : Run} {ks' : Array KeccakState},
      walk plan stop ks m r = .ok (b, m', r', ks') → r'.entries = r.entries := by
  intro b m' r' ks' h
  rcases hh : walkHead plan r with e | hd
  · rw [walk, hh] at h; cases h
  cases hd
  · cases hs : plan.reached stop r
    · rcases hw : walkStep plan ks m r with e | ⟨m1, r1, ks1⟩
      · rw [walk] at h
        simp only [hh, hs, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i x hx; rw [hw] at hx; cases hx
      · have h1 := walkStep_steps hw
        rw [walk_eq_step hh hs, hw] at h
        have ih := walk_entries plan stop _ _ _ (by simpa [Except.bind] using h)
        exact ih.trans (walkStepM_entries ((walkStep_eq_M plan ks m r).trans hw))
    · rw [walk] at h
      simp only [hh, hs, ↓reduceIte] at h
      cases h
      rfl
  · rw [walk] at h
    simp only [hh] at h
    cases h
    rfl
termination_by maxSteps - r.steps
decreasing_by have := walkStep_steps hw; omega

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
