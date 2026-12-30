module

public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Witness.Tables.Entries

/-!
# The rows a walk pushes, and a segment's against the serial run's

Each pass of `walk` pushes one row (`ProverAsm.Model.Execute.EmitM`): its emit, with the access
counts and the bytecode counts it reads, as the machine holds them before the pass (`PassRow`).
`WalkRows I row stop s rs`: the walk of the interpreter `I` from `s` to `stop` passes through the
states whose rows are `rs`, in order, `row` giving a state's.

* A segment's rows (`SegRows`): a pass's emit (`passEmit` on the segment's machine), the counts a
  segment's `bump` returns (`segCnt`: an own cell's in place, any other's in the overlay or as the
  overlay would enter it), and the segment's own bytecode counts.
* A serial walk's emits (`WalkRows` of `execInterp` with `stepEmit`) are `walkEmits`
  (`walkRows_walkEmits`).
* `walkStepE_sim`: under a simulation (`Simulates`), the simulating pass has the simulated pass's
  emit; `segRows_sim` lifts it to a segment's walk against the serial walk, as `segWalk_sim`.
-/

namespace ProverAsm.Model.Segments
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM walkStep walkStepM_steps maxSteps maxIndex Simulates SimS Machine MachineM Fault Op runOpE stepAtE walkStepE passEmit keccakWriteE emitBase stepEmit walkEmits walkHead)
@[expose] public section
section Rows
variable {S Er α : Type}
/-- **Every walk has rows**: those of the states it passes through. -/
theorem Walk.rows {I : Interp S Er} (row : S → α) {stop : Stop} {s : S} {r : Except Er (Bool × S)}
    (h : Walk I stop s r) : ∃ rs, WalkRows I row stop s rs := by
  induction h with
  | halt hh => exact ⟨[], .done (.inl (by rw [hh]; simp))⟩
  | fault hh => exact ⟨[], .done (.inl (by rw [hh]; simp))⟩
  | stopped _ hr => exact ⟨[], .done (.inr (.inl hr))⟩
  | fail _ _ hs => exact ⟨[], .done (.inr (.inr ⟨_, hs⟩))⟩
  | next hh hr hs _ ih =>
    obtain ⟨rs, hrs⟩ := ih
    exact ⟨_, .next hh hr hs hrs⟩
theorem ReachRows.trans {I : Interp S Er} {row : S → α} {s t u : S} {rs rs' : List α}
    (h : ReachRows I row s t rs) (h' : ReachRows I row t u rs') : ReachRows I row s u (rs ++ rs') := by
  induction h with
  | refl => exact h'
  | step hh hs _ ih => exact .step hh hs (ih h')
theorem Reaches.rows {I : Interp S Er} (row : S → α) {s t : S} (h : Reaches I s t) :
    ∃ rs, ReachRows I row s t rs := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step hh hs _ ih => obtain ⟨rs, h⟩ := ih; exact ⟨_, .step hh hs h⟩
/-- A walk that stopped at `t` passes, from `s` to `t`, through the states of its rows. -/
theorem WalkRows.reach {I : Interp S Er} {row : S → α} {stop : Stop} {s t : S} {rs : List α}
    (hw : Walk I stop s (.ok (true, t))) (h : WalkRows I row stop s rs) : ReachRows I row s t rs := by
  generalize hr : (Except.ok (true, t) : Except Er (Bool × S)) = r at hw
  induction hw generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | stopped hh hrc =>
    cases hr
    cases h with
    | done => exact .refl _
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | next hh hrc hs _ ih =>
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'; cases hs'
      exact .step hh hs (ih hrs hr)
end Rows
end
end ProverAsm.Model.Segments
