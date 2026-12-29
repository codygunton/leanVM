module

public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.SegWalk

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

open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates SimS Machine MachineM Fault Op runOpE stepAtE
  walkStepE passEmit keccakWriteE emitBase stepEmit walkEmits walkHead)

@[expose] public section

/-! ## The rows of a walk -/

section Rows

variable {S Er α : Type}

/-- **A walk's result is unique.** -/
theorem Walk.det {I : Interp S Er} {stop : Stop} {s : S} {r r' : Except Er (Bool × S)}
    (h : Walk I stop s r) (h' : Walk I stop s r') : r = r' := by
  induction h generalizing r' with
  | halt hh => cases h' <;> simp_all
  | fault hh => cases h' <;> simp_all
  | stopped hh hr => cases h' <;> simp_all
  | fail hh hr hs => cases h' <;> simp_all
  | next hh hr hs _ ih =>
    cases h' with
    | halt hh' => rw [hh] at hh'; cases hh'
    | fault hh' => rw [hh] at hh'; cases hh'
    | stopped _ hr' => rw [hr] at hr'; cases hr'
    | fail _ _ hs' => rw [hs] at hs'; cases hs'
    | next _ _ hs' hw' => rw [hs] at hs'; cases hs'; exact ih hw'

end Rows

/-! ## A segment's rows -/

section Seg

variable {T : Type} [GPowTable T] [SharedGPowTable T]

end Seg

end

end ProverAsm.Model.Segments

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## A simulation keeps the emits -/



end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates walkStepE passEmit walkStep_eq_M
  walkStepE_of_M)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

end

end ProverAsm.Model.Segments
