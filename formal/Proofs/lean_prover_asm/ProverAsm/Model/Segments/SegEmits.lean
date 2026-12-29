module

public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Execute.EmitM

/-!
# The rows a walk pushes, and a segment's against the serial run's

Each pass of `walk` pushes one row (`ProverAsm.Model.Execute.EmitM`): its emit, with the access
counts and the bytecode counts it reads, as the machine holds them before the pass (`PassRow`).
`WalkRows I row stop s rs`: the walk of the interpreter `I` from `s` to `stop` passes through the
states whose rows are `rs`, in order, `row` giving a state's.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates SimS Machine MachineM Fault Op
  runOpE stepAtE walkStepE passEmit keccakWriteE emitBase stepEmit walkEmits walkHead)

@[expose] public section

/-! ## The rows of a walk -/

section Rows

variable {S Er α : Type}

/-- **The rows of a walk**: the walk of `I` from `s` to `stop` passes through states whose rows,
by `row`, are `rs`, in order. -/
inductive WalkRows (I : Interp S Er) (row : S → α) (stop : Stop) : S → List α → Prop
  /-- The walk ends at `s`: it halts, fails, stops, or its pass fails. -/
  | done {s : S} : (I.head s ≠ .ok false ∨ reached I stop s = true ∨ ∃ e, I.step s = .error e) →
      WalkRows I row stop s []
  /-- A pass from `s` to `t`, its row `row s`. -/
  | next {s t : S} {rs : List α} : I.head s = .ok false → reached I stop s = false →
      I.step s = .ok t → WalkRows I row stop t rs → WalkRows I row stop s (row s :: rs)

/-- **The rows of a serial piece**: from `s` to `t` the walk of `I` passes through states whose rows,
by `row`, are `rs`, in order. -/
inductive ReachRows (I : Interp S Er) (row : S → α) : S → S → List α → Prop
  | refl (s : S) : ReachRows I row s s []
  | step {s t u : S} {rs : List α} : I.head s = .ok false → I.step s = .ok t →
      ReachRows I row t u rs → ReachRows I row s u (row s :: rs)

end Rows

/-! ## A segment's rows -/

section Seg

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- The count a segment's `bump` of cell `c` returns (`segments.rs:659`): an own cell's in place,
any other's in the overlay, or as the overlay would enter it. -/
def segCnt (y : SegMem T) (c : Nat) : Nat := (y.slot c).1.count

/-- **The row a segment's pass pushes**: its emit, the counts the segment's `bump` returns, and the
segment's own bytecode counts (`Run::new`'s, zero at its start), before the pass. -/
def segPassRow (plan : Plan) (prog : LeanIsaProgram) (x : WalkState T × SegOut) :
    Execute.PassRow :=
  ⟨passEmit plan prog x.2.2.2 (toSegMem x) x.2.1, segCnt (toSegMem x), x.2.1.bytecodeCount⟩

/-- **A segment's rows**: those of the passes of its walk to `stop` from `x`. -/
abbrev SegRows (plan : Plan) (prog : LeanIsaProgram) (stop : Stop) (x : WalkState T × SegOut)
    (rs : List Execute.PassRow) : Prop :=
  WalkRows (segInterp plan) (segPassRow plan prog) stop x rs

end Seg

end

end ProverAsm.Model.Segments

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM walkStep walkStepM_steps maxSteps maxIndex Simulates walkStepE passEmit walkStep_eq_M walkStepE_of_M)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- The emit of a serial pass from the walk's state. -/
def memEmit (plan : Plan) (prog : LeanIsaProgram) (u : WalkState T) : Trace.Emit :=
  passEmit plan prog u.2.2 u.1 u.2.1

end

end ProverAsm.Model.Segments
