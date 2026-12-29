module

public import ProverAsm.Model.Segments.SegRowsSim
public import ProverAsm.Model.Segments.Bisim
public import ProverAsm.Model.Execute.EmitMem
public import ProverAsm.Model.Execute.EmitMatch

/-!
# The serial run's emits, piece by piece

The serial run's emits are `walkEmits` to `Stop::Never` (`ProverAsm.Model.Execute.Emit`). The run
with segments walks the serial run in pieces (`ProverAsm.Model.Segments.Serial`); a piece's rows
(`ReachRows` by `stepRow`) are a prefix of the serial emits (`reachRows_walkEmits`), and a walk
that halts has the serial emits as its rows (`walkRows_halt`).

A segment's rows are matched by serial passes' `memEmit` (`segRows_sim`), the emit the generic
interpreter reads; on a state the statement's run tracks it is `stepEmit`'s (`memEmit_eq_stepRow`),
so along a tracked serial piece the two rows agree (`ReachRows.toStep`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStep
  walkHead interpHead interpStep stepEmit walkEmits walkEmits_eq_step GInj Arms PlanRel StRelG
  MemRel hintStep passEmit_mem Sim Sim')

@[expose] public section

variable {T : Type} [GPowTable T]

/-- The emit `walk::<Mem>` pushes for a pass from `x` (`stepEmit`). -/
def stepRow (plan : Plan) (prog : LeanIsaProgram) (x : WalkState T) : Trace.Emit :=
  stepEmit plan prog x.1 x.2.1

/-- **A serial piece's rows are a prefix of the serial emits.** -/
theorem reachRows_walkEmits {plan : Plan} {prog : LeanIsaProgram} {x t : WalkState T}
    {rs : List Trace.Emit} (h : ReachRows (execInterp plan) (stepRow plan prog) x t rs) :
    walkEmits plan prog .never x.2.2 x.1 x.2.1 = rs ++ walkEmits plan prog .never t.2.2 t.1 t.2.1 := by
  induction h with
  | refl => rfl
  | @step x t u rs hh hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    rw [walkEmits_eq_step (prog := prog) hh (by unfold Plan.reached; split <;> rfl) hs', ih]
    rfl

/-- **A walk that halts has the serial emits as its rows.** -/
theorem walkRows_halt {plan : Plan} {prog : LeanIsaProgram} {stop : Stop} {x t : WalkState T}
    (hw : Walk (execInterp plan) stop x (.ok (false, t))) {rs : List Trace.Emit}
    (h : WalkRows (execInterp plan) (stepRow plan prog) stop x rs) :
    walkEmits plan prog .never x.2.2 x.1 x.2.1 = rs := by
  generalize hr : (Except.ok (false, t) : Except ExecError (Bool × WalkState T)) = r at hw
  induction hw generalizing rs with
  | @halt x hh =>
    cases h with
    | done => rw [walkEmits]; simp only [show walkHead plan x.2.1 = .ok true from hh]
    | next hh' _ _ _ => rw [hh] at hh'; cases hh'
  | fault => cases hr
  | stopped => cases hr
  | fail => cases hr
  | @next x z res hh hrc hs _ ih =>
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'; cases hs'
      have hs2 : walkStep plan x.2.2 x.1 x.2.1 = .ok (z.1, z.2.1, z.2.2) := hs
      rw [walkEmits_eq_step (prog := prog) hh (by unfold Plan.reached; split <;> rfl) hs2,
        ih hrs hr]
      rfl

variable [LawfulGPowTable T] {names : Array String} {C : Exec.Ctx} {plan : Plan}

/-- **On a tracked state, the generic interpreter's emit is `stepEmit`'s**: the hints leave a
memory the statement's relates, so no word past `used`. -/
theorem memEmit_eq_stepRow (hg : GInj) (hP : PlanRel names plan C) {prog : LeanIsaProgram}
    [SharedGPowTable T] {x t : WalkState T} {s : Exec.St} (h : StRelG names C x.1 x.2.1 s)
    (hpc : x.2.1.pc < plan.prog.size) (hs : interpStep plan x = .ok t) :
    memEmit plan prog x = stepRow plan prog x := by
  have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok t := hs
  refine passEmit_mem hs' fun m1 r1 hh ↦ ?_
  have hF := Execute.hintsFold_sim (C := C) hg hP.names (hP.hints x.2.1.pc hpc) h
  rw [hh] at hF
  unfold Sim' Sim at hF
  split at hF
  · obtain ⟨y, hy, hr⟩ := hF
    cases hy
    exact hr.1.mem.zeroAbove
  · rcases hF with ⟨e, he⟩ | ⟨_, _, ⟨⟩⟩
    cases he

end

end ProverAsm.Model.Segments
