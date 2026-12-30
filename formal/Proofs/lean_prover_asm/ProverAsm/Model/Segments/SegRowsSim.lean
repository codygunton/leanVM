module

public import ProverAsm.Model.Segments.EmitSim
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.SegEmitsMore
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegWalk

/-!
# A segment's rows against the serial run's

`segRows_sim`: by `walkStepE_sim` (`EmitSim`), a segment's walk and the serial walk in lockstep with it (`segWalk_sim`) push the same emits.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {S Er α : Type}

/-- A walk's rows are unique. -/
theorem WalkRows.unique {I : Interp S Er} {row : S → α} {stop : Stop} {s : S} {rs rs' : List α}
    (h : WalkRows I row stop s rs) (h' : WalkRows I row stop s rs') : rs = rs' := by
  induction h generalizing rs' with
  | done hd =>
    cases h' with
    | done => rfl
    | next hh hr hs _ =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hr] at hd; cases hd
      · rw [hs] at he; cases he
  | next hh hr hs _ ih =>
    cases h' with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hr] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hw' =>
      rw [hs] at hs'; cases hs'
      rw [ih hw']

theorem ReachRows.reaches {I : Interp S Er} {row : S → α} {s t : S} {rs : List α}
    (h : ReachRows I row s t rs) : Reaches I s t := by
  induction h with
  | refl s => exact .refl s
  | step hh hs _ ih => exact .step hh hs ih

end

end ProverAsm.Model.Segments

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates walkStepE passEmit walkStep_eq_M
  walkStepE_of_M walkStepE_sim)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's rows are the serial walk's**: under a relation the serial memory simulates the
segment's machine by, the serial walk to the segment's stop (`segWalk_sim`) passes through states
whose emits are the segment's rows' emits, in order. -/
theorem segRows_sim [LawfulGPowTable T] {ctx : SegCtx T} {R : Mem T → SegMem T → Prop}
    (hS : Simulates (SegEsc ctx) R) {plan : Plan} {prog : LeanIsaProgram}
    (hsz : plan.prog.size ≤ maxIndex) {stop : Stop}
    {x y : WalkState T × SegOut} {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState}
    (hw : Walk (segInterp (T := T) plan) stop x (.ok (true, y)))
    (hy : ¬ SegEsc ctx (toSegMem y)) (hlim : d + y.2.1.steps ≤ maxSteps)
    {rs : List Execute.PassRow} (hrs : SegRows plan prog stop x rs) :
    ∀ {u : WalkState T}, R u.1 (toSegMem x) → u.2.1 = x.2.1.shift d bc →
      u.2.2 = pre ++ x.2.2.2 →
      WalkRows (execInterp plan) (memEmit plan prog) stop u (rs.map (·.emit)) := by
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at hw
  induction hw generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | @stopped x hh hrc =>
    cases hr
    intro u _ hrun _
    cases hrs with
    | done => exact .done (.inr (.inl (by rw [reached_shift plan stop _ u hrun]; exact hrc)))
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | @next x z res hh hrc hst hwz ih =>
    subst hr
    intro u hu hrun hks
    cases hrs with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hst] at he; cases he
    | @next _ z' rs' _ _ hst' hrs' =>
      rw [hst] at hst'; cases hst'
      obtain ⟨y', hw', hz, hz1⟩ := segStep_eq hst
      have hsteps := segWalk_steps hwz
      have hlt : d + x.2.1.steps < maxSteps := by
        have := (walkStepM_steps hw').1; omega
      have hE := walkStepE_of_M (prog := prog) hw'
      rcases walkStepE_sim hS (pre := pre) (d := d) (bc := bc) hsz hu hE hlt with he | ⟨u1, hu1, hr1⟩
      · exact absurd (segWalk_esc hS.esc hwz (hz ▸ he)) hy
      have hstep : walkStep plan u.2.2 u.1 u.2.1 = .ok (u1, z.2.1.shift d bc, pre ++ z.2.2.2) := by
        rw [← walkStep_eq_M, hrun, hks, ← Execute.walkStepE_fst plan prog, hu1]; rfl
      have hemit : memEmit plan prog u = (segPassRow plan prog x).emit := by
        show passEmit plan prog u.2.2 u.1 u.2.1 = passEmit plan prog x.2.2.2 (toSegMem x) x.2.1
        unfold passEmit
        rw [hrun, hks, hu1, hE]
      rw [List.map_cons, ← hemit]
      refine .next ?_ ?_ ?_ (ih hrs' rfl (u := (u1, z.2.1.shift d bc, pre ++ z.2.2.2))
        (hz ▸ hr1) rfl rfl)
      · show Execute.walkHead plan u.2.1 = _
        rw [hrun, walkHead_shift]; exact hh
      · rw [reached_shift plan stop _ u hrun]; exact hrc
      · show walkStep plan u.2.2 u.1 u.2.1 = _
        exact hstep

end

end ProverAsm.Model.Segments
