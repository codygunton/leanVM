module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit

/-!
# `segments::run`'s loop makes progress (the model)

A pass that comes back to the loop's head has taken steps: `Walk` stops at `Stop::First` in a state whose
marked stream has popped nothing, and the tests before a dispatch (`prep`) first walk to a state where it
has popped one entry (`prep_first`). A merge only adds steps (`dispatch_steps`). With `CountsBy`'s bound
(`steps ≤ maxSteps`), `maxSteps - steps` is the loop's measure.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Execute (WalkState Plan walkStep walkStep_steps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

public section

/-- A walk that stopped is at a state that meets the stop. -/
theorem walk_reached {S E : Type} {I : Interp S E} {stop : Stop} {s t : S}
    (h : Walk I stop s (.ok (true, t))) : reached I stop t = true := by
  generalize hr : (Except.ok (true, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | stopped _ h => cases hr; exact h
  | fail => cases hr
  | next _ _ _ _ ih => exact ih hr

/-- **The tests before a dispatch start with a walk** to the state where the marked stream popped one
entry; what follows is the serial run's from there. -/
theorem prep_first {S E C A : Type} {D : Driver S E C A} {threads : Nat} {s : S} {q : Prep S E A}
    (h : prep D threads s q) : ∃ st, D.mark (D.pc s) = some st ∧
      ((∃ e, q = .exit (.err e)) ∨ (∃ t, q = .exit (.brk t)) ∨
        ∃ t, Walk D.toInterp (.at (D.pc s) st 1) s (.ok (true, t)) ∧ PrepSerial D.toInterp t q) := by
  unfold prep at h
  split at h
  · exact h.elim
  · rename_i st hst
    refine ⟨st, hst, ?_⟩
    rcases walkThen_cases h with h | h | ⟨t, hw, ht⟩
    · exact .inl h
    · exact .inr (.inl h)
    refine .inr (.inr ⟨t, hw, ?_⟩)
    dsimp only at ht
    split at ht
    · subst ht; exact .refl t
    refine walkThen_serial (fun u q hu ↦ ?_) ht
    split at hu
    · subst hu; exact .refl u
    · split at hu
      · subst hu; exact .refl u
      · refine checks_serial (fun v q hv ↦ ?_) _ u q hu
        split at hv
        · subst hv; exact .refl v
        · subst hv; exact .refl v

/-- The serial run stays or takes steps. -/
theorem reaches_eq_or_lt {plan : Plan} {x t : WalkState GPow} (h : Reaches (execInterp plan) x t) :
    x = t ∨ x.2.1.steps < t.2.1.steps := by
  cases h with
  | refl => exact .inl rfl
  | @step _ y _ _ hs h =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (y.1, y.2.1, y.2.2) := hs
    have h1 := (walkStep_steps hs').1
    have h2 := Merge.reaches_steps (plan := plan) h
    exact .inr (by omega)

/-- **From a marked state the tests take a step**: `u`, where a pass goes on without a dispatch or where
its dispatch starts, has more steps. -/
theorem prep_steps {plan : Plan} {threads : Nat} {s t u : WalkState GPow} {q : Prep (WalkState GPow) _ _}
    (hw : Walk (execDriver plan).toInterp .first s (.ok (true, t))) (h : prep (execDriver plan) threads t q)
    (hq : q = .exit (.cont u) ∨ ∃ p n, q = .ready p n u) : s.2.1.steps < u.2.1.steps := by
  have h0 := Merge.reaches_steps (plan := plan) hw.reaches
  obtain ⟨st, hst, hc⟩ := prep_first h
  obtain ⟨y, hy, hs⟩ : ∃ y, Walk (execDriver plan).toInterp (.at ((execDriver plan).pc t) st 1) t
      (.ok (true, y)) ∧ Reaches (execDriver plan).toInterp y u := by
    rcases hc with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨y, hy, hs⟩
    · rcases hq with hq | ⟨p, n, hq⟩ <;> cases hq
    · rcases hq with hq | ⟨p, n, hq⟩ <;> cases hq
    · refine ⟨y, hy, ?_⟩
      rcases hq with rfl | ⟨p, n, rfl⟩ <;> exact hs
  have h1 := Merge.reaches_steps (plan := plan) hs
  rcases reaches_eq_or_lt (plan := plan) hy.reaches with e | h2
  · exfalso
    have ha := walk_reached hw
    have hb := walk_reached hy
    rw [← e] at hb
    unfold reached at ha hb
    simp only [hst, Bool.and_eq_true, beq_iff_eq] at ha hb
    exact absurd (ha.2.symm.trans hb.2) (by decide)
  · omega

/-- A merge only adds steps. -/
theorem mergeAll_steps {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {gs : List SegOut} {c : Nat} {w w' : WalkState GPow},
      mergeAll (segMachine plan) p bs segs c w gs = some w' → w.2.1.steps ≤ w'.2.1.steps
  | [], _, _, _, hm => by
    cases hm
    exact Nat.le_refl _
  | g :: gs, c, w, w', hm => by
    unfold mergeAll at hm
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    have h3 : segMerge w g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some w1 := h1
    obtain ⟨m1, -, -, -, -, -, -, rfl⟩ := segMerge_some h3
    exact Nat.le_trans (Nat.le_add_right _ _) (mergeAll_steps h2)

/-- **A merged dispatch keeps the steps taken before it.** -/
theorem dispatch_steps {plan : Plan} {p : Prediction Arg} {bs : List Nat} {y w : WalkState GPow}
    (hd : Dispatch (segMachine plan) p bs y (some w)) : y.2.1.steps ≤ w.2.1.steps := by
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    have h1 : s'.2 = y.2 := (runSegs_get hr).1
    have h2 := mergeAll_steps hm
    rw [h1] at h2
    exact h2

end

#guard_axioms prep_steps
#guard_axioms dispatch_steps

end ProverX64V3Clmul.Execute.SegRun.Top
