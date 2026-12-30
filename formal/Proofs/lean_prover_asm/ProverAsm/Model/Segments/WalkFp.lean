module

public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Heavy

/-!
# `walk` keeps `fp` below `MAX_CELLS`

`walk_fp`: a walk that starts with `fp < MAX_CELLS` and returns ends with `fp < MAX_CELLS`. Only a taken `JUMP`
changes `fp`, to a logarithm the g-power table finds below `MAX_CELLS` (`logBelow_lt`, true of any table, sound
or not). So `g_grow(max(pc + 2, fp))` stays below `MAX_INDEX`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics
open ProverAsm.Model.Hints (GPow)
open Machine (gLogOrS)

public section

/-- **An exponent `log_below` returns is below its bound.** -/
theorem logBelow_lt {t : GPow} {x : K} {b k : Nat} (h : (t.logBelow x b).1 = some k) : k < b := by
  unfold ProverAsm.Model.Hints.GPow.logBelow at h
  cases hl : t.lookup x with
  | none =>
    rw [hl, Option.elim_none] at h
    have h' : t.findBelow x b = some k := h
    rw [ProverAsm.Model.Hints.GPow.findBelow, Option.filter_eq_some_iff] at h'
    exact of_decide_eq_true h'.2
  | some j =>
    rw [hl, Option.elim_some] at h
    have h' : (some j).filter (· < b) = some k := h
    rw [Option.filter_eq_some_iff] at h'
    exact of_decide_eq_true h'.2

/-- `gLogOrS` returns below its bound over any table whose `log_below` does. -/
theorem gLogOrS_lt_of {T : Type} [GPowTable T] {x : K} {b : Nat}
    (hT : ∀ (t : T) (k : Nat), (GPowTable.logBelow t x b).1 = some k → k < b) (f : Fault) :
    ResS (· < b) (gLogOrS x b f : MachineM (Mem T) Nat) := by
  unfold gLogOrS
  refine ResS.bind (P := fun o ↦ ∀ k, o = some k → k < b) (fun m o m' h k hk ↦ ?_) fun o ho ↦ ?_
  · cases h
    exact hT m.g k hk
  · cases o with
    | none => exact ResS.throw _
    | some k => exact ResS.pure (ho k rfl)

theorem gLogOrS_lt (x : K) (b : Nat) (f : Fault) :
    ResS (· < b) (gLogOrS x b f : MachineM (Mem GPow) Nat) :=
  gLogOrS_lt_of (fun _ _ h ↦ logBelow_lt h) f

/-- One step of `fpr`: a split, a pure, a throw, a logarithm, or a bind past a value `fp` does not read. -/
local macro "fp_step" : tactic => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure rfl
  | with_reducible exact ResS.pure (Or.inl rfl)
  | with_reducible exact ResS.pure (Or.inr (by assumption))
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (gLogOrS_lt _ _ _) fun _ _ ↦ ?_
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

theorem allocateS_fp (r : Run) (ptr size : Nat) :
    ResS (fun r' ↦ r'.fp = r.fp) (allocateS r ptr size : MachineM (Mem GPow) Run) := by
  unfold allocateS
  repeat' fp_step

theorem runHintS_fp (r : Run) (h : RHint) (sid : Nat) :
    ResS (fun r' ↦ r'.fp = r.fp) (runHintS r h sid : MachineM (Mem GPow) Run) := by
  unfold runHintS
  cases h <;> dsimp only
  all_goals repeat' (first | with_reducible exact allocateS_fp _ _ _ | fp_step)

theorem runArithS_fp (isXor : Bool) (r : Run) (a b c : Nat) :
    ResS (fun r' ↦ r'.fp = r.fp) (runArithS isXor r a b c : MachineM (Mem GPow) Run) := by
  unfold runArithS
  repeat' fp_step

/-- An instruction keeps `fp`, or sets it below `MAX_CELLS`. -/
theorem runOpS_fp (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : Run × Array KeccakState ↦ x.1.fp = r.fp ∨ x.1.fp < maxCells)
      (runOpS plan ks r op : MachineM (Mem GPow) (Run × Array KeccakState)) := by
  unfold runOpS
  cases op <;> dsimp only
  case xor => exact ResS.bind (runArithS_fp _ _ _ _ _) fun _ h ↦ ResS.pure (Or.inl h)
  case mul => exact ResS.bind (runArithS_fp _ _ _ _ _) fun _ h ↦ ResS.pure (Or.inl h)
  all_goals repeat' fp_step

theorem stepAtS_fp (plan : Plan) (ks : Array KeccakState) (r : Run) :
    ResS (fun x : Run × Array KeccakState ↦ x.1.fp = r.fp ∨ x.1.fp < maxCells)
      (stepAtS plan ks r : MachineM (Mem GPow) (Run × Array KeccakState)) := by
  unfold stepAtS
  refine ResS.bind (ResS.foldlM (E' := Run.fp) (fun _ _ ↦ runHintS_fp _ _ _) _ _)
    fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ ↦ ?_
  intro m x m' h
  exact (runOpS_fp plan ks _ _ m x m' h).imp_left fun h2 ↦ h2.trans h1

/-- **A pass of the loop keeps `fp` below `MAX_CELLS`.** -/
theorem walkStep_fp {plan : Plan} {ks : Array KeccakState} {m : Mem GPow} {r : Run}
    {y : Mem GPow × Run × Array KeccakState} (hy : walkStep plan ks m r = .ok y) (hr : r.fp < maxCells) :
    y.2.1.fp < maxCells := by
  replace hy := (walkStep_eq_M plan ks m r).trans hy
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      exact (stepAtS_fp plan ks r m (r', ks') m' heq).elim (fun h ↦ h.symm ▸ hr) id

/-- **A walk that returns keeps `fp` below `MAX_CELLS`.** -/
theorem walk_fp (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : Mem GPow) (r : Run)
    (hr : r.fp < maxCells) : ∀ {b : Bool} {m' : Mem GPow} {r' : Run} {ks' : Array KeccakState},
      walk plan stop ks m r = .ok (b, m', r', ks') → r'.fp < maxCells := by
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
        exact walk_fp plan stop _ _ _ (walkStep_fp hw hr) (by simpa [Except.bind] using h)
    · rw [walk] at h
      simp only [hh, hs, ↓reduceIte] at h
      cases h
      exact hr
  · rw [walk] at h
    simp only [hh] at h
    cases h
    exact hr
termination_by maxSteps - r.steps
decreasing_by have := walkStep_steps hw; omega

end

#guard_axioms walk_fp

end ProverAsm.Model.Execute
