module

public import ProverAsm.Model.Segments.SegEmitsMore
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep

/-!
# `segments::run`'s serial part: the model's pass has one outcome

`prep` is a relation. `prep_det`: from one state it has one outcome (a walk has one, `Walk.det`), so the dispatch that the code reaches is the model's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Segments

public section

variable {S E C A : Type} {D : Driver S E C A} {s : S} {q q' : Prep S E A}

/-- A walk and its continuation have one outcome when the continuation has. -/
theorem walkThen_det {I : Interp S E} {stop : Stop} {k : S → Prep S E A → Prop} (hk : ∀ t q q', k t q → k t q' → q = q')
    (h : walkThen I stop s k q) (h' : walkThen I stop s k q') : q = q' := by
  obtain ⟨r, hw, hr⟩ := h
  obtain ⟨r', hw', hr'⟩ := h'
  obtain rfl := Walk.det hw hw'
  match r with
  | .error _ => exact hr.trans hr'.symm
  | .ok (false, _) => exact hr.trans hr'.symm
  | .ok (true, t) => exact hk t _ _ hr hr'

/-- Two outcomes of a test are one when each branch has one. -/
theorem ite_det {c : Prop} [Decidable c] {P P' R R' : Prop} {G : Prop} (h : if c then P else R) (h' : if c then P' else R') (h1 : P → P' → G)
    (h2 : R → R' → G) : G := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h h'
    exact h1 h h'
  · rw [ite_eq_right hc] at h h'
    exact h2 h h'

theorem checks_det {p : Prediction A} {k : S → Prep S E A → Prop} (hk : ∀ t q q', k t q → k t q' → q = q') :
    ∀ (is : List Nat) (s : S) (q q' : Prep S E A), checks D p k is s q → checks D p k is s q' → q = q'
  | [], s, q, q', h, h' => hk s q q' h h'
  | _ :: is, _, _, _, h, h' => by
    refine walkThen_det ?_ h h'
    intro t q q' h h'
    exact ite_det h h' (checks_det hk is t q q') fun h h' ↦ h.trans h'.symm

/-- **The tests of a pass have one outcome.** -/
theorem prep_det {threads : Nat} (h : prep D threads s q) (h' : prep D threads s q') : q = q' := by
  cases hm : D.mark (D.pc s) with
  | none =>
    unfold prep at h
    rw [hm] at h
    exact h.elim
  | some st =>
    rw [prep_eq D threads hm] at h h'
    refine walkThen_det ?_ h h'
    intro t q q' h h'
    unfold kAt1 at h h'
    refine ite_det h h' (fun h h' ↦ h.trans h'.symm) fun h h' ↦ ?_
    refine walkThen_det ?_ h h'
    intro u q q' h h'
    unfold kAt2 at h h'
    split at h
    · rename_i hp
      rw [hp] at h'
      exact h.trans h'.symm
    · rename_i p hp
      rw [hp] at h'
      refine ite_det h h' (fun h h' ↦ h.trans h'.symm) fun h h' ↦ ?_
      refine checks_det ?_ _ _ _ _ h h'
      intro v q q' h h'
      unfold kReady at h h'
      exact ite_det h h' (fun h h' ↦ h.trans h'.symm) fun h h' ↦ h.trans h'.symm

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
