module

public import ProverAsm.Model.Segments.SegEmitsMore

/-!
# Part of `PrepDet`

Declarations of `ProverAsm.Model.Segments.PrepDet`:
`walkThen_det`, `checks_det`, `prep_det`.
-/

namespace ProverAsm.Model.Segments

public section

variable {S E C A : Type}

theorem walkThen_det {I : Interp S E} {stop : Stop} {s : S} {k : S → Prep S E A → Prop} {q q' : Prep S E A}
    (hk : ∀ t a b, k t a → k t b → a = b) (h : walkThen I stop s k q) (h' : walkThen I stop s k q') : q = q' := by
  obtain ⟨r, hw, hr⟩ := h
  obtain ⟨r', hw', hr'⟩ := h'
  obtain rfl := Walk.det hw hw'
  match r, hr, hr' with
  | .error _, hr, hr' => exact hr.trans hr'.symm
  | .ok (false, _), hr, hr' => exact hr.trans hr'.symm
  | .ok (true, t), hr, hr' => exact hk t _ _ hr hr'

theorem checks_det {D : Driver S E C A} {p : Prediction A} {k : S → Prep S E A → Prop}
    (hk : ∀ t a b, k t a → k t b → a = b) :
    ∀ (is : List Nat) (s : S) (q q' : Prep S E A), checks D p k is s q → checks D p k is s q' → q = q'
  | [], s, q, q', h, h' => hk s q q' h h'
  | i :: is, s, q, q', h, h' => by
    refine walkThen_det (fun t a b ha hb ↦ ?_) h h'
    split at ha
    · rename_i hc
      rw [ite_eq_left hc] at hb
      exact checks_det hk is t a b ha hb
    · rename_i hc
      rw [ite_eq_right hc] at hb
      exact ha.trans hb.symm

/-- **The tests before a dispatch have one result.** -/
theorem prep_det {D : Driver S E C A} {threads : Nat} {s : S} {q q' : Prep S E A} (h : prep D threads s q)
    (h' : prep D threads s q') : q = q' := by
  unfold prep at h h'
  cases hm : D.mark (D.pc s) with
  | none => rw [hm] at h; exact h.elim
  | some st =>
    rw [hm] at h h'
    refine walkThen_det (fun t a b ha hb ↦ ?_) h h'
    dsimp only at ha hb
    split at ha
    · rename_i hc
      rw [ite_eq_left hc] at hb
      exact ha.trans hb.symm
    rename_i hc
    rw [ite_eq_right hc] at hb
    refine walkThen_det (fun u a b ha hb ↦ ?_) ha hb
    split at ha
    · rename_i hp
      rw [hp] at hb
      exact ha.trans hb.symm
    rename_i p hp
    rw [hp] at hb
    dsimp only at hb
    split at ha
    · rename_i hq
      rw [ite_eq_left hq] at hb
      exact ha.trans hb.symm
    rename_i hq
    rw [ite_eq_right hq] at hb
    refine checks_det (fun v a b ha hb ↦ ?_) _ _ _ _ ha hb
    split at ha
    · rename_i hu
      rw [ite_eq_left hu] at hb
      exact ha.trans hb.symm
    · rename_i hu
      rw [ite_eq_right hu] at hb
      exact ha.trans hb.symm

end

end ProverAsm.Model.Segments
