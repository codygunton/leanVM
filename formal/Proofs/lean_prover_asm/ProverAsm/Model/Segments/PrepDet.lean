module

public import ProverAsm.Model.Segments.SegCounts
public import ProverAsm.Model.Segments.SegEmitsMore

/-!
# `segments::run`'s pass: its tests' result is one, and a step touches a cell

- `prep_det`: the tests before a dispatch have one result, so a pass that has a dispatch has no other way out;
- `walk_touches`: a walk that takes a step counts an access of some cell; on clean memory `used` is then positive.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Run WalkState GPowTable walkStep stepEmit)

public section

/-! ## One result -/

section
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

/-! ## A step's cells -/

section
variable {T : Type} [GPowTable T]

/-- Any program: a step's cells do not depend on it. -/
private def noProg : LeanIsaProgram := ⟨0, Nat.zero_le _, fun _ ↦ .setConstant 0 0⟩

theorem emitOf_cells_ne (prog : LeanIsaProgram) (m : Mem T) (r : Run) (op : Execute.Op) :
    (Execute.emitOf prog m r op).cells ≠ [] := by
  cases op with
  | keccak mo tail b8 cap out x flags =>
    intro h
    have := congrArg List.length h
    simp [Execute.emitOf] at this
  | _ => simp [Execute.emitOf]

/-- **A step counts an access of some cell.** -/
theorem walkStep_touches {plan : Execute.Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {y : Mem T × Run × Array
    KeccakState}
    (h : walkStep plan ks m r = .ok y) : ∃ c, 0 < y.1.cnt c := by
  have hA := Execute.walkStep_cnt plan noProg (m' := y.1) (r' := y.2.1) (ks' := y.2.2) h
  have hne : (stepEmit plan noProg m r).cells ≠ [] := by
    have hs : ∃ z, Execute.stepAt plan ks m r = .ok z := by
      unfold walkStep at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i x hx
          exact ⟨_, hx⟩
    obtain ⟨z, hz⟩ := hs
    rw [Execute.stepAt_eq] at hz
    simp only [bind, Except.bind] at hz
    rcases he : (plan.hintsAt r.pc).foldlM Execute.hintStep (m, r) with e | ⟨m1, r1⟩
    · rw [he] at hz; cases hz
    unfold stepEmit Execute.stepFrom
    rw [he]
    exact emitOf_cells_ne _ _ _ _
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨c, ?_⟩
  rw [hA c]
  have := List.count_pos_iff.mpr hc
  omega

/-- A step only adds to the counts. -/
theorem walkStep_cnt_le {plan : Execute.Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {y : Mem T × Run × Array
    KeccakState}
    (h : walkStep plan ks m r = .ok y) (c : Nat) : m.cnt c ≤ y.1.cnt c := by
  have hA := Execute.walkStep_cnt plan noProg (m' := y.1) (r' := y.2.1) (ks' := y.2.2) h
  rw [hA c]
  exact Nat.le_add_right _ _

/-- A walk only adds to the counts. -/
theorem walk_cnt_le {plan : Execute.Plan} {stop : Stop} {x : WalkState T} {q : Except Execute.ExecError (Bool × WalkState T)}
    (h : Walk (execInterp plan) stop x q) : ∀ {b : Bool} {y : WalkState T}, q = .ok (b, y) → ∀ c, x.1.cnt c ≤ y.1.cnt c := by
  induction h with
  | halt => intro b y e c; cases e; exact Nat.le_refl _
  | fault => intro b y e; cases e
  | stopped => intro b y e c; cases e; exact Nat.le_refl _
  | fail => intro b y e; cases e
  | next _ _ hs _ ih => intro b y e c; exact Nat.le_trans (walkStep_cnt_le hs c) (ih e c)

/-- **A walk that goes on from its start counts an access of some cell.** -/
theorem walk_touches {plan : Execute.Plan} {stop : Stop} {x y : WalkState T} (h : Walk (execInterp plan) stop x (.ok
    (true, y)))
    (hn : reached (execInterp plan) stop x = false) : ∃ c, 0 < y.1.cnt c := by
  cases h with
  | stopped _ hr => rw [hn] at hr; cases hr
  | next _ _ hs hw =>
    obtain ⟨c, hc⟩ := walkStep_touches hs
    exact ⟨c, Nat.lt_of_lt_of_le hc (walk_cnt_le hw rfl c)⟩

omit [GPowTable T] in
/-- **On clean memory a cell with an access is covered.** -/
theorem used_pos {m : Mem T} (hc : m.Clean) (h : ∃ c, 0 < m.cnt c) : 0 < m.used := by
  obtain ⟨c, h⟩ := h
  refine Nat.lt_of_le_of_lt (Nat.zero_le c) (Nat.lt_of_not_le fun hle ↦ ?_)
  unfold Mem.cnt at h
  rw [hc c hle] at h
  exact absurd h (by decide)

end

end

end ProverAsm.Model.Segments
