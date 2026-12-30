module

public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.Ready
public import ProverAsm.Model.Segments.SegEmitsMore

/-!
# A pass of `segments::run`'s loop makes a step

`pass_steps`: a pass from `s` that goes on, by `continue` or by a merged dispatch, ends with more steps than `s` has, and `s` is below the step limit. So
the loop ends (`maxSteps - steps` decreases). The step is on the walk to iteration 1: at the marked pc the stream's cursor is `0`, and that walk stops at `1`.
-/

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute (WalkState Plan GPowTable LawfulGPowTable maxSteps ExecError)

public section

variable {S E C A G : Type}

/-- A predicate on the state with which the tests let the loop go on: by `continue`, or by a dispatch. -/
def Prep.Ends (P : S → Prop) (q : Prep S E A) : Prop :=
  (∀ w, q = .exit (.cont w) → P w) ∧ ∀ p n v, q = .ready p n v → P v

theorem Prep.Ends.cont {P : S → Prop} {w : S} (h : P w) : (Prep.exit (.cont w) : Prep S E A).Ends P :=
  ⟨fun _ e ↦ (by cases e; exact h), fun _ _ _ e ↦ (by cases e)⟩

theorem Prep.Ends.ready {P : S → Prop} {p : Prediction A} {n : Nat} {v : S} (h : P v) : (Prep.ready p n v : Prep S E A).Ends P :=
  ⟨fun _ e ↦ (by cases e), fun _ _ _ e ↦ (by cases e; exact h)⟩

theorem walkThen_ends {I : Interp S E} {stop : Stop} {s : S} {k : S → Prep S E A → Prop} {q : Prep S E A} {P : S → Prop}
    (h : walkThen I stop s k q) (hk : ∀ t, Walk I stop s (.ok (true, t)) → k t q → q.Ends P) : q.Ends P := by
  obtain ⟨r, hw, hr⟩ := h
  match r, hw, hr with
  | .error _, _, hr => subst hr; exact ⟨fun _ e ↦ (by cases e), fun _ _ _ e ↦ (by cases e)⟩
  | .ok (false, _), _, hr => subst hr; exact ⟨fun _ e ↦ (by cases e), fun _ _ _ e ↦ (by cases e)⟩
  | .ok (true, t), hw, hr => exact hk t hw hr

/-- **A count of the steps**: each step adds one, below the limit `N`. -/
def Counts (I : Interp S E) (μ : S → Nat) (N : Nat) : Prop := ∀ s t, I.step s = .ok t → μ t = μ s + 1 ∧ μ s < N

variable {I : Interp S E} {μ : S → Nat} {N : Nat} {stop : Stop} {s t : S} {b : Bool}

theorem Walk.count_le (hc : Counts I μ N) (h : Walk I stop s (.ok (b, t))) : μ s ≤ μ t := by
  generalize hr : (Except.ok (b, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr; exact le_rfl
  | fault => cases hr
  | stopped => cases hr; exact le_rfl
  | fail => cases hr
  | next _ _ hs _ ih => exact le_trans (by have := (hc _ _ hs).1; omega) (ih hr)

/-- A walk that is not at its stop makes a step. -/
theorem Walk.count_lt (hc : Counts I μ N) (h : Walk I stop s (.ok (true, t))) (hn : reached I stop s = false) : μ s < μ t ∧ μ s < N := by
  cases h with
  | stopped _ hr => rw [hn] at hr; cases hr
  | next _ _ hs h' =>
    have h1 := hc _ _ hs
    have h2 := h'.count_le hc
    omega

variable {D : Driver S E C A} {q : Prep S E A} {m : Nat}

theorem checks_ends (hc : Counts D.toInterp μ N) {p : Prediction A} {k : S → Prep S E A → Prop} (hk : ∀ t, m ≤ μ t → k t q → q.Ends (m ≤ μ ·)) :
    ∀ (is : List Nat) (s : S), m ≤ μ s → checks D p k is s q → q.Ends (m ≤ μ ·)
  | [], s, hm, h => hk s hm h
  | _ :: is, s, hm, h => by
    refine walkThen_ends h fun t hw ht ↦ ?_
    have hm' := le_trans hm (hw.count_le hc)
    split at ht
    · exact checks_ends hc hk is t hm' ht
    · subst ht
      exact .cont hm'

/-- **The tests of a pass make a step**, from the marked state `y`, where the stream's cursor is `0`. -/
theorem prep_ends (hc : Counts D.toInterp μ N) {threads st : Nat} {y : S} (hst : D.mark (D.pc y) = some st) (h0 : (D.cursors y)[st]? = some 0)
    (h : prep D threads y q) : q.Ends fun w ↦ μ y < μ w ∧ μ y < N := by
  unfold prep at h
  rw [hst] at h
  refine walkThen_ends h fun t hw ht ↦ ?_
  have hn : reached D.toInterp (.at (D.pc y) st 1) y = false := by
    simp [reached, h0]
  obtain ⟨h1, h2⟩ := hw.count_lt hc hn
  suffices h : q.Ends (μ y + 1 ≤ μ ·) from ⟨fun w e ↦ ⟨h.1 w e, h2⟩, fun p n v e ↦ ⟨h.2 p n v e, h2⟩⟩
  dsimp only at ht
  split at ht
  · subst ht
    exact .cont h1
  · refine walkThen_ends ht fun u hu hk ↦ ?_
    have hu' : μ y + 1 ≤ μ u := le_trans h1 (hu.count_le hc)
    split at hk
    · subst hk
      exact .cont hu'
    · split at hk
      · subst hk
        exact .cont hu'
      · refine checks_ends hc (fun v hv hk ↦ ?_) _ u hu' hk
        split at hk
        · subst hk
          exact .ready hv
        · subst hk
          exact .cont hv

/-- The predicted frames are apart. -/
theorem prep_stride_pos {threads : Nat} {y v : S} {p : Prediction A} {n : Nat} (h : prep D threads y (.ready p n v)) : 0 < p.stride := by
  unfold prep at h
  split at h
  · exact h.elim
  rcases walkThen_cases h with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, -, ht⟩
  · cases he
  · cases ht
  dsimp only at ht
  split at ht
  · cases ht
  rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, -, hu⟩
  · cases he
  · cases hu
  split at hu
  · cases hu
  rename_i p' hp
  split at hu
  · cases hu
  rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', -, hk, -⟩
  · cases ho
  split at hk
  · cases hk
    unfold predict at hp
    split at hp
    · cases hp
    rename_i h1
    split at hp
    · cases hp
    dsimp only at hp
    split at hp
    · cases hp
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact Nat.sub_pos_of_lt (Nat.lt_of_not_le fun h ↦ h1 (.inl h))
  · cases hk

/-- Where the walk to a marked stream stopped. -/
theorem first_stop {I : Interp S E} {s t : S} (h : Walk I .first s (.ok (true, t))) :
    ∃ st, I.mark (I.pc t) = some st ∧ (I.cursors t)[st]? = some 0 := by
  generalize hr : (Except.ok (true, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | stopped _ hre =>
    cases hr
    simp only [reached, Bool.and_eq_true] at hre
    obtain ⟨-, hst⟩ := hre
    revert hst
    cases I.mark (I.pc _) with
    | none => intro hst; cases hst
    | some st => intro hst; exact ⟨st, rfl, by simpa using hst⟩
  | fail => cases hr
  | next _ _ _ _ ih => exact ih hr

end

/-! ## The executor -/

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan}

omit [SharedGPowTable T] in
theorem exec_counts : Counts (execInterp (T := T) plan) (fun x : WalkState T ↦ x.2.1.steps) maxSteps := fun _ _ h ↦ Execute.walkStep_steps h

theorem mergeAll_steps {p : Prediction Arg} {bs : List Nat} {segs : Nat} : ∀ (gs : List SegOut) (c : Nat) (s w : WalkState T),
    mergeAll (segMachine plan) p bs segs c s gs = some w → s.2.1.steps ≤ w.2.1.steps
  | [], _, _, _, h => by cases h; exact le_rfl
  | g :: gs, c, s, w, h => by
    unfold mergeAll at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, -, -, -, -, -, rfl⟩ := segMerge_some h1
    exact le_trans (Nat.le_add_right _ _) (mergeAll_steps gs (c + 1) _ w h2)

/-- **A merged dispatch keeps or adds steps.** -/
theorem dispatch_steps {p : Prediction Arg} {bs : List Nat} {x w : WalkState T} (h : Dispatch (segMachine plan) p bs x (some w)) :
    x.2.1.steps ≤ w.2.1.steps := by
  generalize ho : some w = o at h
  cases h with
  | failed => cases ho
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp ho.symm
    have h1 := mergeAll_steps gs 0 _ m hm
    rw [(runSegs_get hr).1] at h1
    exact h1

variable {threads : Nat} {s y w : WalkState T}

/-- **A pass that goes on makes a step.** -/
theorem pass_steps (hw : Walk (execInterp plan) .first s (.ok (true, y))) (hb : body (execDriver plan) (segMachine plan) threads y (.cont w)) :
    s.2.1.steps < w.2.1.steps ∧ s.2.1.steps < maxSteps := by
  have h0 := hw.count_le exec_counts
  obtain ⟨st, h1, h2⟩ := first_stop hw
  obtain ⟨q, hq, ho⟩ := hb
  have he := prep_ends (D := execDriver plan) (μ := fun x : WalkState T ↦ x.2.1.steps) (N := maxSteps) exec_counts h1 h2 hq
  match q, ho with
  | .exit _, ho =>
    subst ho
    have := he.1 w rfl
    omega
  | .ready p n v, ho =>
    obtain ⟨d, hd, ho⟩ := ho
    match d, hd, ho with
    | some w', hd, ho =>
      cases ho
      have h3 := he.2 p n v rfl
      have h4 := dispatch_steps hd
      have h5 : v.2.1.steps ≤ w.2.1.steps := h4
      omega

omit [SharedGPowTable T] in
/-- **A dispatch has fewer than `2 ^ 28` segments**: the frames of its iterations are apart, below the heap. -/
theorem prep_segs_lt [LawfulGPowTable T] (A : Execute.Arms T) {p : Prediction Arg} {n : Nat} {v : WalkState T}
    (h : prep (execDriver plan) threads y (.ready p n v)) : segmentCount n threads < 2 ^ 28 := by
  have hs := prep_stride_pos h
  obtain ⟨u, _, hr, -, hat, hq, -⟩ := prep_ready h
  obtain ⟨-, h1, -, h3⟩ := qualifies_eq_true.mp hq
  have h2 : y.2.1.nextFree ≤ u.2.1.nextFree := hr.nextFree_le A
  have h4 := segmentCount_le n threads
  unfold Reserved at h1
  unfold reach at h3
  rw [hat] at h1 h3
  have h5 : (n - 3 + 1) * 1 ≤ (n - 3 + 1) * p.stride := Nat.mul_le_mul_left _ hs
  have h6 : (execDriver (T := T) plan).maxCells = 268435456 := rfl
  have h7 : (execDriver (T := T) plan).nextFree y = y.2.1.nextFree := rfl
  have h8 : ((execDriver (T := T) plan).startOf u).nextFree = u.2.1.nextFree := rfl
  rw [h7] at h1
  rw [h6, h8] at h3
  generalize (n - 3 + 1) * p.stride = z at h1 h5
  generalize (n - 3) * p.dnf = z' at h3
  simp only [firstIter, minIterations] at h4
  omega

end

end ProverAsm.Model.Segments
