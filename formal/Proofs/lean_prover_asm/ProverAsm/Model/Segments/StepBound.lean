module

public import ProverAsm.Model.Segments.LinkBound
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Segments.SegAt
public import ProverAsm.Model.Segments.SegEmitsMore
public import ProverAsm.Model.Segments.SegEmitsTail
import ProverAsm.Heavy

/-!
# How many rows and Keccak steps a run has

- `LoopsRows.steps`: a run with segments has one row for each step it took.
- `ks_dispatch`: a run with at most one Keccak step for each step taken still has so after a merged dispatch: each step
  of a segment records at most one (`walkStepM_ks_le`, `segWalk_ks`), and the merge adds the segments' Keccak steps and
  their steps.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics Machine

@[expose] public section

variable {M : Type}

/-- The computation `x` has a value of `V` where it succeeds. -/
def ValS {α : Type} (V : α → Prop) (x : MachineM M α) : Prop := ∀ m a m', x m = .ok (a, m') → V a

namespace ValS

variable {α β : Type} {V : β → Prop}

theorem pure {b : β} (h : V b) : ValS V (Pure.pure b : MachineM M β) := by
  intro _ _ _ h'; cases h'; exact h

theorem throw (e : Fault) : ValS V (MonadExcept.throw e : MachineM M β) := by
  intro _ _ _ h; cases h

theorem bind {x : MachineM M α} {f : α → MachineM M β} (hf : ∀ a, ValS V (f a)) : ValS V (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 p.2 b m' h

end ValS

variable [Machine M]

/-- **A step of the walk records at most one Keccak step.** -/
theorem walkStepM_ks_le {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    (hy : walkStepM plan ks m r = .ok y) : y.2.2.size ≤ ks.size + 1 := by
  have hop : ∀ (r : Run) (op : Op),
      ValS (fun a ↦ a.2.size ≤ ks.size + 1) (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
    intro r op
    unfold runOpS
    cases op <;> dsimp only <;> repeat' first
      | with_reducible exact ValS.pure (Nat.le_succ _)
      | with_reducible exact ValS.pure (Nat.le_of_eq (Array.size_push _))
      | with_reducible exact ValS.throw _
      | with_reducible refine ValS.bind fun _ ↦ ?_
      | split
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      have h : ValS (fun a ↦ a.2.size ≤ ks.size + 1) (stepAtS plan ks r : MachineM M (Run × Array KeccakState)) := by
        unfold stepAtS
        exact .bind fun _ ↦ .bind fun _ ↦ hop _ _
      exact h m (r', ks') m' heq

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan GPowTable maxSteps walkStep walkStepM_steps walkStep_steps walkStepM_ks_le)
open ProverAsm.Model.Trace (CountRow)

@[expose] public section

/-! ## The rows of a piece -/

section Rows

variable {S Er α : Type} {I : Interp S Er} {row : S → α} {μ : S → Nat}

/-- A walk has a row for each step, `μ` the steps. -/
theorem WalkRows.steps (hμ : ∀ s t, I.step s = .ok t → μ t = μ s + 1) {stop : Stop} {s y : S} {b : Bool} {rs : List α}
    (h : Walk I stop s (.ok (b, y))) (hr : WalkRows I row stop s rs) : μ y = μ s + rs.length := by
  generalize he : (Except.ok (b, y) : Except Er (Bool × S)) = r at h
  induction h generalizing rs with
  | halt hh =>
    cases he
    cases hr with
    | done => rfl
    | next hh' => rw [hh] at hh'; cases hh'
  | fault => cases he
  | stopped _ hrc =>
    cases he
    cases hr with
    | done => rfl
    | next _ hrc' => rw [hrc] at hrc'; cases hrc'
  | fail => cases he
  | next hh hrc hs _ ih =>
    cases hr with
    | done hd =>
      rcases hd with hd | hd | ⟨e, hd⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at hd; cases hd
    | next _ _ hs' hr' =>
      rw [hs] at hs'
      cases hs'
      have h1 := ih hr' he
      have h2 := hμ _ _ hs
      rw [List.length_cons]
      omega

/-- So has a serial piece. -/
theorem ReachRows.steps (hμ : ∀ s t, I.step s = .ok t → μ t = μ s + 1) {s y : S} {rs : List α}
    (h : ReachRows I row s y rs) : μ y = μ s + rs.length := by
  induction h with
  | refl => rfl
  | step _ hs _ ih =>
    have h2 := hμ _ _ hs
    rw [List.length_cons]
    omega

end Rows

variable {T : Type} [GPowTable T]

theorem interp_steps {plan : Plan} (s t : WalkState T) (h : (execInterp plan).step s = .ok t) :
    t.2.1.steps = s.2.1.steps + 1 :=
  (walkStep_steps (show walkStep plan s.2.2 s.1 s.2.1 = .ok (t.1, t.2.1, t.2.2) from h)).1

variable [SharedGPowTable T]

theorem segInterp_steps {plan : Plan} (x z : WalkState T × SegOut) (h : (segInterp (T := T) plan).step x = .ok z) :
    z.2.1.steps = x.2.1.steps + 1 :=
  have ⟨_, hw, _⟩ := segStep_eq h
  (walkStepM_steps hw).1

/-- **A merged dispatch has a row for each step**, the segments merged from `m` into `w`. -/
theorem SegsCountRows.steps {plan : Plan} {prog : LeanIsaProgram} {p : Prediction Arg} {bs : List Nat} {segs : Nat}
    {c : Nat} {s m : WalkState T} {acc : Nat → Nat} {rows : List CountRow}
    (h : SegsCountRows plan prog p bs segs c s m acc rows) : ∀ {s' w : WalkState T} {gs : List SegOut},
      RunSegs (segMachine plan) p bs c s (some (s', gs)) → mergeAll (segMachine plan) p bs segs c m gs = some w →
      w.2.1.steps = m.2.1.steps + rows.length := by
  induction h with
  | done hle =>
    intro s' w gs hr hm
    generalize hx : (some (s', gs) : Option (WalkState T × List SegOut)) = x at hr
    cases hr with
    | done => cases hx; cases hm; rfl
    | failed hlt => omega
    | ran hlt => omega
  | @ran c s s1 m m' acc g r rs rest hlt hw ho hrs hmg _ ih =>
    intro s' w gs hr hm
    generalize hx : (some (s', gs) : Option (WalkState T × List SegOut)) = x at hr
    cases hr with
    | done => omega
    | failed _ hw' ho' => cases hx
    | @ran _ _ s2 g2 r2 rest2 _ hw' ho' hr' =>
      have hd := Walk.det hw hw'
      subst hd
      rw [ho] at ho'
      cases ho'
      rcases rest2 with _ | ⟨s3, gs3⟩
      · cases hx
      cases hx
      unfold mergeAll at hm
      obtain ⟨m2, hm2, hm3⟩ := Option.bind_eq_some_iff.mp hm
      have hm2' : segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m2 := hm2
      rw [hmg] at hm2'
      cases hm2'
      have h1 := ih hr' hm3
      obtain ⟨rfl, -⟩ := segOut_some ho
      have h2 := WalkRows.steps (μ := fun x : WalkState T × SegOut ↦ x.2.1.steps) segInterp_steps hw hrs
      have h3 : g.1.steps = rs.length := h2.trans (Nat.zero_add _)
      obtain ⟨m1, -, -, -, -, -, -, he⟩ := segMerge_some hmg
      have h4 : m'.2.1.steps = m.2.1.steps + g.1.steps := by rw [he]; rfl
      rw [List.length_append, List.length_map]
      omega

/-- **A run with segments has a row for each step.** -/
theorem LoopsRows.steps {plan : Plan} {prog : LeanIsaProgram} {threads : Nat} {s y : WalkState T}
    {rows : List CountRow} (h : LoopsRows plan prog threads s y rows) :
    y.2.1.steps = s.2.1.steps + rows.length := by
  have W : ∀ {stop : Stop} {s y : WalkState T} {b : Bool} {rs : List CountRow},
      Walk (execInterp plan) stop s (.ok (b, y)) → WalkRows (execInterp plan) (serialRow plan prog) stop s rs →
        y.2.1.steps = s.2.1.steps + rs.length := fun h hr ↦
    WalkRows.steps (μ := fun x : WalkState T ↦ x.2.1.steps) interp_steps h hr
  have R : ∀ {s y : WalkState T} {rs : List CountRow}, ReachRows (execInterp plan) (serialRow plan prog) s y rs →
      y.2.1.steps = s.2.1.steps + rs.length := fun h ↦
    ReachRows.steps (μ := fun x : WalkState T ↦ x.2.1.steps) interp_steps h
  induction h with
  | done h hr => exact W h hr
  | brk h hr hp hr' =>
    have h1 := W h hr
    have h2 := W (show Walk (execInterp plan) .never _ (.ok (false, _)) from prep_serial hp) hr'
    rw [List.length_append]
    omega
  | cont h hr _ hr' _ ih =>
    have h1 := W h hr
    have h2 := R hr'
    simp only [List.length_append]
    omega
  | @dispatch s t v w y s' p n gs rs rs' rs'' rows h hr _ hr' hd hrun hseg _ ih =>
    have h1 := W h hr
    have h2 := R hr'
    obtain ⟨m, hm, h3⟩ : ∃ m, mergeAll (segMachine plan) p (bounds n (segmentCount n threads))
        ((bounds n (segmentCount n threads)).length - 1) 0 s' gs = some m ∧ w.2.1.steps = m.2.1.steps := by
      generalize hx : (some w : Option (WalkState T)) = x at hd
      cases hd with
      | failed => cases hx
      | ran hr2 =>
        cases hrun.det hr2
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
        exact ⟨m, hm, rfl⟩
    rw [show (bounds n (segmentCount n threads)).length - 1 = segmentCount n threads by rw [bounds_length]; rfl] at hm
    have h4 := hseg.steps hrun hm
    have h5 : s'.2.1.steps = v.2.1.steps := by rw [(runSegs_get hrun).1]; rfl
    simp only [List.length_append]
    omega

/-! ## Keccak steps -/

/-- **A segment's walk** records at most one Keccak step for each step. -/
theorem segWalk_ks {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) :
    y.2.2.2.size + x.2.1.steps ≤ x.2.2.2.size + y.2.1.steps := by
  generalize hr : (Except.ok (b, y) : Except Execute.ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact Nat.le_refl _
  | fault => cases hr
  | stopped => cases hr; exact Nat.le_refl _
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, -, -⟩ := segStep_eq hst
    have h1 := (walkStepM_steps hw).1
    have h2 := walkStepM_ks_le hw
    have h3 := ih hr
    dsimp only at h2
    omega

/-- The merges keep the run's Keccak steps and add the segments' steps. -/
theorem mergeAll_ks {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {gs : List SegOut} {c : Nat} {w w' : WalkState T},
      mergeAll (segMachine (T := T) plan) p bs segs c w gs = some w' →
      w'.2.2 = w.2.2 ∧ w'.2.1.steps = w.2.1.steps + (gs.map fun g ↦ g.1.steps).sum
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | g :: gs, c, w, w', h => by
    unfold mergeAll at h
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m1, -, -, -, -, -, -, he⟩ := segMerge_some h1
    obtain ⟨h3, h4⟩ := mergeAll_ks h2
    subst he
    refine ⟨h3, h4.trans ?_⟩
    rw [List.map_cons, List.sum_cons]
    exact Nat.add_assoc _ _ _

omit [GPowTable T] [SharedGPowTable T] in
theorem foldl_ks_size : ∀ (gs : List SegOut) (ks : Array KeccakState),
    (∀ g ∈ gs, g.2.2.size ≤ g.1.steps) →
    (gs.foldl (fun ks g ↦ ks ++ g.2.2) ks).size ≤ ks.size + (gs.map fun g ↦ g.1.steps).sum
  | [], _, _ => Nat.le_refl _
  | g :: gs, ks, h => by
    have h1 := foldl_ks_size gs (ks ++ g.2.2) fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    have h2 := h g List.mem_cons_self
    rw [Array.size_append] at h1
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

/-- **A merged dispatch keeps the bound on the Keccak steps**, one for each step. -/
theorem ks_dispatch {plan : Plan} {p : Prediction Arg} {bs : List Nat} {v w : WalkState T} {reach : Nat}
    (hv : v.2.2.size ≤ v.2.1.steps)
    (hd : Dispatch (segMachine plan) p bs ((execDriver plan).prepare v reach) (some w)) :
    w.2.2.size ≤ w.2.1.steps := by
  generalize hx : (some w : Option (WalkState T)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    obtain ⟨g1, -, g3⟩ := runSegs_get hr
    obtain ⟨h1, h2⟩ := mergeAll_ks hm
    have h3 := foldl_ks_size gs m.2.2 fun g hg ↦ by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
      obtain ⟨si, si', hw, -⟩ := g3 i g hi
      have h4 := segWalk_ks hw
      have h5 : (segInit si p bs (0 + i)).2.1.steps = 0 := rfl
      have h6 : (segInit si p bs (0 + i)).2.2.2.size = 0 := rfl
      dsimp only at h4
      omega
    have h7 : s'.2 = v.2 := g1
    show (gs.foldl (fun ks g ↦ ks ++ g.2.2) m.2.2).size ≤ m.2.1.steps
    rw [h1, h7] at h3 ⊢
    rw [h7] at h2
    omega

end

#guard_axioms ProverAsm.Model.Execute.walkStepM_ks_le
#guard_axioms LoopsRows.steps
#guard_axioms ks_dispatch

end ProverAsm.Model.Segments
