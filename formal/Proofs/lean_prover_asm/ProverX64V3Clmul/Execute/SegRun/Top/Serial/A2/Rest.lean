module

public import ProverAsm.Model.Segments.PrepDet
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.NoReady
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassRows
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep

/-!
# `segments::run`'s part a2: the checked iterations in a pass with a dispatch

`Rest`: iteration `k`'s check next at `u`, in a pass whose tests end in a dispatch. No test can fail then
(`prep_det`): `Rest.step` gives the walk, the start and the arguments of iteration `k`; `Rest.last` gives
`unseen_is_empty` after iteration `FIRST` and the dispatch from the state there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

@[expose] public section

/-- **Iteration `k`'s check next at `u`** in a pass from `t` that dispatches `p`: every result of the checks from `k` on is
one of the pass's; after a check of this part (`3 < k`) the stream's cursor is `k - 1`. -/
structure Rest [Kraken.Labels] (c : Ctx) (t : WalkState GPow) (p : Prediction Arg) (n k : Nat) (u : WalkState GPow) :
    Prop where
  rest : ∀ q, checks (execDriver c.plan) p (kReady (execDriver c.plan) c.threads n p) (List.range' k (firstIter + 1 -
      k)) u q →
    prep (execDriver c.plan) c.threads t q
  ready : ∃ p' n' v, prep (execDriver (T := GPow) c.plan) c.threads t (.ready p' n' v)
  cur : 3 < k → ((execInterp c.plan).cursors u)[p.stream]? = some (k - 1)

end

public section

variable [Kraken.Labels] {c : Ctx} {t u w : WalkState GPow} {p : Prediction Arg} {n k : Nat}

/-- No result of the checks leaves the pass. -/
theorem Rest.no_exit (h : Rest c t p n k u) {o : Outcome (WalkState GPow) ProverAsm.Model.Execute.ExecError}
    (hc : checks (execDriver c.plan) p (kReady (execDriver c.plan) c.threads n p) (List.range' k (firstIter + 1 - k))
        u (.exit o)) :
    False := by
  obtain ⟨p', n', v, hr⟩ := h.ready
  cases prep_det (h.rest _ hc) hr

omit [Kraken.Labels] in
/-- The checks left are iteration `k`'s and the later ones. -/
theorem range_split (hk : k ≤ firstIter) :
    List.range' k (firstIter + 1 - k) = k :: List.range' (k + 1) (firstIter + 1 - (k + 1)) := by
  rw [show firstIter + 1 - k = (firstIter + 1 - (k + 1)) + 1 by omega, List.range'_succ]

/-- **Iteration `k`**: the walk stops at the predicted start with the predicted arguments, and the checks go on; after a
check of this part some cell has an access. -/
theorem Rest.step (h : Rest c t p n k u) (hk : k ≤ firstIter) :
    ∃ w, Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) ∧ (execDriver c.plan).startOf w = p.start k ∧ argsHold
        w p k = true ∧
      Rest c t p n (k + 1) w ∧ (3 < k → ∃ a, 0 < w.1.cnt a) := by
  have hw := walk_walk c.plan (p.stop k) _ u.2.2 u.1 u.2.1 le_rfl
  have hno := fun o hc ↦ h.no_exit (o := o) hc
  rw [range_split hk] at hno
  rcases hr : ProverAsm.Model.Execute.walk c.plan (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 with e | ⟨b, w⟩
  · rw [hr] at hw
    exact (hno _ (checks_err hw)).elim
  rw [hr] at hw
  cases b with
  | false => exact (hno _ (checks_brk hw)).elim
  | true =>
    have hw : Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) := hw
    by_cases hc : (execDriver c.plan).startOf w = p.start k ∧ argsHold w p k = true
    · refine ⟨w, hw, hc.1, hc.2, ⟨fun q hq ↦ h.rest q ?_, h.ready, fun _ ↦ (at_reached hw rfl).2.2⟩, fun h3 ↦ ?_⟩
      · rw [range_split hk]
        exact checks_next hw hc.1 hc.2 hq
      · refine walk_touches hw ?_
        show (_ && _ && (((execInterp c.plan).cursors u)[p.stream]? == some k)) = false
        rw [h.cur h3, show (some (k - 1) == some k) = false from beq_eq_false_iff_ne.mpr fun e ↦ by
          have := Option.some.inj e
          omega, Bool.and_false]
    · exact (hno _ (checks_cont hw hc)).elim

/-- **After iteration `FIRST`**: `unseen_is_empty`, and the pass dispatches from here. -/
theorem Rest.last (h : Rest c t p n (firstIter + 1) u) :
    unseenIsEmpty u p (bounds n (segmentCount n c.threads)) = true ∧
      prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n u) := by
  by_cases hu : unseenIsEmpty u p (bounds n (segmentCount n c.threads)) = true
  · exact ⟨hu, h.rest _ (kReady_ready hu)⟩
  · exact (h.no_exit (kReady_cont (Bool.eq_false_iff.mpr hu))).elim

/-- The model's `walk` of a walk that stopped. -/
theorem walk_eq {stop : Stop} {r : Bool × WalkState GPow} (h : Walk (execInterp c.plan) stop u (.ok r)) :
    ProverAsm.Model.Execute.walk c.plan (toExecStop stop) u.2.2 u.1 u.2.1 = .ok (r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  have h' := Walk.det h (walk_walk c.plan stop _ u.2.2 u.1 u.2.1 le_rfl)
  cases hw : ProverAsm.Model.Execute.walk c.plan (toExecStop stop) u.2.2 u.1 u.2.1 with
  | error e => rw [hw] at h'; cases h'
  | ok y => rw [hw] at h'; cases h'; rfl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
