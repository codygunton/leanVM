module

public import ProverAsm.Model.Segments.PrepDet
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.NoReady
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassRows
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep

/-!
# `segments::run`'s part a2: the checked iterations in the model

`Rest`: iteration `k`'s check next at `u`. The model's outcome of iteration `k`: the next check (`Rest.next`), or the end of the pass with the
walk's error, the program's end, or `continue 'loops` (`Rest.err`, `Rest.brk`, `Rest.cont`). After iteration `FIRST`, `unseen_is_empty` decides
between the dispatch and `continue 'loops` (`Rest.ready`, `Rest.seen`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

@[expose] public section

/-- **Iteration `k`'s check next at `u`** in a pass from `t` that predicts `p`: every result of the checks from `k` on is
one of the pass's; after a check of this part (`3 < k`) the stream's cursor is `k - 1`. -/
structure Rest [Kraken.Labels] (c : Ctx) (t : WalkState GPow) (p : Prediction Arg) (n k : Nat) (u : WalkState GPow) :
    Prop where
  rest : ∀ q, checks (execDriver c.plan) p (kReady (execDriver c.plan) c.threads n p) (List.range' k (firstIter + 1 -
      k)) u q →
    prep (execDriver c.plan) c.threads t q
  cur : 3 < k → ((execInterp c.plan).cursors u)[p.stream]? = some (k - 1)

end

public section

variable [Kraken.Labels] {c : Ctx} {t u w : WalkState GPow} {p : Prediction Arg} {n k : Nat}

omit [Kraken.Labels] in
/-- The checks left are iteration `k`'s and the later ones. -/
theorem range_split (hk : k ≤ firstIter) :
    List.range' k (firstIter + 1 - k) = k :: List.range' (k + 1) (firstIter + 1 - (k + 1)) := by
  rw [show firstIter + 1 - k = (firstIter + 1 - (k + 1)) + 1 by omega, List.range'_succ]

section
variable (h : Rest c t p n k u) (hk : k ≤ firstIter)
include h hk

/-- An outcome of iteration `k`'s check is one of the pass's. -/
theorem Rest.out {q : Prep (WalkState GPow) ProverAsm.Model.Execute.ExecError Arg}
    (hc : checks (execDriver c.plan) p (kReady (execDriver c.plan) c.threads n p) (k :: List.range' (k + 1) (firstIter + 1 - (k + 1))) u q) :
    prep (execDriver c.plan) c.threads t q :=
  h.rest q (by rw [range_split hk]; exact hc)

/-- **Iteration `k` as predicted**: the checks go on; after a check of this part some cell has an access. -/
theorem Rest.next (hw : Walk (execInterp c.plan) (p.stop k) u (.ok (true, w))) (hs : (execDriver c.plan).startOf w = p.start k)
    (ha : argsHold w p k = true) : Rest c t p n (k + 1) w ∧ (3 < k → ∃ a, 0 < w.1.cnt a) := by
  refine ⟨⟨fun q hq ↦ h.out hk (checks_next hw hs ha hq), fun _ ↦ (at_reached hw rfl).2.2⟩, fun h3 ↦ walk_touches hw ?_⟩
  show (_ && _ && (((execInterp c.plan).cursors u)[p.stream]? == some k)) = false
  rw [h.cur h3, show (some (k - 1) == some k) = false from beq_eq_false_iff_ne.mpr fun e ↦ by
    have := Option.some.inj e
    omega, Bool.and_false]

/-- **Iteration `k` not as predicted**: `continue 'loops`. -/
theorem Rest.cont (hw : Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)))
    (hn : ¬ ((execDriver c.plan).startOf w = p.start k ∧ argsHold w p k = true)) :
    prep (execDriver (T := GPow) c.plan) c.threads t (.exit (.cont w)) :=
  h.out hk (checks_cont hw hn)

/-- The walk's error. -/
theorem Rest.err {e : ProverAsm.Model.Execute.ExecError} (hw : Walk (execInterp c.plan) (p.stop k) u (.error e)) :
    prep (execDriver (T := GPow) c.plan) c.threads t (.exit (.err e)) :=
  h.out hk (checks_err hw)

/-- The program's end in the walk. -/
theorem Rest.brk (hw : Walk (execInterp c.plan) (p.stop k) u (.ok (false, w))) :
    prep (execDriver (T := GPow) c.plan) c.threads t (.exit (.brk w)) :=
  h.out hk (checks_brk hw)

end

/-- **After iteration `FIRST`**: the pass dispatches from here. -/
theorem Rest.ready (h : Rest c t p n (firstIter + 1) u) (hu : unseenIsEmpty u p (bounds n (segmentCount n c.threads)) = true) :
    prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n u) :=
  h.rest _ (kReady_ready hu)

/-- An access that a segment would not see: `continue 'loops`. -/
theorem Rest.seen (h : Rest c t p n (firstIter + 1) u) (hu : ¬ unseenIsEmpty u p (bounds n (segmentCount n c.threads)) = true) :
    prep (execDriver (T := GPow) c.plan) c.threads t (.exit (.cont u)) :=
  h.rest _ (kReady_cont (Bool.eq_false_iff.mpr hu))

/-- The model's `walk` of a walk that stopped. -/
theorem walk_eq {stop : Stop} {r : Bool × WalkState GPow} (h : Walk (execInterp c.plan) stop u (.ok r)) :
    ProverAsm.Model.Execute.walk c.plan (toExecStop stop) u.2.2 u.1 u.2.1 = .ok (r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  have h' := Walk.det h (walk_walk c.plan stop _ u.2.2 u.1 u.2.1 le_rfl)
  cases hw : ProverAsm.Model.Execute.walk c.plan (toExecStop stop) u.2.2 u.1 u.2.1 with
  | error e => rw [hw] at h'; cases h'
  | ok y => rw [hw] at h'; cases h'; rfl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
