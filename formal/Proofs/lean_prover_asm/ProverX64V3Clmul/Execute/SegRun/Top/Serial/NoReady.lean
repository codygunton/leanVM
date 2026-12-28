module

public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.SegEmitsMore
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep

/-!
# `segments::run`'s serial part (x86-64): the passes without a dispatch

`NoReady`: the model's pass from the loop's head has no dispatch. A way of the code that leaves the pass before its dispatch gives it, so in a pass
that has one (`Prep.ready`) the code takes none of these ways. `ready_walks`: the walks of a pass with a dispatch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Execute (WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

@[expose] public section

/-- **The pass from `s` has no dispatch.** -/
def NoReady [Kraken.Labels] (c : Ctx) (s : WalkState GPow) : Prop :=
  ∀ (y : WalkState GPow) (p : Prediction Arg) (n : Nat) (v : WalkState GPow), Walk (execInterp c.plan) .first s (.ok (true, y)) →
    ¬ prep (execDriver (T := GPow) c.plan) c.threads y (.ready p n v)

end

public section

/-- A walk before a dispatch stopped. -/
theorem walkThen_ready {S E A : Type} {I : Interp S E} {stop : Stop} {s v : S} {k : S → Prep S E A → Prop} {p : Prediction A} {n : Nat}
    (h : walkThen I stop s k (.ready p n v)) : ∃ t, Walk I stop s (.ok (true, t)) ∧ k t (.ready p n v) := by
  obtain ⟨r, hw, hr⟩ := h
  match r, hw, hr with
  | .error e, _, hr => cases hr
  | .ok (false, t), _, hr => cases hr
  | .ok (true, t), hw, hr => exact ⟨t, hw, hr⟩

variable [Kraken.Labels] {c : Ctx} {s y t v : WalkState GPow} {mk n : Nat} {p : Prediction Arg}

/-- **The walks of a pass with a dispatch**, from the marked state `y`: to iteration 1, the frame grown by at most `low` cells, and to
iteration 2. -/
theorem ready_walks (hm : interpMark c.plan y.2.1.pc = some mk)
    (h : prep (execDriver (T := GPow) c.plan) c.threads y (.ready p n v)) :
    ∃ t u, Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) ∧ ¬ low < t.2.1.fp - y.2.1.fp ∧
      Walk (execInterp c.plan) (.at y.2.1.pc mk 2) t (.ok (true, u)) := by
  have hD : (execDriver (T := GPow) c.plan).mark ((execDriver (T := GPow) c.plan).pc y) = some mk := hm
  rw [prep_eq _ _ hD] at h
  obtain ⟨t, hw, hk⟩ := walkThen_ready h
  unfold kAt1 at hk
  split at hk
  · cases hk
  · rename_i hlow
    obtain ⟨u, hu, -⟩ := walkThen_ready hk
    exact ⟨t, u, hw, hlow, hu⟩

/-- A first walk that did not stop. -/
theorem NoReady.first {r : Except ProverAsm.Model.Execute.ExecError (Bool × WalkState GPow)}
    (h : Walk (execInterp c.plan) .first s r) (hr : ∀ t, r ≠ .ok (true, t)) : NoReady c s :=
  fun _ _ _ _ hw _ ↦ hr _ (Walk.det h hw)

/-- A second walk that did not stop. -/
theorem NoReady.second {r : Except ProverAsm.Model.Execute.ExecError (Bool × WalkState GPow)}
    (h1 : Walk (execInterp c.plan) .first s (.ok (true, y))) (hm : interpMark c.plan y.2.1.pc = some mk)
    (h : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y r) (hr : ∀ t, r ≠ .ok (true, t)) : NoReady c s := by
  intro y' p n v hw hp
  cases Walk.det h1 hw
  obtain ⟨t, -, h2, -⟩ := ready_walks hm hp
  exact hr _ (Walk.det h h2)

/-- The frame grew too much to iteration 1. -/
theorem NoReady.grown (h1 : Walk (execInterp c.plan) .first s (.ok (true, y))) (hm : interpMark c.plan y.2.1.pc = some mk)
    (h : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t))) (hl : low < t.2.1.fp - y.2.1.fp) : NoReady c s := by
  intro y' p n v hw hp
  cases Walk.det h1 hw
  obtain ⟨t', -, h2, h3, -⟩ := ready_walks hm hp
  cases Walk.det h h2
  exact h3 hl

/-- The model's `walk` of a walk that stopped. -/
theorem walk_ok {stop : Stop} {x : WalkState GPow} {r : Bool × WalkState GPow} (h : Walk (execInterp c.plan) stop x (.ok r)) :
    ∃ w, ProverAsm.Model.Execute.walk c.plan (toExecStop stop) x.2.2 x.1 x.2.1 = .ok w := by
  have h' := Walk.det h (walk_walk c.plan stop _ x.2.2 x.1 x.2.1 le_rfl)
  cases hw : ProverAsm.Model.Execute.walk c.plan (toExecStop stop) x.2.2 x.1 x.2.1 with
  | error e => rw [hw] at h'; cases h'
  | ok w => exact ⟨w, rfl⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
