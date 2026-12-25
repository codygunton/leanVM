module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerCall
public import ProverAsm.Model.Segments.CountBound
public import ProverAsm.Model.Execute.CountBound

/-!
# `segments::run`'s dispatch (x86-64): room for the segments' counts

`CountsBy x`: every cell's count at `x` is at most `cellBumps` per step taken, and the steps are
within the limit. Count-free memory has it (`CountsBy.of_zero`), and a serial piece keeps it
(`CountsBy.reaches`). At the loop's head it gives the counts a dispatch starts from
(`CountsBy.roomIn`): memory's at the launch, and the predicted arguments', which are cells of
memory at iteration 2.

OPEN: `CountsBy` at each head. At the entry it is `execute_once`'s (its memory starts count-free);
across a merge it is part (d)'s, by the merged run being the serial one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Model.Execute (WalkState Plan cellBumps maxSteps walkStep walkStep_cnt_le
  walkStep_steps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Reaches CountsAtMost Prep prep execDriver execInterp
  walkThen_cases checks_cases predict_args predictArgs_count_le)

/-- **Every cell's count is at most `cellBumps` per step**, the steps within the limit. -/
@[expose] public def CountsBy (x : WalkState GPow) : Prop :=
  CountsAtMost (cellBumps * x.2.1.steps) x.1 ∧ x.2.1.steps ≤ maxSteps

public section

variable {plan : Plan} {x t : WalkState GPow}

/-- Count-free memory has it. -/
theorem CountsBy.of_zero (h : ∀ k, (x.1.cells k).count = 0) (hs : x.2.1.steps ≤ maxSteps) :
    CountsBy x :=
  ⟨fun k ↦ by rw [h k]; exact Nat.zero_le _, hs⟩

/-- The counts within the step limit's bound. -/
theorem CountsBy.atMost (h : CountsBy x) : CountsAtMost (cellBumps * maxSteps) x.1 :=
  fun k ↦ Nat.le_trans (h.1 k) (Nat.mul_le_mul_left _ h.2)

/-- **A serial piece keeps it.** -/
theorem CountsBy.reaches (h : Reaches (execInterp plan) x t) (hx : CountsBy x) : CountsBy t := by
  induction h with
  | refl => exact hx
  | @step x t u _ hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    obtain ⟨h1, h2⟩ := walkStep_steps hs'
    refine ih ⟨fun k ↦ ?_, by omega⟩
    have hk : (t.1.cells k).count ≤ (x.1.cells k).count + cellBumps := walkStep_cnt_le hs' k
    rw [h1, Nat.mul_succ]
    exact Nat.le_trans hk (Nat.add_le_add_right (hx.1 k) _)

/-- **The predicted arguments' counts**: they are cells of memory at iteration 2, a state the serial
run reaches. -/
theorem prep_args_count {threads : Nat} {s v : WalkState GPow} {p : Prediction Arg} {n : Nat}
    (h : prep (execDriver plan) threads s (.ready p n v)) (hs : CountsBy s) :
    ∀ a ∈ p.args, a.2.1.count ≤ cellBumps * maxSteps := by
  unfold prep at h
  split at h
  · exact h.elim
  · rcases walkThen_cases h with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, hw, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, hwu, hu⟩
    · cases he
    · cases hu
    have cu : CountsBy u := CountsBy.reaches (plan := plan) hwu.reaches
      (CountsBy.reaches (plan := plan) hw.reaches hs)
    split at hu
    · cases hu
    · rename_i p' hp
      split at hu
      · cases hu
      · rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', hr, hk, hl⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            exact predictArgs_count_le cu.atMost (predict_args hp).1
          · cases hk

/-- **The counts a dispatch starts from** (`RoomIn`), from the loop's head's. -/
theorem CountsBy.roomIn [Kraken.Labels] {c : Ctx} {s t v yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} (hs : CountsBy s) (hp : Pass c s t p n v)
    (hyp : yp = (execDriver c.plan).prepare v (ProverAsm.Model.Segments.reach p n)) :
    RoomIn yp p := by
  have ht : CountsBy t := CountsBy.reaches (plan := c.plan) hp.walk.reaches hs
  obtain ⟨u, _, h1, h2, -⟩ := ProverAsm.Model.Segments.prep_ready hp.prep
  have hv : CountsBy v := CountsBy.reaches (plan := c.plan) h2 (CountsBy.reaches (plan := c.plan) h1 ht)
  refine ⟨fun k ↦ ?_, prep_args_count hp.prep ht⟩
  subst hyp
  exact hv.atMost k

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
