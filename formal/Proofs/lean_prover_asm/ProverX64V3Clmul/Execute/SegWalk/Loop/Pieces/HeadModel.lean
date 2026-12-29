module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Run

/-!
# `walk::<Segment>`'s loop head: the model's side

The model's head test (`walkHead`) and stop test (`reached`) at the loop's state, as the head's
code decides them: the halt, `HaltOutsideMain`, on; no list, `Never`, `First` (the list's mark, its
stream's `next`), `At` (its pc, its stream's `next`); and the pass's checks (`walkStepM`'s step
limit and `abandoned`) failing.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open ProverAsm.Model.Execute (walkHead walkStepM maxSteps Plan Run HintList)
open ProverAsm.Model.Segments (reached segInterp Walk Stop)
open ProverAsm.Model.Execute (interpHasHints interpMark)

public section

section Head
variable {plan : Plan} {r : Run}

/-- **The halt**: the pc the last slot, `fp` zero. -/
theorem walkHead_halt (h1 : r.pc = plan.prog.size - 1) (h2 : r.fp = 0) :
    walkHead plan r = .ok true := by
  simp [walkHead, h1, h2]

/-- **`HaltOutsideMain`**: the pc past the last slot. -/
theorem walkHead_err (h : plan.prog.size - 1 < r.pc) : ∃ e, walkHead plan r = .error e := by
  have h1 : ¬ (r.pc = plan.prog.size - 1 ∧ r.fp = 0) := fun h1 ↦ by omega
  unfold walkHead
  simp only [h1, h, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **On**: the pc at most the last slot, not halting. -/
theorem walkHead_go (h1 : r.pc ≤ plan.prog.size - 1) (h2 : ¬ (r.pc = plan.prog.size - 1 ∧ r.fp = 0)) :
    walkHead plan r = .ok false := by
  unfold walkHead
  simp only [h2, show ¬ plan.prog.size - 1 < r.pc by omega, ↓reduceIte]
  rfl

end Head

section Reached
variable {c : Ctx} {a : Start} {s : LS}

/-- No list at the pc: no stop. -/
theorem reached_none (hl : c.plan.lists s.r.pc = none) :
    reached (segInterp c.plan) c.stop (xOf a s) = false := by
  cases h : c.stop <;> simp [reached, segInterp, interpHasHints, xOf, hl]

/-- `Stop::Never`. -/
theorem reached_never (h : c.stop = .never) : reached (segInterp c.plan) c.stop (xOf a s) = false := by
  rw [h]; rfl

/-- `Stop::First`, the list without a mark. -/
theorem reached_first_none (h : c.stop = .first) {l : HintList} (hl : c.plan.lists s.r.pc = some l)
    (hm : l.mark = none) : reached (segInterp c.plan) c.stop (xOf a s) = false := by
  simp [h, reached, segInterp, interpHasHints, interpMark, xOf, hl, hm]

/-- `Stop::First`, the list marking the stream `st`: its `next` zero. -/
theorem reached_first (h : c.stop = .first) {l : HintList} (hl : c.plan.lists s.r.pc = some l)
    {st : Nat} (hm : l.mark = some st) (hst : st < s.r.streams.size) :
    reached (segInterp c.plan) c.stop (xOf a s) = (s.r.streams[st].next == 0) := by
  simp [h, reached, segInterp, interpHasHints, interpMark, xOf, hl, hm, hst]

/-- `Stop::At`, another pc. -/
theorem reached_at_pc {p q n : Nat} (h : c.stop = .at p q n) (hp : s.r.pc ≠ p) :
    reached (segInterp c.plan) c.stop (xOf a s) = false := by
  simp [h, reached, segInterp, xOf, hp]

/-- `Stop::At` at the pc, a list there: its stream's `next` its pops. -/
theorem reached_at {p q n : Nat} (h : c.stop = .at p q n) {l : HintList}
    (hl : c.plan.lists s.r.pc = some l) (hp : s.r.pc = p) (hq : q < s.r.streams.size) :
    reached (segInterp c.plan) c.stop (xOf a s) = (s.r.streams[q].next == n) := by
  subst hp
  simp [h, reached, segInterp, interpHasHints, xOf, hl, hq]

end Reached

/-- **The pass's checks fail**: the step limit reached or the segment given up. -/
theorem step_checks {c : Ctx} {a : Start} {s : LS}
    (h : maxSteps ≤ s.r.steps ∨ s.mem.seg.abandoned = true) :
    ∃ e, (segInterp c.plan).step (xOf a s) = .error e := by
  refine ⟨⟨s.r.pc, .stepLimit⟩, ?_⟩
  change Except.map _ (walkStepM c.plan s.ks s.mem s.r) = _
  unfold walkStepM
  split
  · rfl
  · exact absurd h ‹_›

/-- `maxSteps` is `2^27`. -/
theorem maxSteps_eq : maxSteps = 134217728 := by decide

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
