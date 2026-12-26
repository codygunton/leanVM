module

public import ProverX64V3Clmul.Execute.WalkMem.Model
import ProverAsm.Model.Segments.WalkEntries
import ProverAsm.Model.Segments.WalkFp

/-!
# A pass of `walk`'s model keeps the streams' count, and `fp` below `MAX_CELLS`

`walk_pass_streams`: the hints and the op move cursors only. `walk_pass_fp`: a `JUMP` takes a logarithm below
`MAX_CELLS`. This is apart from `WalkMem.Model`, whose
importers do not see the segments' model.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute

open LeanVM LeanVM.Semantics

public section

variable {T : Type} [GPowTable T]

/-- A pass's hints and op, as `walkStep`. -/
theorem walk_pass_step {plan : Plan} {ks ks' : Array KeccakState} {m m1 m' : Mem T}
    {r r1 r' : Run} {op : Op} (hl : r.steps < maxSteps)
    (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1)) (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) :
    walkStep plan ks m r = .ok (m', { r' with steps := r.steps + 1 }, ks') := by
  have hst : stepAt plan ks m r = .ok (m', r', ks') := by
    rw [stepAt_eq, hf]
    simp only [opFrom] at hr
    rw [← hop] at hr
    exact hr
  unfold walkStep
  simp only [show ¬ maxSteps ≤ r.steps by omega, ↓reduceIte, hst]
  rfl

/-- **A pass that succeeds keeps the streams' count.** -/
theorem walk_pass_streams {plan : Plan} {ks ks' : Array KeccakState} {m m1 m' : Mem T}
    {r r1 r' : Run} {op : Op} (hl : r.steps < maxSteps)
    (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1)) (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) :
    r'.streams.size = r.streams.size := by
  have h := congrArg Array.size
    (walkStepM_entries ((walkStep_eq_M plan ks m r).trans (walk_pass_step hl hf hop hr)))
  simpa only [Run.entries, Array.size_map] using h

/-- **A pass that succeeds keeps `fp` below `MAX_CELLS`.** -/
theorem walk_pass_fp {plan : Plan} {ks ks' : Array KeccakState} {m m1 m' : Mem ProverAsm.Model.Hints.GPow}
    {r r1 r' : Run} {op : Op} (hl : r.steps < maxSteps) (hfp : r.fp < maxCells)
    (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1)) (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) : r'.fp < maxCells :=
  walkStep_fp (walk_pass_step hl hf hop hr) hfp

end

end ProverX64V3Clmul.Execute.WalkMem
