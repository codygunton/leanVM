module

public import ProverX64V3Clmul.Execute.WalkMem.Model
import ProverAsm.Model.Segments.WalkEntries

/-!
# A pass of `walk`'s model keeps the streams' count

`walk_pass_streams`: the hints and the op move cursors only. This is apart from `WalkMem.Model`, whose
importers do not see the segments' model.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute

open LeanVM LeanVM.Semantics

public section

variable {T : Type} [GPowTable T]

/-- **A pass that succeeds keeps the streams' count.** -/
theorem walk_pass_streams {plan : Plan} {ks ks' : Array KeccakState} {m m1 m' : Mem T}
    {r r1 r' : Run} {op : Op} (hl : r.steps < maxSteps)
    (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1)) (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) :
    r'.streams.size = r.streams.size := by
  have hst : stepAt plan ks m r = .ok (m', r', ks') := by
    rw [stepAt_eq, hf]
    simp only [opFrom] at hr
    rw [← hop] at hr
    exact hr
  have hw : walkStep plan ks m r = .ok (m', { r' with steps := r.steps + 1 }, ks') := by
    unfold walkStep
    simp only [show ¬ maxSteps ≤ r.steps by omega, ↓reduceIte, hst]
    rfl
  have h := congrArg Array.size (walkStepM_entries ((walkStep_eq_M plan ks m r).trans hw))
  simpa only [Run.entries, Array.size_map] using h

end

end ProverX64V3Clmul.Execute.WalkMem
