module

public import ProverX64V3Clmul.Execute.WalkMem.Model
public import ProverAsm.Model.Segments.SizesBy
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

/-- **A hint keeps the streams' count.** -/
theorem runHint_streams {m m' : Mem T} {r r' : Run} {h : RHint} {sid : Nat} (hr : runHint m r h sid = .ok (m', r')) :
    r'.streams.size = r.streams.size := by
  have e := congrArg Array.size (runHintS_entries r h sid m r' m' (by rw [runHint_eq_M, hr]; rfl))
  simpa only [Run.entries, Array.size_map] using e

/-- **The hints run so far keep the streams' count.** -/
theorem fold_streams : ∀ {hs : List (RHint × Nat)} {m m' : Mem T} {r r' : Run},
    hs.foldlM hintStep (m, r) = .ok (m', r') → r'.streams.size = r.streams.size
  | [], m, m', r, r', h => by
    simp only [List.foldlM_nil] at h
    cases h
    rfl
  | x :: hs, m, m', r, r', h => by
    simp only [List.foldlM_cons] at h
    cases hx : hintStep (m, r) x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      obtain ⟨m1, r1⟩ := y
      exact (fold_streams (hs := hs) h).trans (runHint_streams (m := m) (r := r) hx)

/-- **A pass that succeeds keeps the lists within the steps.** -/
theorem walk_pass_sizes {plan : Plan} {ks ks' : Array KeccakState} {m m1 m' : Mem T} {r r1 r' : Run} {op : Op} (hl : r.steps < maxSteps)
    (hx : ProverAsm.Model.Segments.SizesBy (m, r, ks)) (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1))
    (hop : plan.prog[r1.pc]! = op) (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) :
    ProverAsm.Model.Segments.SizesBy (m', { r' with steps := r.steps + 1 }, ks') :=
  hx.step (t := (m', { r' with steps := r.steps + 1 }, ks')) (walk_pass_step hl hf hop hr)

/-- **The hints lengthen no cell's links**: they call no `deref_cell`. -/
theorem hints_links : ∀ {hs : List (RHint × Nat)} {m m' : Mem T} {r r' : Run},
    hs.foldlM hintStep (m, r) = .ok (m', r') → ∀ k, (m'.links k).length ≤ (m.links k).length
  | [], m, m', r, r', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact fun _ ↦ Nat.le_refl _
  | x :: hs, m, m', r, r', h => by
    simp only [List.foldlM_cons] at h
    cases hx : hintStep (m, r) x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      obtain ⟨m1, r1⟩ := y
      refine fun k ↦ (hints_links (hs := hs) h k).trans ?_
      exact (Mem.links_keepsOff fun k ↦ (m.links k).length).runHintS r x.1 x.2 m r1 m1 (fun _ ↦ Nat.le_refl _)
        (by rw [runHint_eq_M, show runHint m r x.1 x.2 = .ok (m1, r1) from hx]; rfl) k

/-- **At the op's start** the lists are within the steps: the hints record no read and lengthen no list. -/
theorem opFrom_sizes {plan : Plan} {ks : Array KeccakState} {m m1 : Mem T} {r r1 : Run} (hx : ProverAsm.Model.Segments.SizesBy (m, r, ks))
    (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1)) (hs : r1.steps = r.steps) :
    ProverAsm.Model.Segments.SizesBy ((opFrom m1 r1).1, (opFrom m1 r1).2, ks) := by
  have e : ((opFrom m1 r1).2).steps = r.steps := hs
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
  · have h1 : (m.links k).length ≤ 4 * r.steps := hx.links k
    show (m1.links k).length ≤ 4 * r1.steps
    rw [hs]
    exact (hints_links hf k).trans h1
  · show m1.unwrittenReads.size ≤ _
    rw [hints_reads hf, e]
    exact hx.reads
  · rw [e]; exact hx.ks
  · rw [e]; exact hx.steps

/-- **A pass that succeeds keeps `fp` below `MAX_CELLS`.** -/
theorem walk_pass_fp {plan : Plan} {ks ks' : Array KeccakState} {m m1 m' : Mem ProverAsm.Model.Hints.GPow}
    {r r1 r' : Run} {op : Op} (hl : r.steps < maxSteps) (hfp : r.fp < maxCells)
    (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1)) (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) : r'.fp < maxCells :=
  walkStep_fp (walk_pass_step hl hf hop hr) hfp

end

end ProverX64V3Clmul.Execute.WalkMem
