module

public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.WalkEntries

/-!
# `walk`'s model, as the loop's pieces meet it

The machine code runs `walk`'s loop (`ProverAsm.Model.Execute.walk`) a pass at a time: the head's
tests, the hints at the pc one by one, the g-power cover and the bytecode count, the op. These
lemmas cut the model the same way.

- `hintsUpTo`: the state after a list's first `i` hints.
- `walk_halt`, `walk_haltErr`, `walk_reached`, and their `walkEmits`: the head's exits.
- `walk_pass`, `walkEmits_pass`: a pass whose hints and op succeed is one step of the recursion,
  its row `emitOf` from the state the op runs from. `walk_pass_streams`: it keeps the streams' count.
- `walk_passErr`: a pass whose hints or op fail ends the walk in an error.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable {T : Type} [GPowTable T] {prog : LeanIsaProgram}

/-- The model's state after `i` hints of a list, from `(m, r)`. -/
def hintsUpTo (hs : List (RHint × Nat)) (i : Nat) (m : Mem T) (r : Run) : Except Fault (Mem T × Run) :=
  (hs.take i).foldlM hintStep (m, r)

theorem hintsUpTo_zero (hs : List (RHint × Nat)) (m : Mem T) (r : Run) :
    hintsUpTo hs 0 m r = .ok (m, r) := by
  simp [hintsUpTo]; rfl

/-- One more hint. -/
theorem hintsUpTo_succ {hs : List (RHint × Nat)} {i : Nat} (hi : i < hs.length) {m m1 : Mem T}
    {r r1 : Run} (h : hintsUpTo hs i m r = .ok (m1, r1)) :
    hintsUpTo hs (i + 1) m r = runHint m1 r1 hs[i].1 hs[i].2 := by
  unfold hintsUpTo at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldlM_append, h]
  simp only [List.foldlM_cons, List.foldlM_nil]
  show (runHint m1 r1 hs[i].1 hs[i].2 >>= fun x ↦ pure x) = _
  cases runHint m1 r1 hs[i].1 hs[i].2 <;> rfl

theorem hintsUpTo_all {hs : List (RHint × Nat)} (m : Mem T) (r : Run) :
    hintsUpTo hs hs.length m r = hs.foldlM hintStep (m, r) := by
  simp [hintsUpTo]

/-- A failed hint fails the list. -/
theorem hints_error {hs : List (RHint × Nat)} {i : Nat} (hi : i < hs.length) {m m1 : Mem T}
    {r r1 : Run} (h : hintsUpTo hs i m r = .ok (m1, r1)) {f : Fault}
    (hf : runHint m1 r1 hs[i].1 hs[i].2 = .error f) :
    hs.foldlM hintStep (m, r) = .error f := by
  have h1 := hintsUpTo_succ hi h
  rw [hf] at h1
  rw [← List.take_append_drop (i + 1) hs, List.foldlM_append]
  rw [show (hs.take (i + 1)).foldlM hintStep (m, r) = .error f from h1]
  rfl

/-! ## The head -/

/-- The halting state: `walk` returns `false` there, handing nothing. -/
theorem walk_halt {plan : Plan} {stop : Stop} {ks : Array KeccakState} {m : Mem T} {r : Run}
    (h : walkHead plan r = .ok true) :
    walk plan stop ks m r = .ok (false, m, r, ks) ∧ walkEmits plan prog stop ks m r = [] := by
  constructor
  · rw [walk]; simp only [h]; rfl
  · rw [walkEmits]; simp only [h]

/-- An error at the head: `walk` fails, handing nothing. -/
theorem walk_haltErr {plan : Plan} {stop : Stop} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {e : ExecError} (h : walkHead plan r = .error e) :
    walk plan stop ks m r = .error e ∧ walkEmits plan prog stop ks m r = [] := by
  constructor
  · rw [walk]; simp only [h]; rfl
  · rw [walkEmits]; simp only [h]

/-- The stop reached: `walk` returns `true`, handing nothing. -/
theorem walk_reached {plan : Plan} {stop : Stop} {ks : Array KeccakState} {m : Mem T} {r : Run}
    (hh : walkHead plan r = .ok false) (hs : plan.reached stop r = true) :
    walk plan stop ks m r = .ok (true, m, r, ks) ∧ walkEmits plan prog stop ks m r = [] := by
  constructor
  · rw [walk]; simp only [hh, hs, ↓reduceIte]; rfl
  · rw [walkEmits]; simp only [hh, hs, ↓reduceIte]

/-- The step limit: `walk` fails, handing nothing. -/
theorem walk_limit {plan : Plan} {stop : Stop} {ks : Array KeccakState} {m : Mem T} {r : Run}
    (hh : walkHead plan r = .ok false) (hs : plan.reached stop r = false)
    (hl : maxSteps ≤ r.steps) :
    (∃ e, walk plan stop ks m r = .error e) ∧ walkEmits plan prog stop ks m r = [] := by
  have hw : walkStep plan ks m r = .error ⟨r.pc, .stepLimit⟩ := by
    unfold walkStep; simp only [hl, ↓reduceIte]; rfl
  constructor
  · refine ⟨⟨r.pc, .stepLimit⟩, ?_⟩
    rw [walk]; simp only [hh, hs, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all; rfl
  · rw [walkEmits]; simp only [hh, hs, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all

/-! ## A pass -/

/-- The state the op runs from: past the hints, the g-power cover, the bytecode count at `pc`. -/
def opFrom (m1 : Mem T) (r1 : Run) : Mem T × Run :=
  (m1.gGrow (max (r1.pc + 2) r1.fp),
    { r1 with bytecodeCount := fun i ↦ if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i })

/-- **A pass that succeeds**: the hints from `(m, r)` give `(m1, r1)`, the op from `opFrom m1 r1`
gives `(m', r', ks')`: `walk` and the rows go on from `(m', r'` with the step counted`, ks')`, the
pass's row `emitOf` of the op's state. -/
theorem walk_pass {plan : Plan} {stop : Stop} {ks ks' : Array KeccakState}
    {m m1 m' : Mem T} {r r1 r' : Run} {op : Op}
    (hh : walkHead plan r = .ok false) (hs : plan.reached stop r = false)
    (hl : r.steps < maxSteps) (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1))
    (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .ok (m', r', ks')) :
    walk plan stop ks m r = walk plan stop ks' m' { r' with steps := r.steps + 1 } ∧
      walkEmits plan prog stop ks m r = emitOf prog (opFrom m1 r1).1 (opFrom m1 r1).2 op ::
        walkEmits plan prog stop ks' m' { r' with steps := r.steps + 1 } := by
  have hst : stepAt plan ks m r = .ok (m', r', ks') := by
    rw [stepAt_eq, hf]
    simp only [opFrom] at hr
    rw [← hop] at hr
    exact hr
  have hw : walkStep plan ks m r = .ok (m', { r' with steps := r.steps + 1 }, ks') := by
    unfold walkStep
    simp only [show ¬ maxSteps ≤ r.steps by omega, ↓reduceIte, hst]
    rfl
  have he : stepEmit plan prog m r = emitOf prog (opFrom m1 r1).1 (opFrom m1 r1).2 op := by
    unfold stepEmit stepFrom
    rw [hf, ← hop]
    rfl
  constructor
  · rw [walk_eq_step hh hs, hw]; rfl
  · rw [walkEmits]
    simp only [hh, hs, Bool.false_eq_true, ↓reduceIte]
    split
    · simp_all
    · rename_i x h
      rw [hw] at h
      cases h
      rw [he]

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

/-- **A pass whose hints fail** fails the walk. -/
theorem walk_hintErr {plan : Plan} {stop : Stop} {ks : Array KeccakState}
    {m : Mem T} {r : Run} {f : Fault}
    (hh : walkHead plan r = .ok false) (hs : plan.reached stop r = false)
    (hl : r.steps < maxSteps) (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .error f) :
    ∃ e, walk plan stop ks m r = .error e := by
  have hw : walkStep plan ks m r = .error ⟨r.pc, f⟩ := by
    unfold walkStep
    simp only [show ¬ maxSteps ≤ r.steps by omega, ↓reduceIte, stepAt_eq, hf]
    rfl
  exact ⟨_, by rw [walk_eq_step hh hs, hw]; rfl⟩

/-- **A pass whose op fails** fails the walk. -/
theorem walk_opErr {plan : Plan} {stop : Stop} {ks : Array KeccakState}
    {m m1 : Mem T} {r r1 : Run} {op : Op} {f : Fault}
    (hh : walkHead plan r = .ok false) (hs : plan.reached stop r = false)
    (hl : r.steps < maxSteps) (hf : (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1))
    (hop : plan.prog[r1.pc]! = op)
    (hr : runOp plan ks (opFrom m1 r1).1 (opFrom m1 r1).2 op = .error f) :
    ∃ e, walk plan stop ks m r = .error e := by
  have hw : walkStep plan ks m r = .error ⟨r.pc, f⟩ := by
    unfold walkStep
    simp only [show ¬ maxSteps ≤ r.steps by omega, ↓reduceIte, stepAt_eq, hf]
    simp only [opFrom] at hr
    rw [← hop] at hr
    simp only [bind, Except.bind, hr]
    rfl
  exact ⟨_, by rw [walk_eq_step hh hs, hw]; rfl⟩

end

end ProverX64V3Clmul.Execute.WalkMem
