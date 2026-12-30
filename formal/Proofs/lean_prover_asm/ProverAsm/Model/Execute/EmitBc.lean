module

public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Count

/-!
# The bytecode counts `walk` keeps

A pass of `walk` advances its pc's bytecode count by one and keeps the others (`walkStep_bc`): its
hints keep the counts and the pc (`runHint_bc`, `runHint_frame`), the step advances the pc's count
(`stepAt`), and its instruction keeps them (`runOp_bc`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T]

/-- Close an `OkP` on the bytecode counts: every success returns the run with its counts. -/
local macro "okP_bc" : tactic => `(tactic| repeat' (first
  | with_reducible exact okP_throw _
  | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
  | ((with_reducible refine okP_pure ?_); rfl)
  | split))

theorem okP_bc_allocate (m : Mem T) (r : Run) (ptr size : Nat) :
    OkP (fun y : Mem T × Run ↦ y.2.bytecodeCount = r.bytecodeCount) (allocate m r ptr size) := by
  unfold allocate; okP_bc

/-- **A hint keeps the bytecode counts.** -/
theorem runHint_bc {m : Mem T} {r : Run} {h : RHint} {sid : Nat} {m' : Mem T} {r' : Run}
    (hr : runHint m r h sid = .ok (m', r')) : r'.bytecodeCount = r.bytecodeCount := by
  revert hr
  suffices OkP (fun y : Mem T × Run ↦ y.2.bytecodeCount = r.bytecodeCount) (runHint m r h sid) from
    this (m', r')
  cases h <;> simp only [runHint] <;>
    repeat' (first
      | exact okP_throw _
      | exact okP_bc_allocate _ _ _ _
      | refine okP_bind (okP_any _) fun _ _ ↦ ?_
      | (refine okP_pure ?_; rfl)
      | split)

/-- The hints at a pc keep the bytecode counts and the pc. -/
theorem hintsFold_bc : ∀ {hs : List (RHint × Nat)} {m : Mem T} {r : Run} {m' : Mem T} {r' : Run},
    hs.foldlM (fun (m, r) (h, sid) ↦ runHint m r h sid) (m, r) = .ok (m', r') →
    r'.bytecodeCount = r.bytecodeCount ∧ r'.pc = r.pc
  | [], m, r, m', r', h => by cases h; exact ⟨rfl, rfl⟩
  | (h, sid) :: hs, m, r, m', r', hf => by
    rw [List.foldlM_cons] at hf
    simp only [bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i q hq
      obtain ⟨m1, r1⟩ := q
      obtain ⟨h1, h2⟩ := hintsFold_bc hf
      exact ⟨h1.trans (runHint_bc hq), h2.trans (runHint_frame hq).1⟩

/-- **An instruction keeps the bytecode counts.** -/
theorem runOp_bc {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op}
    {y : Mem T × Run × Array KeccakState} (h : runOp plan ks m r op = .ok y) :
    y.2.1.bytecodeCount = r.bytecodeCount := by
  revert h
  suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ y.2.1.bytecodeCount = r.bytecodeCount)
    (runOp plan ks m r op) from this y
  cases op with
  | xor a b c =>
    rw [runOp_xor, runArith_eq]
    simp only [arithTail, ↓reduceIte, pure_bind, bind_assoc]
    okP_bc
  | mul a b c =>
    rw [runOp_mul, runArith_eq]
    simp only [arithTail, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    okP_bc
  | set o k => simp only [runOp]; okP_bc
  | deref o1 o2 o3 mode => rw [runOp_deref]; simp only; okP_bc
  | jump c d f => simp only [runOp]; okP_bc
  | keccak mo tail b8 cap out x flags => simp only [runOp]; okP_bc

/-- **A pass advances its pc's bytecode count by one and keeps the others.** -/
theorem walkStep_bc {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {y : Mem T × Run × Array KeccakState} (h : walkStep plan ks m r = .ok y) :
    y.2.1.bytecodeCount = fun i ↦ if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i := by
  unfold walkStep at h
  split at h
  · cases h
  rcases hs : stepAt plan ks m r with err | ⟨m', r', ks'⟩ <;> rw [hs] at h
  · cases h
  cases h
  change (stepAt plan ks m r) = _ at hs
  simp only [stepAt, bind, Except.bind] at hs
  split at hs
  · cases hs
  rename_i q hq
  obtain ⟨m1, r1⟩ := q
  obtain ⟨hb, hpc⟩ := hintsFold_bc hq
  have := runOp_bc hs
  simp only at this ⊢
  rw [this, hb, hpc]

theorem foldlM_hintStep (l : List (RHint × Nat)) (mr : Mem T × Run) :
    l.foldlM hintStep mr = l.foldlM (fun (m, r) (h, sid) ↦ runHint m r h sid) mr := by
  congr 1

/-- A pass's hints succeed and keep the pc. -/
theorem walkStep_hints {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {y : Mem T × Run × Array KeccakState} (h : walkStep plan ks m r = .ok y) :
    ∃ m1 r1, (plan.hintsAt r.pc).foldlM hintStep (m, r) = .ok (m1, r1) ∧ r1.pc = r.pc := by
  unfold walkStep at h
  split at h
  · cases h
  rcases hs : stepAt plan ks m r with err | ⟨m', r', ks'⟩ <;> rw [hs] at h
  · cases h
  simp only [stepAt, bind, Except.bind] at hs
  split at hs
  · cases hs
  rename_i q hq
  obtain ⟨m1, r1⟩ := q
  exact ⟨m1, r1, by rw [foldlM_hintStep]; exact hq, (hintsFold_bc hq).2⟩

/-- **A pass's row is at its pc.** -/
theorem stepEmit_pc {plan : Plan} {prog : LeanIsaProgram} {ks : Array KeccakState} {m : Mem T}
    {r : Run} {y : Mem T × Run × Array KeccakState} (h : walkStep plan ks m r = .ok y) :
    (stepEmit plan prog m r).pc = UInt32.ofNat r.pc := by
  obtain ⟨m1, r1, hf, hpc⟩ := walkStep_hints h
  unfold stepEmit stepFrom
  rw [hf]
  dsimp only
  unfold emitOf
  split <;> simp only [hpc]

end

end ProverAsm.Model.Execute
