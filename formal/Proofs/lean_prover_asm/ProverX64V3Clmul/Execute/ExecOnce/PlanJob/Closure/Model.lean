module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Model

/-!
# `Plan::new::{closure#0}`: the model's facts the closure's proof uses

- `numberTask_concat`: a task's numbering one hint on;
- `NumInv`, `numberTask_inv`: the numbering's bounds (fewer names than hints, one number per hint,
  each name's pops at most the hints, each number a name's index or `NO_MARK`);
- `rem_task`: the iterator at a task's start has the task's hints left;
- `taskHints_length_le`: a task's hints are among all the lists'.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)

public section

/-- **A task's numbering one hint on.** -/
theorem numberTask_concat (hs : List RHint) (x : RHint) :
    numberTask (hs ++ [x]) = numberStep (numberTask hs) x := by
  simp [numberTask, List.foldl_append]

/-- The numbering's bounds after `n` hints. -/
structure NumInv (st : List (String × Nat) × List Nat × Bool) (n : Nat) : Prop where
  names : st.1.length ≤ n
  ids : st.2.1.length = n
  pops : ∀ i (h : i < st.1.length), st.1[i].2 ≤ n
  vals : ∀ v ∈ st.2.1, v < st.1.length ∨ v = noMark

theorem NumInv.step {st : List (String × Nat) × List Nat × Bool} {n : Nat} (h : NumInv st n)
    (x : RHint) : NumInv (numberStep st x) (n + 1) := by
  obtain ⟨names, ids, pr⟩ := st
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  unfold numberStep
  cases hx : x.streamName with
  | none =>
    refine ⟨by simp only; omega, by simp [h2], fun i hi => by simp only at hi ⊢; have := h3 i hi; omega,
      fun v hv => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact h4 v hv
    · exact .inr rfl
  | some k =>
    simp only
    have hle : names.findIdx (·.1 == k) ≤ names.length := List.findIdx_le_length
    by_cases hs : names.findIdx (·.1 == k) < names.length
    · simp only [hs, ↓reduceIte]
      refine ⟨by simp; omega, by simp [h2], fun i hi => ?_, fun v hv => ?_⟩
      · simp only [List.length_modify] at hi
        simp only [List.getElem_modify]
        split
        · have := h3 i hi; simp only; omega
        · have := h3 i hi; omega
      · simp only [List.mem_append, List.mem_singleton, List.length_modify] at hv ⊢
        rcases hv with hv | rfl
        · exact h4 v hv
        · exact .inl hs
    · have heq : names.findIdx (·.1 == k) = names.length := by omega
      simp only [heq, Nat.lt_irrefl, ↓reduceIte]
      refine ⟨by simp; omega, by simp [h2], fun i hi => ?_, fun v hv => ?_⟩
      · simp only [List.length_modify, List.length_append, List.length_singleton] at hi
        simp only [List.getElem_modify]
        split
        · rename_i hi'
          subst hi'
          simp
        · rename_i hi'
          rw [List.getElem_append_left (by omega)]
          have := h3 i (by omega); omega
      · simp only [List.mem_append, List.mem_singleton, List.length_modify, List.length_append,
          List.length_singleton] at hv ⊢
        rcases hv with hv | rfl
        · rcases h4 v hv with h | h
          · exact .inl (by omega)
          · exact .inr h
        · exact .inl (by omega)

/-- **The numbering's bounds** after a task's hints `hs`. -/
theorem numberTask_inv (hs : List RHint) : NumInv (numberTask hs) hs.length := by
  induction hs using List.reverseRecOn with
  | nil => exact ⟨by simp [numberTask], by simp [numberTask], fun i hi => by simp [numberTask] at hi,
      fun v hv => by simp [numberTask] at hv⟩
  | append_singleton hs x ih =>
    rw [numberTask_concat, List.length_append, List.length_singleton]
    exact ih.step x

/-- A name's pops in the numbering, by membership. -/
theorem NumInv.pops_mem {st : List (String × Nat) × List Nat × Bool} {n : Nat} (h : NumInv st n)
    {x : String × Nat} (hx : x ∈ st.1) : x.2 ≤ n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h.pops i hi

/-- **The iterator at a task's start has the task's hints left.** -/
theorem rem_task (ls : List (List RHint × Nat)) {t : Nat} (ht : listsPerTask * t ≤ ls.length) :
    (IterPos.mk (listsPerTask * t) (min (listsPerTask * t + listsPerTask) ls.length) none).rem ls =
      taskHints ls t := by
  simp only [IterPos.rem, List.nil_append, taskHints]
  have hl : (ls.drop (listsPerTask * t)).length = ls.length - listsPerTask * t := List.length_drop
  have hmin : min (listsPerTask * t + listsPerTask) ls.length - listsPerTask * t =
      min listsPerTask (ls.drop (listsPerTask * t)).length := by rw [hl]; omega
  rw [hmin, ← List.take_take, List.take_length, Nat.mul_comm]

/-- **A task's hints are among all the lists'.** -/
theorem taskHints_length_le (ls : List (List RHint × Nat)) (t : Nat) :
    (taskHints ls t).length ≤ (ls.flatMap (·.1)).length := by
  have h : ls = ls.take (t * listsPerTask) ++ ((ls.drop (t * listsPerTask)).take listsPerTask ++
      (ls.drop (t * listsPerTask)).drop listsPerTask) := by
    rw [List.take_append_drop, List.take_append_drop]
  conv => rhs; rw [h]
  simp only [taskHints, List.flatMap_append, List.length_append]
  omega

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
