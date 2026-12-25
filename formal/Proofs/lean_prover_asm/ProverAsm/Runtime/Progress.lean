module

public import ProverAsm.Runtime.Realize

/-! # The machine of a dispatch does not hang

Two facts of a job that is `Safe`. Together: each run of the machine is finite, and it stops only at the END or at a stop entry.

- `todo_start`, `todo_move`, `todo_ret`: the pair (tasks not taken, segments left of the running claims) gets smaller, in
  the lexicographic order, at every move of the machine. No fairness is used.
- `Safe.progress`: a state that is not the END has a move: a claim to start, a claim to return, or a claim whose segment ends in
  another way than WAIT. A claim with an open call of `Once::call` never waits, and with no open call nobody waits.

This is about the abstract machine. That the real workers run as it, and get processor time (`FairWorkers`), is assumed (`TCB-runtime.md`). -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- What worker `w` still has to do: its segments, and its return. -/
def Conf.leftOf (C : Conf) (w : Nat) : Nat := match C.thr w with
  | none => 0
  | some r => r.left + 1

/-- The tasks that no claim has, and what the running claims of the `T` workers still have to do. -/
def Conf.todo (D : Disp) (C : Conf) : Nat × Nat := (D.job.tasks - C.next, ((List.range D.T).map C.leftOf).sum)

theorem sum_map_lt {f g : Nat → Nat} : ∀ {l : List Nat} {w : Nat}, w ∈ l → l.Nodup → (∀ v ∈ l, v ≠ w → g v = f v) →
    g w < f w → (l.map g).sum < (l.map f).sum
  | a :: l, w, hw, hn, he, hlt => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
    simp only [List.map_cons, List.sum_cons]
    by_cases e : a = w
    · subst e
      rw [List.map_congr_left fun v hv ↦ he v (List.mem_cons_of_mem _ hv) fun e ↦ ha (e ▸ hv)]
      omega
    · have := sum_map_lt ((List.mem_cons.1 hw).resolve_left (Ne.symm e)) hn
        (fun v hv ↦ he v (List.mem_cons_of_mem _ hv)) hlt
      rw [he a List.mem_cons_self e]
      omega

/-- A move of worker `w` leaves the other workers' counts. -/
theorem leftOf_moved {D : Disp} {C C' : Conf} {w : Nat} {x : Option Running} {d : DataMem} {γ : Ghost} {n : Nat}
    (h : C.Moved D w x d γ n C') {v : Nat} (hv : v ≠ w) : C'.leftOf v = C.leftOf v := by
  obtain ⟨-, -, -, -, h⟩ := h
  unfold Conf.leftOf
  cases e : C.thr v with
  | none => rw [(h v hv).1 e]
  | some r => obtain ⟨M, hM, -⟩ := (h v hv).2 r e; rw [hM]

/-- START takes at least one task. -/
theorem todo_start {D : Disp} {C C' : Conf} {c : Claim} {x : Option Running} {d : DataMem} {γ : Ghost}
    (h : C.Moved D c.worker x d γ c.stop C') (hc : ClaimOf D.T D.job.tasks c) (hs : c.start = C.next) :
    Prod.Lex (· < ·) (· < ·) (C'.todo D) (C.todo D) := by
  refine Prod.Lex.left _ _ ?_
  rw [h.2.1]
  have := hc.1
  have := hc.2.1
  omega

/-- A move that takes no task and leaves worker `w` less to do. -/
theorem todo_less {D : Disp} {C C' : Conf} {w : Nat} {x : Option Running} {d : DataMem} {γ : Ghost}
    (h : C.Moved D w x d γ C.next C') (hw : w < D.T) (hlt : C'.leftOf w < C.leftOf w) :
    Prod.Lex (· < ·) (· < ·) (C'.todo D) (C.todo D) := by
  unfold Conf.todo
  rw [h.2.1]
  exact Prod.Lex.right _ (sum_map_lt (List.mem_range.2 hw) List.nodup_range (fun v _ hv ↦ leftOf_moved h hv) hlt)

/-- SEGMENT. -/
theorem todo_move {D : Disp} {C C' : Conf} {w k : Nat} {r : Running} {st : MachineState} {on : Option OnceRun}
    {d : DataMem} {γ : Ghost} (h : C.Moved D w (some { r with left := k, st := st, once := on }) d γ C.next C')
    (hw : w < D.T) (hr : C.thr w = some r) (hk : r.left = k + 1) : Prod.Lex (· < ·) (· < ·) (C'.todo D) (C.todo D) :=
  todo_less h hw (by unfold Conf.leftOf; rw [h.2.2.2.1, hr]; simp only; omega)

/-- RETURN. -/
theorem todo_ret {D : Disp} {C C' : Conf} {w : Nat} {r : Running} {d : DataMem} {γ : Ghost}
    (h : C.Moved D w none d γ C.next C') (hw : w < D.T) (hr : C.thr w = some r) :
    Prod.Lex (· < ·) (· < ·) (C'.todo D) (C.todo D) :=
  todo_less h hw (by unfold Conf.leftOf; rw [h.2.2.2.1, hr]; simp only; omega)

/-- There is no infinite run: the order on what is left is well founded. -/
theorem todo_wf (D : Disp) : WellFounded fun C' C : Conf ↦ Prod.Lex (· < ·) (· < ·) (C'.todo D) (C.todo D) :=
  InvImage.wf _ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf

variable [Host]

/-- **A state that is not the END has a move.** In a state that the invariant of a safe job admits, all workers idle and all
tasks taken is the END; else an idle worker can start a claim, or a claim has no segment left and no open call, and returns, or a
claim has a segment left and cannot WAIT, whatever word it calls on: `Safe.move` then gives its next boundary, or a stop. -/
theorem Safe.progress {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
    {fp : X → Conf → Nat → Foot} (h : Safe D Post Inv fp) {x : X} {C : Conf} (hI : Inv x C) :
    ((∀ w, C.thr w = none) ∧ D.job.tasks ≤ C.next) ∨ ((∀ w, C.thr w = none) ∧ C.next < D.job.tasks) ∨
      (∃ w r, C.thr w = some r ∧ r.left = 0 ∧ r.once = none) ∨
      ∃ w r k, C.thr w = some r ∧ r.left = k + 1 ∧ ∀ a, ¬ (r.once = none ∧ C.held w a) := by
  by_cases h0 : ∀ w, C.thr w = none
  · rcases Nat.lt_or_ge C.next D.job.tasks with h1 | h1
    · exact .inr (.inl ⟨h0, h1⟩)
    · exact .inl ⟨h0, h1⟩
  refine .inr (.inr ?_)
  -- a claim with an open call if there is one, else any running claim
  obtain ⟨w, r, hr, hno⟩ : ∃ w r, C.thr w = some r ∧ ∀ a, ¬ (r.once = none ∧ C.held w a) := by
    by_cases ho : ∃ w r o, C.thr w = some r ∧ r.once = some o
    · obtain ⟨w, r, o, hr, ho⟩ := ho
      exact ⟨w, r, hr, fun a ha ↦ by rw [ho] at ha; cases ha.1⟩
    · obtain ⟨w, hw⟩ := Classical.not_forall.1 h0
      cases hr : C.thr w with
      | none => exact absurd hr hw
      | some r => exact ⟨w, r, hr, fun a ⟨_, v, r', o, _, h1, h2, _⟩ ↦ ho ⟨v, r', o, h1, h2⟩⟩
  cases hl : r.left with
  | zero => exact .inl ⟨w, r, hr, hl, (h.ret x C w r hI hr hl).1.1⟩
  | succ k => exact .inr ⟨w, r, k, hr, hl, hno⟩

end

end ProverAsm.Runtime
