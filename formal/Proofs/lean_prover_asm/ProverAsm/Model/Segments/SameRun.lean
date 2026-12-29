module

public import ProverAsm.Model.Segments.Lanes
public import ProverAsm.Model.Segments.RunBounds
import ProverAsm.Heavy

/-!
# A run with segments ends as the serial run

- `SameEnd`: two runs of `execute_once` on one input end alike: the same cells, `used`, highest count, unwritten reads, steps, instruction counts, trace steps and `KECCAK` states in
  their order. The memory's pages are not in it: a dispatch reserves pages up to the loop's last heap cell, which no run needs to touch;
- `Mem.Tight`: the serial memory has no page past the one of its last cell, so the pages of the serial run are the fewest (`Mem.Tight.le`).
-/

namespace ProverAsm.Model.Execute.Mem

variable {T : Type} {m m' : Mem T}

@[expose] public section

/-- **No page past the one of the last cell covered.** -/
def Tight (m : Mem T) : Prop := m.pages * page < m.used + page

end

public section

theorem Tight.ensure (h : m.Tight) (c : Nat) : (m.ensure c).Tight := by
  unfold Mem.ensure
  split
  · rename_i hc
    show max m.pages (c / page + 1) * page < c + 1 + page
    have h1 : m.pages * page < m.used + page := h
    have h2 := Nat.div_mul_le_self c page
    rcases Nat.le_total m.pages (c / page + 1) with hl | hl
    · rw [Nat.max_eq_right hl, Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.max_eq_left hl]
      omega
  · exact h

theorem Tight.store {c : Nat} {v : LeanVM.Parameters.E} {b : Bool} (h : m.Tight) (hs : m.store c v = .ok (b, m')) : m'.Tight := by
  rw [Execute.store_eq] at hs
  split at hs
  · cases hs
  · cases hs
    exact h.ensure c

theorem Tight.spreadTo {v : LeanVM.Parameters.E} : ∀ {ps todo todo' : List Nat} {m m' : Mem T}, m.Tight → Mem.spreadTo v ps (todo, m) = .ok (todo', m') → m'.Tight
  | [], _, _, _, _, h, hs => by cases hs; exact h
  | p :: ps, todo, todo', m, m', h, hs => by
    rw [spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      exact (h.store hst).spreadTo hs

theorem Tight.spreadLoop {v : LeanVM.Parameters.E} : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T}, m.Tight → Mem.spreadLoop v n todo m = .ok m' → m'.Tight
  | 0, _, _, _, h, hs => by cases hs; exact h
  | n + 1, todo, m, m', h, hs => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [spreadLoop_nil] at hs; cases hs; exact h
    · rw [spreadLoop_cons] at hs
      split at hs
      · cases hs
      · rename_i todo1 m1 hst
        exact Tight.spreadLoop n (Tight.spreadTo (m := m.setLinks q []) h hst) hs

theorem Tight.put {c : Nat} {v : LeanVM.Parameters.E} (h : m.Tight) (hs : m.put c v = .ok m') : m'.Tight := by
  rw [Execute.put_eq] at hs
  split at hs
  · cases hs
  · rename_i b m1 hst
    have h1 := h.store hst
    split at hs
    · exact Tight.spreadLoop _ h1 hs
    · cases hs; exact h1

theorem Tight.linkTo (h : m.Tight) (x y : Nat) : (m.linkTo x y).Tight := by
  have h1 := h.ensure x
  unfold Mem.linkTo
  dsimp only
  split <;> exact h1

theorem Tight.derefCell {a b : Nat} (h : m.Tight) (hs : m.derefCell a b = .ok m') : m'.Tight := by
  unfold Mem.derefCell at hs
  split at hs
  · exact h.put hs
  · split at hs
    · exact h.put hs
    · cases hs
      exact (h.linkTo a b).linkTo b a

/-- **A tight memory has the fewest pages** of those that cover its cells. -/
theorem Tight.le (h : m.Tight) {P : Nat} (hP : m.used ≤ P * page) : m.pages ≤ P := by
  have h1 : m.pages * page < m.used + page := h
  have h2 : m.pages * page < (P + 1) * page := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)

end

end ProverAsm.Model.Execute.Mem

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable LawfulGPowTable Preserves walkStep_eq_M walkStepM_pres walk walkEmits GInj Arms PlanRel StRelG StreamRel
  ExecError LanesAt lanesAt_nil maxIndex)
open ProverAsm.Model.Trace (CountRow)

@[expose] public section

/-- **Two runs end alike**, but for the memory's links, pages and table. `lanes`: the `KECCAK` states, in their order. -/
structure SameEnd {T : Type} (y y' : WalkState T) : Prop where
  cells : y'.1.cells = y.1.cells
  used : y'.1.used = y.1.used
  counts : y'.1.counts = y.1.counts
  reads : y'.1.unwrittenReads = y.1.unwrittenReads
  steps : y'.2.1.steps = y.2.1.steps
  bc : y'.2.1.bytecodeCount = y.2.1.bytecodeCount
  lanes : y'.2.2 = y.2.2

end

public section

variable {T : Type} [GPowTable T]

theorem mem_tight_preserves : Preserves (M := Mem T) Mem.Tight where
  ensure _ c h := h.ensure c
  written _ _ h := h
  get _ _ h := h
  read _ c h := by
    have h1 := h.ensure c
    show (Mem.read _ c).2.2.pages * _ < (Mem.read _ c).2.2.used + _
    rw [Execute.read_pages, Execute.read_used]
    exact h1
  put _ _ _ _ h hs := h.put hs
  bump _ c h := by
    have h1 := h.ensure c
    show (Mem.bump _ c).2.pages * _ < (Mem.bump _ c).2.used + _
    rw [Execute.bump_pages, Execute.bump_used]
    exact h1
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- What each operation of the serial memory keeps, a serial piece keeps. -/
theorem reaches_pres {P : Mem T → Prop} (hP : Preserves (M := Mem T) P) {plan : Plan} {x t : WalkState T} (h : Reaches (execInterp plan) x t) (hx : P x.1) : P t.1 := by
  induction h with
  | refl => exact hx
  | step _ hst _ ih => exact ih (walkStepM_pres hP hx ((walkStep_eq_M _ _ _ _).trans hst))

/-- The start's memory is tight. -/
theorem startMem_tight {plan : Plan} {v0 v1 : E} {m : Mem T} (h : startMem T plan (v0, v1) = .ok m) : m.Tight := by
  unfold startMem at h
  rcases h0 : (initMem T plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := Execute.mapError_eq_ok h
  have hn : (Mem.new (GPowTable.new (max (plan.prog.size + 2) plan.mainFrame) : T)).Tight := by
    show 0 * Execute.page < 0 + Execute.page
    decide
  exact ((hn.ensure _).put h0).put h1

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.startMem_tight
