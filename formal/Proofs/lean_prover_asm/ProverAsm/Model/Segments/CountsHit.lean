module

public import ProverAsm.Model.Segments.RunRecords
import ProverAsm.Heavy

/-!
# The serial memory's highest count is a cell's count

`Mem.counts` is raised only to the count that a read or a bump gives its cell, and a cell's count never falls. So it is `0` or the count of some cell
(`CountsHit`), and a serial run's highest count is at most the reads of one cell.
-/

namespace ProverAsm.Model.Execute.Mem

variable {T : Type} {m m' : Mem T}

@[expose] public section

/-- **The highest count is `0` or a cell's.** -/
def CountsHit (m : Mem T) : Prop := m.counts = 0 ∨ ∃ k, (m.cells k).count = m.counts

end

public section

theorem SameCounts.countsHit (h : SameCounts m m') (hm : m.CountsHit) : m'.CountsHit := by
  unfold CountsHit
  rw [h.2]
  exact hm.imp_right fun ⟨k, hk⟩ ↦ ⟨k, (h.1 k).trans hk⟩

/-- A cell `c` with one more access, and the highest count raised to it. -/
theorem CountsHit.raise (h : m.CountsHit) {c : Nat} (hc : (m'.cells c).count = (m.cells c).count + 1) (hk : ∀ k, k ≠ c → (m'.cells k).count = (m.cells k).count)
    (hm : m'.counts = max m.counts ((m.cells c).count + 1)) : m'.CountsHit := by
  by_cases hle : (m.cells c).count + 1 ≤ m.counts
  · rw [max_eq_left hle] at hm
    rcases h with h | ⟨k, h⟩
    · omega
    · refine .inr ⟨k, ?_⟩
      rw [hk k fun e ↦ by subst e; omega, h, hm]
  · rw [max_eq_right (by omega)] at hm
    exact .inr ⟨c, hc.trans hm.symm⟩

theorem CountsHit.read (h : m.CountsHit) (c : Nat) : (m.read c).2.2.CountsHit :=
  h.raise (c := c) (by rw [Execute.read_cells]; simp) (fun k hk ↦ by rw [Execute.read_cells]; simp [hk]) (read_counts m c)

theorem CountsHit.bump (h : m.CountsHit) (c : Nat) : (m.bump c).2.CountsHit :=
  h.raise (c := c) (by rw [Execute.bump_cells]; simp) (fun k hk ↦ by rw [Execute.bump_cells]; simp [hk]) (bump_counts m c)

theorem CountsHit.derefCell {a b : Nat} (h : m.CountsHit) (hs : m.derefCell a b = .ok m') : m'.CountsHit := by
  unfold Mem.derefCell at hs
  split at hs
  · exact (sameCounts_put hs).countsHit h
  · split at hs
    · exact (sameCounts_put hs).countsHit h
    · cases hs
      exact ((sameCounts_linkTo m a b).trans (sameCounts_linkTo _ b a)).countsHit h

end

end ProverAsm.Model.Execute.Mem

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable Preserves walkStep_eq_M walkStepM_pres LawfulGPowTable)

public section

variable {T : Type} [GPowTable T]

theorem mem_countsHit_preserves : Preserves (M := Mem T) Mem.CountsHit where
  ensure m c h := (Mem.sameCounts_ensure m c).countsHit h
  written _ _ h := h
  get _ _ h := h
  read _ c h := h.read c
  put _ _ _ _ h hs := (Mem.sameCounts_put hs).countsHit h
  bump _ c h := h.bump c
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- The serial walk keeps `CountsHit`. -/
theorem walk_countsHit {plan : Plan} {stop : Stop} {x : WalkState T} {b : Bool} {t : WalkState T}
    (h : Walk (execInterp plan) stop x (.ok (b, t))) (hx : x.1.CountsHit) : t.1.CountsHit := by
  generalize hr : (Except.ok (b, t) : Except Execute.ExecError (Bool × WalkState T)) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih => exact ih (walkStepM_pres mem_countsHit_preserves hx ((walkStep_eq_M _ _ _ _).trans hst)) hr

/-- The start's memory has it. -/
theorem startMem_countsHit {plan : Plan} {v0 v1 : E} {m : Mem T} (h : startMem T plan (v0, v1) = .ok m) : m.CountsHit := by
  unfold startMem at h
  rcases h0 : (initMem T plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := Execute.mapError_eq_ok h
  have hi : (initMem T plan).CountsHit := (Mem.sameCounts_ensure _ _).countsHit (.inl rfl)
  exact (Mem.sameCounts_put h1).countsHit ((Mem.sameCounts_put h0).countsHit hi)

/-! ## A serial walk is `walk`'s -/

/-- The rows of a walk are determined. -/
theorem WalkRows.det {S Er α : Type} {I : Interp S Er} {row : S → α} {stop : Stop} {s : S} {rs rs' : List α} (h : WalkRows I row stop s rs)
    (h' : WalkRows I row stop s rs') : rs = rs' := by
  have no : ∀ {s t : S}, I.head s = .ok false → reached I stop s = false → I.step s = .ok t →
      ¬ (I.head s ≠ .ok false ∨ reached I stop s = true ∨ ∃ e, I.step s = .error e) := fun h1 h2 h3 h ↦ by
    rcases h with h | h | ⟨e, h⟩
    · exact h h1
    · rw [h2] at h; cases h
    · rw [h3] at h; cases h
  induction h generalizing rs' with
  | done hd =>
    cases h' with
    | done => rfl
    | next h1 h2 h3 => exact absurd hd (no h1 h2 h3)
  | next h1 h2 h3 _ ih =>
    cases h' with
    | done hd => exact absurd hd (no h1 h2 h3)
    | next _ _ h3' h4 =>
      rw [h3] at h3'
      cases h3'
      rw [ih h4]

/-- The rows by another view of the state. -/
theorem WalkRows.map {S Er α β : Type} {I : Interp S Er} {row : S → α} {stop : Stop} {s : S} {rs : List α} (f : α → β) (h : WalkRows I row stop s rs) :
    WalkRows I (fun s ↦ f (row s)) stop s (rs.map f) := by
  induction h with
  | done hd => exact .done hd
  | next h1 h2 h3 _ ih => exact .next h1 h2 h3 ih

/-- **A serial walk to the end, with the emits of the states that it passes, is `walk` with `walkEmits`.** -/
theorem runSteps_of_walk [LawfulGPowTable T] [SharedGPowTable T] {plan : Plan} {prog : LeanIsaProgram} (hsz : plan.prog.size ≤ 2 ^ 29) {v0 v1 : E} {m : Mem T}
    {y : WalkState T} {es : List Trace.Emit} (hm : startMem T plan (v0, v1) = .ok m) (hc : m.Clean)
    (hW : Walk (execInterp plan) .never (m, run0 plan, #[]) (.ok (false, y))) (hR : WalkRows (execInterp plan) (memEmit plan prog) .never (m, run0 plan, #[]) es)
    (threads : Nat) : RunSteps T plan prog threads false (v0, v1) y es := by
  refine ⟨m, hm, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have h := Walk.det (walk_never plan #[] m (run0 plan)) hW
    rcases hw : Execute.walk plan .never #[] m (run0 plan) with e | ⟨b, m', r', ks'⟩ <;> rw [hw] at h
    · cases h
    · cases h
      exact ⟨false, rfl⟩
  · obtain ⟨rs, hrs⟩ := hW.rows (serialRow plan prog)
    exact ((hrs.map (·.emit)).det hR).symm.trans (walkRows_halt hW (walkRows_count hsz hrs hc).1).symm

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.walk_countsHit
#guard_axioms ProverAsm.Model.Segments.runSteps_of_walk
