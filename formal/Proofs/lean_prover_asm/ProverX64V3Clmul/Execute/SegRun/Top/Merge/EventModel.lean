module

public import ProverAsm.Model.Segments.SegMachine

/-!
# The merge's events in `segments::run`: the model, by the code's cases

The merge replays the segment's events in order (`replay`, `segments.rs:408-428`). The code inlines `Mem::put` and
`Mem::deref_cell` and calls `Mem::grow`, `Mem::conflict`, `Mem::spread` and `Mem::link`; here is what the model gives in
each of its branches:

- `put_conflict`, `put_plain`, `put_linked`: `Mem::put` by the state of the cell, memory grown to it (`ensure`);
- `replay_put`, `replay_skip`, `replay_held`, `replay_deref`, `replay_unwritten`: an event by the cells in the next
  segment's first frame (`skip`), which the merge does not write.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Segments (replay memCell)

variable {T : Type}

public section

/-! ## `Mem::put` -/

section
variable {m : Mem T} {c : Nat} {v : E}

/-- A cell of `c`'s grown memory is as before. -/
theorem ensure_cells (c i : Nat) : (m.ensure c).cells i = m.cells i := by
  unfold Mem.ensure
  split <;> rfl

theorem ensure_used (c : Nat) : c < (m.ensure c).used := by
  unfold Mem.ensure
  split
  · exact Nat.lt_succ_self c
  · omega

/-- **A written cell of another word**: a conflict. -/
theorem put_conflict (hs : (m.cells c).state = .written) (hw : (m.cells c).word ≠ v) :
    (m.put c v).toOption = none := by
  unfold Mem.put Mem.store
  simp only [ensure_cells, hs, hw, ne_eq, not_false_eq_true, and_self, ite_true]
  rfl

/-- The memory that `Mem::store` leaves. -/
@[expose] def stored (m : Mem T) (c : Nat) (v : E) : Mem T :=
  (m.ensure c).setCell c { m.cells c with word := v, state := .written }

theorem store_ok (h : ¬((m.cells c).state = .written ∧ (m.cells c).word ≠ v)) :
    m.store c v = .ok ((m.cells c).state == .linked, stored m c v) := by
  unfold Mem.store
  simp only [ensure_cells]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  rfl

/-- **An unwritten cell, or one that holds the word**: the store alone. -/
theorem put_plain (h : ¬((m.cells c).state = .written ∧ (m.cells c).word ≠ v)) (hl : (m.cells c).state ≠ .linked) :
    (m.put c v).toOption = some (stored m c v) := by
  unfold Mem.put
  rw [store_ok h, show ((m.cells c).state == .linked) = false from beq_eq_false_iff_ne.mpr hl]
  rfl

/-- **A linked cell**: the store, then the word carried to the cells linked to it. -/
theorem put_linked (hl : (m.cells c).state = .linked) :
    (m.put c v).toOption = ((stored m c v).spread c v).toOption := by
  unfold Mem.put
  rw [store_ok (by rw [hl]; exact fun h ↦ by cases h.1), hl]
  rfl

theorem isWritten_iff : m.isWritten c = true ↔ c < m.used ∧ (m.cells c).state = .written := by
  by_cases h : c < m.used
  · simp only [Mem.isWritten, Mem.covered, h, ite_true, beq_iff_eq, true_and]
  · simp only [Mem.isWritten, Mem.covered, h, ite_false, false_and, Bool.false_eq_true]

theorem word_of_lt (h : c < m.used) : m.word c = (m.cells c).word := by
  unfold Mem.word Mem.covered
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem memCell_of_lt (h : c < m.used) : memCell m c = m.cells c := by
  unfold memCell Mem.covered
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

end

/-! ## An event -/

section
variable {skip : Nat → Bool} {m : Mem T} {a b c : Nat} {v : E}

/-- A store to a cell the merge does not write. -/
theorem replay_skip (h : skip c = true) : replay skip m (.put c v) = some m := by
  simp only [replay, h, ite_true]

/-- **A store.** -/
theorem replay_put (h : skip c = false) : replay skip m (.put c v) = (m.put c v).toOption := by
  simp only [replay, h, Bool.false_eq_true, ite_false]

/-- **A link of two cells the merge writes.** -/
theorem replay_deref (ha : skip a = false) (hb : skip b = false) :
    replay skip m (.link a b) = (m.derefCell a b).toOption := by
  simp only [replay, ha, hb]

/-- Its first cell written: a store of its word to the second. -/
theorem deref_left (h : a < m.used) (hs : (m.cells a).state = .written) :
    m.derefCell a b = m.put b (m.cells a).word := by
  unfold Mem.derefCell
  rw [ite_eq_left_of_eq_true _ _ (eq_true (isWritten_iff.mpr ⟨h, hs⟩)), word_of_lt h]

/-- Its second cell alone written: a store of its word to the first. -/
theorem deref_right (ha : ¬(a < m.used ∧ (m.cells a).state = .written)) (h : b < m.used)
    (hs : (m.cells b).state = .written) : m.derefCell a b = m.put a (m.cells b).word := by
  unfold Mem.derefCell
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ha (isWritten_iff.mp h)),
    ite_eq_left_of_eq_true _ _ (eq_true (isWritten_iff.mpr ⟨h, hs⟩)), word_of_lt h]

/-- Neither written: the link. -/
theorem deref_link (ha : ¬(a < m.used ∧ (m.cells a).state = .written))
    (hb : ¬(b < m.used ∧ (m.cells b).state = .written)) : m.derefCell a b = .ok (m.link a b) := by
  unfold Mem.derefCell
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ha (isWritten_iff.mp h)),
    ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hb (isWritten_iff.mp h))]
  rfl

/-- **A link inside the next segment's first frame** fails the merge. -/
theorem replay_both (ha : skip a = true) (hb : skip b = true) : replay skip m (.link a b) = none := by
  simp only [replay, ha, hb]

/-- **A link into that frame**: both cells written alike, or the merge fails. -/
theorem replay_held (h : skip a ≠ skip b) : replay skip m (.link a b) =
    if (a < m.used ∧ (m.cells a).state = .written) ∧ (b < m.used ∧ (m.cells b).state = .written) ∧
      (m.cells a).word = (m.cells b).word then some m else none := by
  have key : replay skip m (.link a b) =
      if (m.isWritten a && m.isWritten b && (memCell m a).word == (memCell m b).word) = true then some m else none := by
    cases ha : skip a <;> cases hb : skip b
    · exact absurd (ha.trans hb.symm) h
    · simp only [replay, ha, hb]
    · simp only [replay, ha, hb]
    · exact absurd (ha.trans hb.symm) h
  rw [key]
  refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
  rw [Bool.and_eq_true, Bool.and_eq_true, isWritten_iff, isWritten_iff, beq_iff_eq, and_assoc]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ?_
  rw [memCell_of_lt h1.1, memCell_of_lt h2.1]

/-- **A cell the segment found unwritten**: the merge fails when it is written now. -/
theorem replay_unwritten : replay skip m (.unwritten c) =
    if skip c = false ∧ c < m.used ∧ (m.cells c).state = .written then none else some m := by
  have key : replay skip m (.unwritten c) = if (skip c || !m.isWritten c) = true then some m else none := by
    simp only [replay]
  rw [key]
  by_cases h : skip c = false ∧ c < m.used ∧ (m.cells c).state = .written
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), h.1, isWritten_iff.mpr h.2]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    cases hs : skip c
    · rw [Bool.eq_false_iff.mpr fun hw ↦ h ⟨hs, isWritten_iff.mp hw⟩]
      rfl
    · rfl

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
