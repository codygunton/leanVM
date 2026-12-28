module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the model split at the copy

`Machine::read` for `Segment` (`segments.rs:643`) is `ensure`, `slot`, the abandoned flag of an
unwritten cell, then `bump`. The code copies the cell to the frame between `slot` and `bump`, and
`bump` is the bump kit's (`RowKit.Bump`) from the copy's machine `copyM`:

- `read_eq`: the read is `copyM`'s `bump`, its word the cell's;
- `copyM_own`, `copyM_over`: `copyM` for an own cell (`ensure`'s, abandoned if the cell is not
  written) and for any other (`ReadK.afterOver`);
- `copyM`'s fields: the own ranges, `used`, the rows, `nbump`, the pending counts, `CountsFit`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell CellState)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver over_fields ensure_of)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (slot_fst_congr slot_ensure over_fst
  afterOver_fields)

@[expose] public section

variable {T : Type}

/-- **The read's machine after the copy**: `ensure`, `slot`, abandoned if the cell is not
written. -/
def copyM (s : SegMem T) (c : Nat) : SegMem T :=
  if ((s.ensure c).slot c).1.state ≠ .written then ((s.ensure c).slot c).2.abandon
  else ((s.ensure c).slot c).2

end

public section

variable {T : Type} {s : SegMem T} {c : Nat}

/-- **The read** of `c`: the cell's word, `bump` from the copy's machine. -/
theorem read_eq (s : SegMem T) (c : Nat) :
    s.read c = (((s.ensure c).slot c).1.word, ((copyM s c).bump c).1, ((copyM s c).bump c).2) := by
  unfold SegMem.read copyM
  dsimp only

/-- **The copy keeps the segment's core**: its ranges, the cache, the `GPow`. -/
theorem copyM_core (s : SegMem T) (c : Nat) : SegMem.SameCore s (copyM s c) := by
  have h := (SegMem.ensure_core s c).trans (SegMem.slot_core (s.ensure c) c)
  unfold copyM
  split
  · exact h.trans (SegMem.abandon_core _)
  · exact h

/-- The word read. -/
theorem read_fst (s : SegMem T) (c : Nat) : (s.read c).1 = ((s.ensure c).slot c).1.word := by
  rw [read_eq]

/-- **The machine after the read**: `bump` from the copy's machine. -/
theorem read_snd (s : SegMem T) (c : Nat) : (s.read c).2.2 = ((copyM s c).bump c).2 := by
  rw [read_eq]

/-- `copyM` from the read's cell and machine. -/
theorem copyM_slot_eq {s : SegMem T} {c : Nat} {x : Cell} {t : SegMem T}
    (h : (s.ensure c).slot c = (x, t)) :
    copyM s c = if x.state ≠ .written then t.abandon else t := by
  unfold copyM
  rw [h]

/-- `copyM` of an own cell: `ensure`'s, abandoned if the cell is not written. -/
theorem copyM_own (h : s.own c = true) :
    copyM s c = if (s.mem.cells c).state ≠ .written then (s.ensure c).abandon else s.ensure c := by
  have h1 : (s.ensure c).own c = true := h
  unfold copyM
  simp only [SegMem.slot, h1, ↓reduceIte]
  rfl

/-- `copyM` of any other cell: `afterOver`. -/
theorem copyM_over (h : s.own c = false) : copyM s c = afterOver s c := by
  have h1 : (s.ensure c).own c = false := h
  unfold copyM afterOver
  simp only [SegMem.slot, h1, Bool.false_eq_true, ↓reduceIte]

/-- The read's cell of an own cell. -/
theorem slot_own (h : s.own c = true) : ((s.ensure c).slot c).1 = s.mem.cells c := by
  have h1 : (s.ensure c).own c = true := h
  simp only [SegMem.slot, h1, ↓reduceIte]
  rfl

/-- The read's cell of any other cell: `over`'s. -/
theorem slot_over (h : s.own c = false) : ((s.ensure c).slot c).1 = ((s.ensure c).over c).1 := by
  have h1 : (s.ensure c).own c = false := h
  simp only [SegMem.slot, h1, Bool.false_eq_true, ↓reduceIte]

/-- **`copyM`'s fields**: the memory, the own ranges, `used` raised to `c + 1`, the rows, `nbump`,
the pending counts. -/
theorem copyM_fields (s : SegMem T) (c : Nat) :
    (copyM s c).mem = s.mem ∧ (copyM s c).seg.own = s.seg.own ∧
      (copyM s c).seg.used = max s.seg.used (c + 1) ∧ (copyM s c).seg.rows = s.seg.rows ∧
      (copyM s c).seg.nbump = s.seg.nbump ∧ (copyM s c).seg.pending = s.seg.pending := by
  cases h : s.own c
  · rw [copyM_over h]
    obtain ⟨hm, hown, -, -, hu, hp, hn, -⟩ := over_fields (s.ensure c) c
    have hr := Arith.Reads.over_rows (s.ensure c) c
    unfold afterOver
    dsimp only
    split <;> exact ⟨hm, hown, hu, hr, hn, hp⟩
  · rw [copyM_own h]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ensure` of the copy's cell changes nothing. -/
theorem copyM_ensure (s : SegMem T) (c : Nat) : (copyM s c).ensure c = copyM s c :=
  ensure_of (by rw [(copyM_fields s c).2.2.1]; exact Nat.le_max_right _ _)

/-- The copy keeps whether `c` is own. -/
theorem copyM_own_c (s : SegMem T) (c : Nat) : (copyM s c).own c = s.own c := by
  simp only [SegMem.own, (copyM_fields s c).2.1]

/-- **The copy keeps every slot's count.** -/
theorem copyM_slot (s : SegMem T) (c k : Nat) : ((copyM s c).slot k).1.count = (s.slot k).1.count := by
  cases h : s.own c
  · rw [copyM_over h]
    obtain ⟨hAo, hAm, hAown, hAn, hAp, hAs⟩ := afterOver_fields s c
    by_cases hk : k = c
    · subst hk
      have hownA : (afterOver s k).own k = false := by simp only [SegMem.own, hAown]; exact h
      obtain ⟨o, ho, hoc⟩ := ReadK.over_overlay (s.ensure k) k
      rw [Arith.Reads.slot_fst, hownA, Arith.Reads.slot_fst, h]
      simp only [Bool.false_eq_true, ↓reduceIte, hAo, ho, Option.map_some, Option.getD_some, hoc]
      rw [over_fst]
      rfl
    · congr 1
      refine slot_fst_congr hAown hAn hAp hAs ?_ (by rw [hAm]) (by rw [hAm])
      rw [hAo, Arith.Reads.over_overlay_ne _ hk]
      rfl
  · rw [copyM_own h]
    have e : ∀ t : SegMem T, (t.slot k).1 = (s.slot k).1 → (t.abandon.slot k).1 = (s.slot k).1 :=
      fun t ht ↦ (slot_fst_congr (s := t.abandon) (s' := t) rfl rfl rfl rfl rfl rfl rfl).trans ht
    split
    · exact congrArg Cell.count (e _ (slot_ensure s c k))
    · exact congrArg Cell.count (slot_ensure s c k)

/-- **The copy keeps `CountsFit`.** -/
theorem copyM_fit {j : Nat} {s : SegMem T} (h : CountsFit j s) (c : Nat) : CountsFit j (copyM s c) :=
  fun k ↦ by rw [copyM_slot]; exact h k

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
