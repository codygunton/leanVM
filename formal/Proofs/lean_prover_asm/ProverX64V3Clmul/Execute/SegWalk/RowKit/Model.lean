module

public import ProverAsm.Model.Segments.SegMachine

/-!
# `Segment`'s `bump` and `row`, inlined: the model's steps as the code takes them

`walk::<Segment>` inlines `Machine::bump` (`segments.rs:659`) and `Machine::row` (`segments.rs:689`).

- `bump_own_eq`, `bump_other`: `bump(c)` on an own cell (its page's cell, `counts` raised) and on any
  other (`over`'s cell, the pending count pushed); both raise `used` (`ensure`) and `nbump`.
- `drained s t i`: the machine after the code's drain of the pending counts has moved the first
  `i` into the fixups, as rows of table `t`'s next row; the code empties the pending counts' `Vec`
  first (`Vec::drain(..)`), so `pending` is empty throughout. `drained_succ` is one pass of the
  loop, `row_eq` the end: `nbump` cleared and the table's rows raised.
-/

namespace ProverAsm.Model.Segments.SegMem

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Cell)

variable {T : Type} (s : SegMem T) (c : Nat)

@[expose] public section

/-- The fixup of pending count `p` in table `t`'s next row. -/
def fixupOf (s : SegMem T) (t : Nat) (p : Nat × Nat) : Fixup := ⟨t, s.seg.rows t, p.1, p.2⟩

/-- **The drain's first `i` passes**: the first `i` pending counts moved into the fixups, the
pending counts' `Vec` empty. -/
def drained (s : SegMem T) (t i : Nat) : SegMem T :=
  { s with
    seg.fixups := s.seg.fixups ++ (s.seg.pending.extract 0 i).map (s.fixupOf t)
    seg.pending := #[] }

end

public section

theorem bump_own_eq (h : s.own c = true) :
    (s.bump c).2 =
      { s with
        mem := s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 }
        seg.used := max s.seg.used (c + 1)
        seg.counts := max s.seg.counts ((s.mem.cells c).count + 1)
        seg.nbump := s.seg.nbump + 1 } := by
  have h' : (s.ensure c).own c = true := h
  simp only [bump, slot, setSlot, h', ↓reduceIte]
  rfl

theorem bump_other (h : s.own c = false) :
    (s.bump c).2 =
      let r := (s.ensure c).over c
      let s' := r.2.setSlot c { r.1 with count := r.1.count + 1 }
      { s' with
        seg.pending := s'.seg.pending.push (s'.seg.nbump, c)
        seg.nbump := s'.seg.nbump + 1 } := by
  have h' : (s.ensure c).own c = false := h
  unfold bump
  simp only [slot, h', Bool.false_eq_true, ↓reduceIte]

theorem drained_zero (t : Nat) :
    s.drained t 0 = { s with seg.pending := #[] } := by
  simp [drained]

theorem drained_succ (t : Nat) {i : Nat} (hi : i < s.seg.pending.size) :
    s.drained t (i + 1) =
      { s.drained t i with
        seg.fixups := (s.drained t i).seg.fixups.push (s.fixupOf t s.seg.pending[i]) } := by
  have e : s.seg.pending.extract 0 (i + 1) = (s.seg.pending.extract 0 i).push s.seg.pending[i] :=
    Array.extract_succ_right (by omega) hi
  simp only [drained, e, Array.map_push, Array.append_push]

/-- **`row(t)`** after the drain's last pass: `nbump` cleared, the table's rows raised. -/
theorem row_eq (t : Nat) :
    s.row t =
      { s.drained t s.seg.pending.size with
        seg.nbump := 0
        seg.rows := setAt s.seg.rows t (s.seg.rows t + 1) } := by
  simp only [row, drained, Array.extract_size]
  rfl

end

end ProverAsm.Model.Segments.SegMem
