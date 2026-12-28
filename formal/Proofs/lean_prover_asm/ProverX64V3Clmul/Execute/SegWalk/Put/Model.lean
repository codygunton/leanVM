module

public import ProverAsm.Model.Segments.SegMachine

/-!
# `Segment`'s `Machine::put`, inlined: the model's cases

`walk::<Segment>` inlines `Machine::put` (`segments.rs:651`): `ensure(c)`, the slot (`Segment::slot`:
an own cell in its page, any other `over`'s), then `store`: a written cell of another word gives
up; any other cell takes the word, written, with the event `Put` if not own and not written
before; then `spread` if the cell was linked. The code tests these one by one; each lemma here is
one of its paths, `x` the slot's cell and `s'` the machine after the slot:

- `put_conflict`: written, another word: `s'.abandon`;
- `put_same`: written, the same word: `s'.setSlot c x` (the code rewrites the word unchanged);
- `put_new`: not written: `s'.setSlot c {x with word := v, state := .written}`, then the event
  if not own, then `spread` if linked.

`ensure_slot`: `ensure` changes the slot's cell only (`SegMem.ensure_own`, in `Sim.Bump`: nor the own
ranges).
-/

namespace ProverAsm.Model.Segments.SegMem

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Cell CellState)

variable {T : Type} (s : SegMem T) (c : Nat) (v : E)

public section

theorem ensure_used : (s.ensure c).seg.used = max s.seg.used (c + 1) := rfl

theorem ensure_slot (k : Nat) :
    (s.ensure c).slot k = ((s.slot k).1, (s.slot k).2.ensure c) := by
  have ho : (s.ensure c).own k = s.own k := rfl
  unfold slot
  rw [ho]
  split
  · rfl
  · by_cases hfo : s.foreign k = true <;> cases hov : s.seg.overlay k <;>
      simp only [over, show (s.ensure c).foreign k = s.foreign k from rfl, hfo, ↓reduceIte,
        Bool.false_eq_true, show (s.ensure c).abandon.seg.overlay = s.seg.overlay from rfl,
        show (s.ensure c).seg.overlay = s.seg.overlay from rfl,
        show s.abandon.seg.overlay = s.seg.overlay from rfl, hov] <;> rfl

/-- `put` from the slot: `ensure`, then the store on the slot's cell `x`, `s'` the machine after
the slot. -/
theorem put_eq {x : Cell} {s' : SegMem T} (hs : (s.ensure c).slot c = (x, s')) :
    s.put c v =
      if x.state = .written ∧ x.word ≠ v then s'.abandon
      else
        let s3 := s'.setSlot c { x with word := v, state := .written }
        let s4 := if !s.own c && x.state != .written then s3.event (.put c v) else s3
        if x.state == .linked then s4.spread c v else s4 := by
  unfold put store
  simp only [show ∀ k, (s.ensure c).own k = s.own k from fun _ ↦ rfl, hs]
  by_cases hw : x.state = .written ∧ x.word ≠ v
  · obtain ⟨h1, h2⟩ := hw
    simp [h1, h2]
  · simp only [hw, ↓reduceIte]

/-- **A written cell of another word**: the segment gives up. -/
theorem put_conflict {x : Cell} {s' : SegMem T} (hs : (s.ensure c).slot c = (x, s'))
    (hw : x.state = .written) (hne : x.word ≠ v) : s.put c v = s'.abandon := by
  rw [put_eq s c v hs]
  simp [hw, hne]

/-- **A written cell of the same word**: the slot rewritten as it was. -/
theorem put_same {x : Cell} {s' : SegMem T} (hs : (s.ensure c).slot c = (x, s'))
    (hw : x.state = .written) (heq : x.word = v) : s.put c v = s'.setSlot c x := by
  rw [put_eq s c v hs]
  simp only [show ¬ (x.state = .written ∧ x.word ≠ v) from fun h ↦ h.2 heq, ↓reduceIte]
  obtain ⟨w, n, st⟩ := x
  dsimp only at hw heq ⊢
  subst hw heq
  simp

/-- **A cell not written**: the word written; the event `Put` if not own; `spread` if linked. -/
theorem put_new {x : Cell} {s' : SegMem T} (hs : (s.ensure c).slot c = (x, s'))
    (hw : x.state ≠ .written) :
    s.put c v =
      let s3 := s'.setSlot c { x with word := v, state := .written }
      let s4 := if s.own c then s3 else s3.event (.put c v)
      if x.state = .linked then s4.spread c v else s4 := by
  rw [put_eq s c v hs]
  simp only [show ¬ (x.state = .written ∧ x.word ≠ v) from fun h ↦ hw h.1, ↓reduceIte]
  have : (x.state != .written) = true := by simpa using hw
  cases ho : s.own c <;> simp [this]

end

end ProverAsm.Model.Segments.SegMem
