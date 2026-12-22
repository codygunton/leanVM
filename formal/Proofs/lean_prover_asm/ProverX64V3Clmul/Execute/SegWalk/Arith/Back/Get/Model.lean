module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the model's side

The code inlines `observe` as `slot`, then a decision on the cell's state (`observe`'s match):
the cell `x` and the machine `t` of `slot c`, and whether `c` is the segment's own.

- `observe_eq`: `observe` as its decision on `slot`'s cell and machine (`obsOf`);
- `obs_written`, `obs_unwritten_own`, `obs_linked_own`, `obs_linked_next`, `obs_event`: its five
  outcomes;
- `Keeps`: what every step of the piece keeps (the own ranges, the rows, `nbump`, every slot's
  count); `over`, `abandon` and an event keep it, so `CountsFit` and `MulMid`'s fields carry over.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Segments (SegMem inRange setAt Event)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `observe`'s decision on `slot`'s cell `x` and machine `t`, `own` whether `c` is own. -/
def obsOf (x : Cell) (t : SegMem GPow) (own : Bool) (c : Nat) : Cell × SegMem GPow :=
  match x.state, own with
  | .written, _ => (x, t)
  | .unwritten, true => (x, t)
  | .linked, true => (x, t.abandon)
  | .linked, false => if inRange t.seg.next c then (x, t.abandon) else (x, t.event (.unwritten c))
  | .unwritten, false => (x, t.event (.unwritten c))

end

public section

variable {s t : SegMem GPow} {c : Nat}

/-- **`observe` is its decision on `slot`**. -/
theorem observe_eq (s : SegMem GPow) (c : Nat) :
    s.observe c = obsOf (s.slot c).1 (s.slot c).2 (s.own c) c := by
  unfold SegMem.observe obsOf
  rcases s.slot c with ⟨x, t⟩
  rfl

theorem obs_written (h : (s.slot c).1.state = .written) :
    s.observe c = ((s.slot c).1, (s.slot c).2) := by
  rw [observe_eq]; unfold obsOf; rw [h]

theorem obs_unwritten_own (h : (s.slot c).1.state = .unwritten) (ho : s.own c = true) :
    s.observe c = ((s.slot c).1, (s.slot c).2) := by
  rw [observe_eq]; unfold obsOf; rw [h, ho]

theorem obs_linked_own (h : (s.slot c).1.state = .linked) (ho : s.own c = true) :
    s.observe c = ((s.slot c).1, (s.slot c).2.abandon) := by
  rw [observe_eq]; unfold obsOf; rw [h, ho]

theorem obs_linked_next (h : (s.slot c).1.state = .linked) (ho : s.own c = false)
    (hn : inRange (s.slot c).2.seg.next c = true) :
    s.observe c = ((s.slot c).1, (s.slot c).2.abandon) := by
  rw [observe_eq]; unfold obsOf; rw [h, ho]; simp only [hn, ↓reduceIte]

theorem obs_event (h : (s.slot c).1.state = .unwritten ∨
      ((s.slot c).1.state = .linked ∧ inRange (s.slot c).2.seg.next c = false))
    (ho : s.own c = false) :
    s.observe c = ((s.slot c).1, (s.slot c).2.event (.unwritten c)) := by
  rw [observe_eq]; unfold obsOf; rw [ho]
  rcases h with h | ⟨h, hn⟩
  · rw [h]
  · rw [h]; simp only [hn, Bool.false_eq_true, ↓reduceIte]

/-! ## What the steps keep -/

/-- **What every step of the piece keeps**: the own ranges, the rows, `nbump`, every slot's
count. -/
structure Keeps (s t : SegMem GPow) : Prop where
  own : t.seg.own = s.seg.own
  rows : t.seg.rows = s.seg.rows
  nbump : t.seg.nbump = s.seg.nbump
  count : ∀ k, (t.slot k).1.count = (s.slot k).1.count

theorem Keeps.refl (s : SegMem GPow) : Keeps s s := ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩

theorem Keeps.trans {u : SegMem GPow} (h1 : Keeps s t) (h2 : Keeps t u) : Keeps s u :=
  ⟨h2.own.trans h1.own, h2.rows.trans h1.rows, h2.nbump.trans h1.nbump,
    fun k ↦ (h2.count k).trans (h1.count k)⟩

theorem Keeps.fit {j : Nat} (h : Keeps s t) (hf : CountsFit j s) : CountsFit j t :=
  fun k ↦ by rw [h.count]; exact hf k

theorem keeps_abandon (t : SegMem GPow) : Keeps t t.abandon :=
  ⟨rfl, rfl, rfl, fun k ↦ by rw [abandon_slot]⟩

theorem keeps_event (t : SegMem GPow) (e : Event) : Keeps t (t.event e) :=
  ⟨rfl, rfl, rfl, fun k ↦ by rw [event_slot]⟩

/-- `over` of a cell not its own keeps the piece's fields. -/
theorem keeps_over (hc : s.own c = false) : Keeps s (s.over c).2 := by
  have ho : (s.over c).2.seg.nbump = s.seg.nbump ∧ (s.over c).2.seg.own = s.seg.own ∧
      (s.over c).2.seg.rows = s.seg.rows := by
    unfold SegMem.over
    by_cases hf : s.foreign c = true <;> cases hov : s.seg.overlay c <;>
      simp [hf, hov, SegMem.abandon]
  exact ⟨ho.2.1, ho.2.2, ho.1, fun k ↦ by rw [over_slot hc]⟩

/-- `slot` keeps the piece's fields. -/
theorem keeps_slot (s : SegMem GPow) (c : Nat) : Keeps s (s.slot c).2 := by
  cases hc : s.own c
  · rw [Arith.slot_over_eq hc]; exact keeps_over hc
  · rw [Arith.slot_own_eq hc]; exact Keeps.refl s

/-- `observe` keeps the piece's fields. -/
theorem keeps_observe (s : SegMem GPow) (c : Nat) : Keeps s (s.observe c).2 := by
  obtain ⟨hnb, hown, hrows, -, -⟩ := observe_keeps s c
  exact ⟨hown, hrows, hnb, observe_count s c⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
