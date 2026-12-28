module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot

/-!
# `Segment::observe` as `back` inlines it: the model's side

`MUL`'s back-solve inlines `observe` five times (`written(c)`, `written(a)`, `written(b)`,
`get(k)`, `get(c)`). Each reads the cell's state byte (`28` of the cell), either from an own cell
in its page or from `Segment::over`'s overlay cell, and then gives up (`abandoned`, `264` of the
segment) or pushes `Event::Unwritten(c)` (tag `2` at `0`, the cell at `4` of the new 32-byte
element). The model's `SegMem.observe` split the same way:

- `observe_own`: an own cell, in place: kept, or given up on if linked;
- `observe_over`: any other cell, `over`'s: kept if written; an event if unwritten, or if linked
  outside the next segment's first frame; given up on if linked inside it.

and what an observe keeps: the counts (`observe_fit`), `nbump`, the own ranges, the rows
(`observe_keeps`). `written_eq`, `get_eq`: the machine's `written` and `get` are `observe`'s.

The code inlines `observe` as `slot`, then a decision on the cell's state: `observe_eq` restates
`observe` as that decision (`obsOf`), `obs_written`, ..., `obs_event` its five outcomes; `Keeps`
what every step of an observe keeps (the own ranges, the rows, `nbump`, every slot's count).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine Cell CellState)
open ProverAsm.Model.Segments (SegMem inRange setAt Event)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## A slot's cell -/

/-- **`over`'s cell**: the overlay entry's, else `fresh`'s. -/
theorem over_fst (s : SegMem GPow) (c : Nat) :
    (s.over c).1 = ((s.seg.overlay c).map (·.cell)).getD (s.fresh c) := by
  by_cases h : s.foreign c = true <;>
    simp only [SegMem.over, h, ↓reduceIte, Bool.false_eq_true] <;> split <;> rename_i heq <;>
    (try simp only [SegMem.abandon] at heq) <;> simp only [heq, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none]
  rfl

/-- `over c` keeps every other cell's overlay entry. -/
theorem over_overlay_ne (s : SegMem GPow) {c k : Nat} (hk : k ≠ c) :
    (s.over c).2.seg.overlay k = s.seg.overlay k := by
  unfold SegMem.over
  by_cases h : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [h, ho, SegMem.abandon, setAt, hk]

/-- `over c` enters `c`'s overlay entry, its cell `over`'s. -/
theorem over_overlay_self (s : SegMem GPow) (c : Nat) :
    ((s.over c).2.seg.overlay c).map (·.cell) = some (s.over c).1 := by
  unfold SegMem.over
  by_cases h : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [h, ho, SegMem.abandon, setAt]

/-- `over` keeps what a slot reads beside the overlay. -/
theorem over_fields (s : SegMem GPow) (c : Nat) :
    (s.over c).2.seg.own = s.seg.own ∧ (s.over c).2.seg.next = s.seg.next ∧
      (s.over c).2.seg.parLo = s.seg.parLo ∧ (s.over c).2.seg.seeds = s.seg.seeds ∧
      (s.over c).2.mem = s.mem := by
  unfold SegMem.over
  by_cases h : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [h, ho, SegMem.abandon]

/-- **A slot's cell**: an own cell's in memory, another's overlay entry or `fresh`'s. -/
theorem slot_fst (s : SegMem GPow) (k : Nat) :
    (s.slot k).1 = if s.own k then s.mem.cells k
      else ((s.seg.overlay k).map (·.cell)).getD (s.fresh k) := by
  unfold SegMem.slot
  split
  · rfl
  · exact over_fst s k

/-- **A slot's cell depends only on** the ranges, the seeds, the cell's overlay entry and memory. -/
theorem slot_fst_congr {s s' : SegMem GPow} {k : Nat} (hown : s.seg.own = s'.seg.own)
    (hnext : s.seg.next = s'.seg.next) (hpar : s.seg.parLo = s'.seg.parLo)
    (hseeds : s.seg.seeds = s'.seg.seeds) (hov : s.seg.overlay k = s'.seg.overlay k)
    (hmem : s.mem = s'.mem) : (s.slot k).1 = (s'.slot k).1 := by
  have ho : s.own k = s'.own k := by simp only [SegMem.own, hown]
  have hf : s.foreign k = s'.foreign k := by simp only [SegMem.foreign, hnext, hpar]
  have hfr : s.fresh k = s'.fresh k := by simp only [SegMem.fresh, hseeds, hnext, hf, hmem]
  rw [slot_fst, slot_fst, ho, hmem, hov, hfr]

/-- `over c` of a cell not its own keeps every slot's cell. -/
theorem over_slot {s : SegMem GPow} {c : Nat} (hc : s.own c = false) (k : Nat) :
    ((s.over c).2.slot k).1 = (s.slot k).1 := by
  obtain ⟨hown, hnext, hpar, hseeds, hmem⟩ := over_fields s c
  by_cases hk : k = c
  · subst hk
    have hc' : (s.over k).2.own k = false := by simp only [SegMem.own, hown]; exact hc
    rw [slot_fst, hc', over_overlay_self]
    simp [SegMem.slot, hc]
  · exact slot_fst_congr hown hnext hpar hseeds (over_overlay_ne s hk) hmem

/-- Giving up keeps every slot's cell. -/
theorem abandon_slot (s : SegMem GPow) (k : Nat) : (s.abandon.slot k).1 = (s.slot k).1 :=
  slot_fst_congr rfl rfl rfl rfl rfl rfl

/-- An event keeps every slot's cell. -/
theorem event_slot (s : SegMem GPow) (e : ProverAsm.Model.Segments.Event) (k : Nat) :
    ((s.event e).slot k).1 = (s.slot k).1 :=
  slot_fst_congr rfl rfl rfl rfl rfl rfl

variable {s : SegMem GPow} {c : Nat}

/-- **`observe` of an own cell**: memory's cell, the machine kept, or given up on if linked. -/
theorem observe_own (h : s.own c = true) :
    s.observe c = (s.mem.cells c,
      if (s.mem.cells c).state = .linked then s.abandon else s) := by
  unfold SegMem.observe
  simp only [SegMem.slot, h, ↓reduceIte]
  cases hx : (s.mem.cells c).state <;> simp

/-- **`observe` of another cell**: `over`'s cell; the machine after `over` kept if it is written,
an `Unwritten` event if it is unwritten or linked outside the next segment's first frame, given up
on if linked inside it. -/
theorem observe_over (h : s.own c = false) :
    s.observe c = ((s.over c).1,
      match (s.over c).1.state with
      | .written => (s.over c).2
      | .unwritten => (s.over c).2.event (.unwritten c)
      | .linked => if inRange (s.over c).2.seg.next c then (s.over c).2.abandon
        else (s.over c).2.event (.unwritten c)) := by
  unfold SegMem.observe
  simp only [SegMem.slot, h, Bool.false_eq_true, ↓reduceIte]
  cases hx : (s.over c).1.state <;> simp
  split <;> rfl

/-- The machine's `written` is `observe`'s state. -/
theorem written_eq (c : Nat) :
    Machine.written s c = ((s.observe c).1.state == .written, (s.observe c).2) := rfl

/-- The machine's `get` is `observe`'s word. -/
theorem get_eq (c : Nat) : Machine.get s c = ((s.observe c).1.word, (s.observe c).2) := rfl

/-- **What `observe` keeps**: `nbump`, the own ranges, the rows, the pending counts, memory. -/
theorem observe_keeps (s : SegMem GPow) (c : Nat) :
    (s.observe c).2.seg.nbump = s.seg.nbump ∧ (s.observe c).2.seg.own = s.seg.own ∧
      (s.observe c).2.seg.rows = s.seg.rows ∧ (s.observe c).2.seg.pending = s.seg.pending ∧
      (s.observe c).2.mem = s.mem := by
  cases h : s.own c
  · rw [observe_over h]
    have ho : (s.over c).2.seg.nbump = s.seg.nbump ∧ (s.over c).2.seg.own = s.seg.own ∧
        (s.over c).2.seg.rows = s.seg.rows ∧ (s.over c).2.seg.pending = s.seg.pending ∧
        (s.over c).2.mem = s.mem := by
      unfold SegMem.over
      by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
        simp [hf, ho, SegMem.abandon]
    dsimp only
    split <;> (try split) <;> simp_all [SegMem.abandon, SegMem.event]
  · rw [observe_own h]
    dsimp only
    split <;> simp [SegMem.abandon]

/-- **`observe` keeps the counts**: every cell's slot's count is as before. -/
theorem observe_count (s : SegMem GPow) (c k : Nat) :
    ((s.observe c).2.slot k).1.count = (s.slot k).1.count := by
  congr 1
  cases h : s.own c
  · rw [observe_over h]
    dsimp only
    split <;> (try split) <;>
      simp only [abandon_slot, event_slot, over_slot h]
  · rw [observe_own h]
    dsimp only
    split <;> simp only [abandon_slot]

/-- **`observe` keeps `CountsFit`.** -/
theorem observe_fit {j : Nat} (h : CountsFit j s) (c : Nat) : CountsFit j (s.observe c).2 :=
  fun k ↦ by rw [observe_count]; exact h k

end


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
  · rw [slot_over_eq hc]; exact keeps_over hc
  · rw [slot_own_eq hc]; exact Keeps.refl s

/-- `observe` keeps the piece's fields. -/
theorem keeps_observe (s : SegMem GPow) (c : Nat) : Keeps s (s.observe c).2 := by
  obtain ⟨hnb, hown, hrows, -, -⟩ := observe_keeps s c
  exact ⟨hown, hrows, hnb, observe_count s c⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
