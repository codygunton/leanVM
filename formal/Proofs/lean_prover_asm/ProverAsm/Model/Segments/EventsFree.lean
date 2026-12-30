module

public import ProverAsm.Model.Segments.CountsSeen
import ProverAsm.Heavy

/-!
# The steps of a segment do not bound its events

`Segment::observe` records an event at each read of an unwritten cell that is not the segment's own, also when it read the same cell before. A pc may have many hints,
and all of them run in one step. So `hints_events`: `n` copies of one `Inverse` hint at one pc record `n` events in one step's hints. A bound on the length of
`events` needs a bound on the hints of a pc. `Sees`: the state that this takes; `sees_exists`: there is one.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState Run RHint GPowTable Machine MachineM maxCells runHintS)

@[expose] public section

/-- **What the hint `Inverse` reads and writes**: cell `a` is not the segment's own and unwritten, with the word `0`; cell `b` is its own, unwritten or holding `0`. -/
structure Sees {T : Type} (s : SegMem T) (a b : Nat) : Prop where
  ownA : s.own a = false
  ownB : s.own b = true
  cellA : (s.view a).state = .unwritten ∧ (s.view a).word = 0
  cellB : (s.view b).state = .unwritten ∨ (s.view b).state = .written ∧ (s.view b).word = 0

end

public section

variable {T : Type} {s : SegMem T} {a b : Nat}

namespace SegMem

/-- A write to a cell is no event by itself. -/
theorem setSlot_events (s : SegMem T) (c : Nat) (x : Cell) : (s.setSlot c x).seg.events = s.seg.events := by
  unfold setSlot
  split <;> rfl

/-- **A read of another's unwritten cell is an event.** -/
theorem observe_unwritten {c : Nat} (ho : s.own c = false) (hv : (s.view c).state = .unwritten) :
    s.observe c = (s.view c, (s.slot c).2.event (.unwritten c)) := by
  have h := slot_fst s c
  unfold observe
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  subst h
  simp only [ho, hv]

end SegMem

/-- **One write of `0`** to the segment's own cell `b` is no event. -/
theorem Sees.put (h : Sees s a b) : Sees (s.put b 0) a b ∧ (s.put b 0).seg.events = s.seg.events := by
  have hv : (s.ensure b).view = s.view := SegMem.view_ensure b
  have ho : (s.ensure b).own = s.own := rfl
  have hw : ¬ ((s.view b).state = .written ∧ (s.view b).word ≠ 0) := fun ⟨h1, h2⟩ ↦ by
    rcases h.cellB with h3 | ⟨-, h3⟩
    · rw [h3] at h1; cases h1
    · exact h2 h3
  have hl : ((s.view b).state == .linked) = false := by
    rcases h.cellB with h3 | ⟨h3, -⟩ <;> rw [h3] <;> rfl
  have e : s.put b 0 = ((s.ensure b).slot b).2.setSlot b { s.view b with word := 0, state := .written } := by
    have h1 : (s.ensure b).store b 0 = (false, ((s.ensure b).slot b).2.setSlot b { s.view b with word := 0, state := .written }) := by
      rw [SegMem.store_eq, hv, ho, ite_eq_right hw, hl, h.ownB]
      rfl
    show (match (s.ensure b).store b 0 with | (linked, u) => if linked then u.spread b 0 else u) = _
    rw [h1]
    rfl
  have hab : a ≠ b := fun e ↦ by
    have := h.ownA
    rw [e, h.ownB] at this
    cases this
  have hvw : (s.put b 0).view = setAt s.view b { s.view b with word := 0, state := .written } := by
    rw [e, SegMem.setSlot_view _ (SegMem.slot_entered _ _), SegMem.slot_view, hv]
  have how : (s.put b 0).own = s.own := by rw [e, SegMem.setSlot_own, SegMem.slot_own, ho]
  refine ⟨⟨by rw [how]; exact h.ownA, by rw [how]; exact h.ownB, ?_, .inr ?_⟩, ?_⟩
  · rw [hvw]
    unfold setAt
    rw [ite_eq_right hab]
    exact h.cellA
  · rw [hvw]
    unfold setAt
    rw [ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  · rw [e, SegMem.setSlot_events, SegMem.slot_events]
    rfl

variable [GPowTable T] [SharedGPowTable T]

/-- **One `Inverse` hint** on such cells records one event, and leaves such cells. -/
theorem Sees.inverse {r : Run} {va vb sid : Nat} (h : Sees s (r.fp + va) (r.fp + vb)) (ha : r.fp + va + 1 ≤ maxCells) (hb : r.fp + vb + 1 ≤ maxCells) :
    ∃ s', (runHintS r (.inverse va vb) sid : MachineM (SegMem T) Run) s = .ok (r, s') ∧ Sees s' (r.fp + va) (r.fp + vb) ∧
      s'.seg.events.size = s.seg.events.size + 1 := by
  have h1 : Sees ((s.slot (r.fp + va)).2.event (.unwritten (r.fp + va))) (r.fp + va) (r.fp + vb) := by
    have hv : ((s.slot (r.fp + va)).2.event (.unwritten (r.fp + va))).view = s.view := SegMem.slot_view s _
    have ho : ((s.slot (r.fp + va)).2.event (.unwritten (r.fp + va))).own = s.own := SegMem.slot_own s _
    exact ⟨by rw [ho]; exact h.ownA, by rw [ho]; exact h.ownB, by rw [hv]; exact h.cellA, by rw [hv]; exact h.cellB⟩
  obtain ⟨h2, h3⟩ := h1.put
  refine ⟨_, ?_, h2, ?_⟩
  · have hg : (Machine.getS (r.fp + va) : MachineM (SegMem T) E) s = .ok (0, (s.slot (r.fp + va)).2.event (.unwritten (r.fp + va))) := by
      show Except.ok (match s.observe (r.fp + va) with | (x, u) => (x.word, u)) = _
      rw [SegMem.observe_unwritten h.ownA h.cellA.1]
      dsimp only
      rw [h.cellA.2]
    have hc : ∀ {o : Nat}, r.fp + o + 1 ≤ maxCells → Execute.cellAt r.fp o = .ok (r.fp + o) := fun ho ↦ ite_eq_left ho
    unfold runHintS
    dsimp only
    rw [hc ha, hc hb]
    show ((Machine.getS (r.fp + va) >>= fun v ↦ Machine.putS (r.fp + vb) (if v = 0 then 0 else v⁻¹) >>= fun _ ↦ pure r :
      MachineM (SegMem T) Run)) s = _
    rw [Execute.MachineM.bind_apply, hg]
    show ((Machine.putS (r.fp + vb) (if (0 : E) = 0 then 0 else (0 : E)⁻¹) >>= fun _ ↦ pure r : MachineM (SegMem T) Run)) _ = _
    rw [ite_eq_left rfl]
    rfl
  · rw [h3]
    show ((s.slot (r.fp + va)).2.seg.events.push _).size = _
    rw [Array.size_push, SegMem.slot_events]

/-- **The hints of one pc may record any number of events**: `n` copies of the hint, run as `stepAtS` runs a pc's hints. -/
theorem hints_events {r : Run} {va vb sid : Nat} (ha : r.fp + va + 1 ≤ maxCells) (hb : r.fp + vb + 1 ≤ maxCells) : ∀ (n : Nat) {s : SegMem T},
    Sees s (r.fp + va) (r.fp + vb) → ∃ s', ((List.replicate n (RHint.inverse va vb, sid)).foldlM (fun r (h, sid) ↦ runHintS r h sid) r :
      MachineM (SegMem T) Run) s = .ok (r, s') ∧ s'.seg.events.size = s.seg.events.size + n
  | 0, s, _ => ⟨s, rfl, rfl⟩
  | n + 1, s, h => by
    obtain ⟨s1, h1, h2, h3⟩ := h.inverse (sid := sid) ha hb
    obtain ⟨s2, h4, h5⟩ := hints_events (sid := sid) ha hb n h2
    refine ⟨s2, ?_, by rw [h5, h3, Nat.add_assoc, Nat.add_comm 1 n]⟩
    rw [List.replicate_succ, List.foldlM_cons, Execute.MachineM.bind_apply]
    show (runHintS r (.inverse va vb) sid s).bind _ = _
    rw [h1]
    exact h4

omit [GPowTable T] [SharedGPowTable T] in
/-- **There is such a state**: a segment that owns the one cell `LOW`, with nothing in memory. -/
theorem sees_exists (t : T) : ∃ s : SegMem T, Sees s 0 low := by
  let g : Segment :=
    { own := ((low, low + 1), (0, 0))
      next := (0, 0)
      parLo := low
      seeds := []
      overlay := fun _ ↦ none
      overlayKeys := []
      links := fun _ ↦ []
      events := #[]
      fixups := #[]
      pending := #[]
      nbump := 0
      rows := fun _ ↦ 0
      used := 0
      counts := 0
      abandoned := false
      cache := fun _ ↦ none }
  exact ⟨⟨Mem.new t, g⟩, rfl, rfl, ⟨rfl, rfl⟩, .inl rfl⟩

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.hints_events
#guard_axioms ProverAsm.Model.Segments.sees_exists
