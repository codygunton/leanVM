module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# An inlined `Segment::observe` of `walk::<Segment>` (x86-64): the piece's facts

`walk::<Segment>` inlines `Machine::get`/`written` for `Segment` (`segments.rs:572`,
`SegMem.observe`) in its hint and opcode handlers. A copy runs the own test and the slot
(`PutKit`'s `pg_leaf`, `pgCell_leaf`, `over_leaf` over the observed machine `b`, giving `PCb X fr
b` at the slot's cell), reads the cell's word, then decides on the cell's state:

- kept (written, or an own cell unwritten): the machine after the slot;
- given up (linked, own or in the next segment's first frame): `abandoned` set;
- an event `Unwritten(t)` (unwritten or linked elsewhere, not own): the events' `Vec` grown if
  full, the event pushed.

This kit's piece is `PutKit`'s (`PCtx`, its ghosts `Gh` and cut convention; the word `X.v` is
unused) with the word read into ghosts `24`, `25`, `26` (`OWAt`), at the cell's leaf. The observed
machine `b` is the piece's entry's `X.d.s` (`sl`, `so`, `OW`, `OE`, `OG`, `OV`, `OD`) or one a
step from it reached with the same own ranges (a handler's second observe). Its facts at the cuts
after the cell: `OEAt` (an event to push), `OGAt` (the events' `Vec` with room), `OVAt` (the
event's slot), `ODAt` (the observe done, the machine `soAt b X`). The model's cases: `so_keep`,
`so_abandon`, `evNext_of`; the word: `observe_fst`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GetKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegWalk.PutKit

@[expose] public section

/-- The slot's cell and the machine after it, observing the machine `b`. -/
def slAt (b : SegMem GPow) (X : PCtx) : Cell × SegMem GPow := b.slot X.t

/-- The machine after `observe` of the machine `b`. -/
def soAt (b : SegMem GPow) (X : PCtx) : SegMem GPow := (b.observe X.t).2

/-- **The word the observe of `b` read**, in ghosts `24`, `25`, `26`: the slot's cell's lanes. -/
def OWAt (b : SegMem GPow) (X : PCtx) (g : Nat → BitVec 64) : Prop :=
  g 24 = (slAt b X).1.word.c0.lane.toBitVec ∧ g 25 = (slAt b X).1.word.c1.lane.toBitVec ∧
    g 26 = (slAt b X).1.word.c2.lane.toBitVec

/-- The observe of `b` records `Unwritten(t)`. -/
def EvNextAt (b : SegMem GPow) (X : PCtx) : Prop :=
  soAt b X = (slAt b X).2.event (.unwritten X.t)

/-- **An event to push**: the machine after the slot. -/
def OEAt [Kraken.Labels] (b : SegMem GPow) (X : PCtx) (fr : List (Nat × Nat))
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr (slAt b X).2 (fun _ ↦ EvNextAt b X) g m ∧ OWAt b X g

/-- **The events' `Vec` with room**: its length (ghost 38) below the capacity. -/
def OGAt [Kraken.Labels] (b : SegMem GPow) (X : PCtx) (fr : List (Nat × Nat))
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr (slAt b X).2 (fun h2 ↦ EvNextAt b X ∧
    g 38 = BitVec.ofNat 64 (slAt b X).2.seg.events.size ∧
    (slAt b X).2.seg.events.size < h2.x.events.cap.toNat) g m ∧ OWAt b X g

/-- **The new event's slot**: as `OGAt`, the events' pointer (ghost 39), the event's place (ghost
23). -/
def OVAt [Kraken.Labels] (b : SegMem GPow) (X : PCtx) (fr : List (Nat × Nat))
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr (slAt b X).2 (fun h2 ↦ EvNextAt b X ∧
    g 38 = BitVec.ofNat 64 (slAt b X).2.seg.events.size ∧
    (slAt b X).2.seg.events.size < h2.x.events.cap.toNat ∧ g 39 = h2.x.events.ptr ∧
    g 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * (slAt b X).2.seg.events.size)) g m ∧ OWAt b X g

/-- **The observe of `b` done**: the machine `soAt b X`, the word in ghosts `24` to `26`. -/
def ODAt [Kraken.Labels] (b : SegMem GPow) (X : PCtx) (fr : List (Nat × Nat))
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr (soAt b X) (fun _ ↦ True) g m ∧ OWAt b X g

/-! ### Observing the piece's entry's machine `X.d.s` -/

abbrev sl (X : PCtx) : Cell × SegMem GPow := slAt X.d.s X
abbrev so (X : PCtx) : SegMem GPow := soAt X.d.s X
abbrev OW (X : PCtx) : (Nat → BitVec 64) → Prop := OWAt X.d.s X
abbrev EvNext (X : PCtx) : Prop := EvNextAt X.d.s X
abbrev OE [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) := OEAt X.d.s X fr
abbrev OG [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) := OGAt X.d.s X fr
abbrev OV [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) := OVAt X.d.s X fr
abbrev OD [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) := ODAt X.d.s X fr

end

public section

variable {X : PCtx}

/-! ## The model -/

/-- **`observe`'s cell is the slot's.** -/
theorem observe_fst {b : SegMem GPow} : (b.observe X.t).1 = (slAt b X).1 := by
  rw [Arith.Back.observe_eq]
  unfold Arith.Back.obsOf slAt
  split <;> (try split) <;> rfl

/-- The slot's machine keeps the own ranges. -/
theorem sl_seg_own {b : SegMem GPow} : (slAt b X).2.seg.own = b.seg.own :=
  (Arith.Back.keeps_slot b X.t).own

/-- `observe`'s machine keeps the own ranges. -/
theorem so_seg_own {b : SegMem GPow} : (soAt b X).seg.own = b.seg.own :=
  (Arith.Back.keeps_observe b X.t).own

/-- **Kept**: a written cell, or an own cell unwritten. -/
theorem so_keep {b : SegMem GPow} (h : (slAt b X).1.state = .written ∨
    ((slAt b X).1.state = .unwritten ∧ b.own X.t = true)) : soAt b X = (slAt b X).2 := by
  unfold soAt
  rcases h with h | ⟨h, ho⟩
  · rw [Arith.Back.obs_written h]; rfl
  · rw [Arith.Back.obs_unwritten_own h ho]; rfl

/-- **Given up**: a linked cell, own or in the next segment's first frame. -/
theorem so_abandon {b : SegMem GPow} (h : (slAt b X).1.state = .linked)
    (ho : b.own X.t = true ∨ (b.own X.t = false ∧ inRange b.seg.next X.t = true)) :
    soAt b X = (slAt b X).2.abandon := by
  unfold soAt
  rcases ho with ho | ⟨ho, hn⟩
  · rw [Arith.Back.obs_linked_own h ho]; rfl
  · have hn' : inRange (b.slot X.t).2.seg.next X.t = true := by
      rw [Arith.slot_over_eq ho, (Arith.Back.over_fields b X.t).2.1]
      exact hn
    rw [Arith.Back.obs_linked_next h ho hn']; rfl

/-- **An event**: a cell not own, unwritten or linked outside the next segment's first frame. -/
theorem evNext_of {b : SegMem GPow} (ho : b.own X.t = false)
    (h : (slAt b X).1.state = .unwritten ∨
      ((slAt b X).1.state = .linked ∧ inRange b.seg.next X.t = false)) : EvNextAt b X := by
  unfold EvNextAt soAt
  have h' : (b.slot X.t).1.state = .unwritten ∨ ((b.slot X.t).1.state = .linked ∧
      inRange (b.slot X.t).2.seg.next X.t = false) := by
    rcases h with h | ⟨h, hn⟩
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      rw [Arith.slot_over_eq ho, (Arith.Back.over_fields b X.t).2.1]
      exact hn
  rw [Arith.Back.obs_event h' ho]; rfl

/-- **The word ghosts kept** across new ghosts `σ` that are none of `24`, `25`, `26`. -/
theorem OWAt.of_eq {b : SegMem GPow} {g g' : Nat → BitVec 64} (h : OWAt b X g)
    (h24 : g' 24 = g 24) (h25 : g' 25 = g 25) (h26 : g' 26 = g 26) : OWAt b X g' :=
  ⟨h24.trans h.1, h25.trans h.2.1, h26.trans h.2.2⟩

end

end ProverX64V3Clmul.Execute.SegWalk.GetKit
