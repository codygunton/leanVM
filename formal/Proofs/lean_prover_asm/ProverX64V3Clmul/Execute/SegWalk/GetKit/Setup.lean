module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# An inlined `Segment::observe` of `walk::<Segment>` (x86-64): the piece's facts

`walk::<Segment>` inlines `Machine::get`/`written` for `Segment` (`segments.rs:572`,
`SegMem.observe`) in its hint and opcode handlers. A copy runs the own test and the slot
(`PutKit`'s `pg_leaf`, `pgCell_leaf`, `over_leaf` over the entry's machine `X.d.s`, giving `PCb X fr
X.d.s` at the slot's cell), reads the cell's word, then decides on the cell's state:

- kept (written, or an own cell unwritten): the machine after the slot;
- given up (linked, own or in the next segment's first frame): `abandoned` set;
- an event `Unwritten(t)` (unwritten or linked elsewhere, not own): the events' `Vec` grown if
  full, the event pushed.

This kit's piece is `PutKit`'s (`PCtx`, its ghosts `Gh` and cut convention; the word `X.v` is
unused) with the word read into ghosts `24`, `25`, `26` (`OW`), at the cell's leaf. Its facts at
the cuts after the cell: `OE` (an event to push), `OG` (the events' `Vec` with room), `OV` (the
event's slot), `OD` (the observe done, the machine `so X`). The model's cases: `so_keep`,
`so_abandon`, `evNext_of`; the word: `observe_fst`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GetKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegWalk.PutKit

@[expose] public section

/-- The slot's cell and machine at the piece's entry. -/
def sl (X : PCtx) : Cell × SegMem GPow := X.d.s.slot X.t

/-- The machine after `observe`. -/
def so (X : PCtx) : SegMem GPow := (X.d.s.observe X.t).2

/-- **The word the observe read**, in ghosts `24`, `25`, `26`: the slot's cell's lanes. -/
def OW (X : PCtx) (g : Nat → BitVec 64) : Prop :=
  g 24 = (sl X).1.word.c0.lane.toBitVec ∧ g 25 = (sl X).1.word.c1.lane.toBitVec ∧
    g 26 = (sl X).1.word.c2.lane.toBitVec

/-- The observe records `Unwritten(t)`. -/
def EvNext (X : PCtx) : Prop := so X = (sl X).2.event (.unwritten X.t)

/-- **An event to push**: the machine after the slot. -/
def OE [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PF X fr (sl X).2 (fun _ ↦ EvNext X) g m ∧ OW X g

/-- **The events' `Vec` with room**: its length (ghost 38) below the capacity. -/
def OG [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PF X fr (sl X).2 (fun h2 ↦ EvNext X ∧ g 38 = BitVec.ofNat 64 (sl X).2.seg.events.size ∧
    (sl X).2.seg.events.size < h2.x.events.cap.toNat) g m ∧ OW X g

/-- **The new event's slot**: as `OG`, the events' pointer (ghost 39), the event's place (ghost
23). -/
def OV [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PF X fr (sl X).2 (fun h2 ↦ EvNext X ∧ g 38 = BitVec.ofNat 64 (sl X).2.seg.events.size ∧
    (sl X).2.seg.events.size < h2.x.events.cap.toNat ∧ g 39 = h2.x.events.ptr ∧
    g 23 = h2.x.events.ptr + BitVec.ofNat 64 (32 * (sl X).2.seg.events.size)) g m ∧ OW X g

/-- **The observe done**: the machine `so X`, the word in ghosts `24` to `26`. -/
def OD [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PF X fr (so X) (fun _ ↦ True) g m ∧ OW X g

end

public section

variable {X : PCtx}

/-! ## The model -/

/-- **`observe`'s cell is the slot's.** -/
theorem observe_fst : (X.d.s.observe X.t).1 = (sl X).1 := by
  rw [Arith.Back.observe_eq]
  unfold Arith.Back.obsOf sl
  split <;> (try split) <;> rfl

/-- The slot's machine keeps the own ranges. -/
theorem sl_seg_own : (sl X).2.seg.own = X.d.s.seg.own := (Arith.Back.keeps_slot X.d.s X.t).own

/-- `observe`'s machine keeps the own ranges. -/
theorem so_seg_own : (so X).seg.own = X.d.s.seg.own := (Arith.Back.keeps_observe X.d.s X.t).own

/-- **Kept**: a written cell, or an own cell unwritten. -/
theorem so_keep (h : (sl X).1.state = .written ∨
    ((sl X).1.state = .unwritten ∧ X.d.s.own X.t = true)) : so X = (sl X).2 := by
  unfold so
  rcases h with h | ⟨h, ho⟩
  · rw [Arith.Back.obs_written h]; rfl
  · rw [Arith.Back.obs_unwritten_own h ho]; rfl

/-- **Given up**: a linked cell, own or in the next segment's first frame. -/
theorem so_abandon (h : (sl X).1.state = .linked)
    (ho : X.d.s.own X.t = true ∨ (X.d.s.own X.t = false ∧ inRange X.d.s.seg.next X.t = true)) :
    so X = (sl X).2.abandon := by
  unfold so
  rcases ho with ho | ⟨ho, hn⟩
  · rw [Arith.Back.obs_linked_own h ho]; rfl
  · have hn' : inRange (X.d.s.slot X.t).2.seg.next X.t = true := by
      rw [Arith.slot_over_eq ho, (Arith.Back.over_fields X.d.s X.t).2.1]
      exact hn
    rw [Arith.Back.obs_linked_next h ho hn']; rfl

/-- **An event**: a cell not own, unwritten or linked outside the next segment's first frame. -/
theorem evNext_of (ho : X.d.s.own X.t = false)
    (h : (sl X).1.state = .unwritten ∨
      ((sl X).1.state = .linked ∧ inRange X.d.s.seg.next X.t = false)) : EvNext X := by
  unfold EvNext so
  have h' : (X.d.s.slot X.t).1.state = .unwritten ∨ ((X.d.s.slot X.t).1.state = .linked ∧
      inRange (X.d.s.slot X.t).2.seg.next X.t = false) := by
    rcases h with h | ⟨h, hn⟩
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      rw [Arith.slot_over_eq ho, (Arith.Back.over_fields X.d.s X.t).2.1]
      exact hn
  rw [Arith.Back.obs_event h' ho]; rfl

/-- **The word ghosts kept** across new ghosts `σ` that are none of `24`, `25`, `26`. -/
theorem OW.of_eq {g g' : Nat → BitVec 64} (h : OW X g) (h24 : g' 24 = g 24) (h25 : g' 25 = g 25)
    (h26 : g' 26 = g 26) : OW X g' :=
  ⟨h24.trans h.1, h25.trans h.2.1, h26.trans h.2.2⟩

end

end ProverX64V3Clmul.Execute.SegWalk.GetKit
