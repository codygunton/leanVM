module

public import ProverX64V3Clmul.Execute.SegWalk.ShortNames
public import ProverX64V3Clmul.Execute.SegWalk.EventsGrow
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Model
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Model
public import ProverAsm.Model.Segments.SegRoom
import ProverAsm.Heavy

/-!
# The room that a handler has for the segment's lists (x86-64)

`Room E s n r`: the run `E` accepts each allocation failure's entry (`AnyStop`), or the segment has room for `n` more events and `r` more counts and links (`RoomIn`). `Room.uses`
takes off what a part of the handler adds (`Uses`); `growPow`, `putEachSeg` and `log2Word` have theirs here. The growths' layouts are valid in a state with room
(`RoomIn.events_growFits`, `counts_growFits`, `links_growFits`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Runtime (GrowFits)
open ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments

@[expose] public section

/-- **Room for `n` more events and `r` more counts and links**, if the run needs it. -/
def Room [Kraken.Labels] {T : Type} (E : RunCfg) (s : SegMem T) (n r : Nat) : Prop := AnyStop E ∨ RoomIn s n r

end

public section

section
variable [Kraken.Labels] {T : Type} {E : RunCfg} {s t : SegMem T} {n r k j : Nat}

theorem Room.mono {n' r' : Nat} (h : Room E s n r) (hn : n' ≤ n) (hr : r' ≤ r) : Room E s n' r' := h.imp_right (·.mono hn hr)

/-- **A part of a handler uses its room.** -/
theorem Room.uses (h : Room E s (n + k) (r + j)) (hu : Uses k j s t) : Room E t n r := h.imp_right (·.uses hu)

end

section
variable {T : Type} {s : SegMem T} {n r : Nat} {hd : VecHdr}

/-- The growth of the full list of events. -/
theorem _root_.ProverAsm.Model.Segments.RoomIn.events_growFits (h : RoomIn s (n + 1) r) (hf : hd.cap.toNat = s.seg.events.size) : GrowFits 32 hd :=
  (h.fits.mono (Nat.le_add_left 1 n)).growFits (n := 0) hf

/-- The growth of a list that is no longer than the fixups and the pending counts together. -/
theorem _root_.ProverAsm.Model.Segments.RoomIn.counts_growFits (h : RoomIn s n r) {size : Nat} (hs : size ≤ 2 ^ 10)
    (hf : hd.cap.toNat ≤ s.seg.fixups.size + s.seg.pending.size + r) : GrowFits size hd :=
  .of_lt hs (hf.trans (h.counts.trans (by decide)))

/-- The growth of a cell's links. -/
theorem _root_.ProverAsm.Model.Segments.RoomIn.links_growFits (h : RoomIn s n r) {c : Nat} (hf : hd.cap.toNat ≤ (s.seg.links c).length + r) : GrowFits 4 hd :=
  .of_lt (by decide) (hf.trans ((h.links c).trans (by decide)))

end

variable (s : SegMem GPow)

/-- `growPow` adds nothing. -/
theorem growPow_uses (c : Nat) : Uses 0 0 s (CellAddress.growPow s c).2 := by
  unfold CellAddress.growPow
  split
  · exact .refl s
  · exact .abandon s

/-- **The writes of a loop** to cells below `MAX_CELLS`. -/
theorem putEachSeg_uses {b : Nat} (f : Nat → E) : ∀ {j : Nat}, b + j ≤ maxCells → Uses 0 0 s (PutEach.putEachSeg s b f j)
  | 0, _ => .refl s
  | j + 1, h => by
    rw [PutEach.putEachSeg_succ]
    exact (putEachSeg_uses f (Nat.le_of_succ_le h)).trans (.put _ h _)

/-- **The looks of `Log2Ceil`'s loop.** -/
theorem log2Word_uses (b : Nat) : ∀ j : Nat, Uses j 0 s (Log2Ceil.log2Word s b j).2
  | 0 => .refl s
  | j + 1 => by
    rw [Log2Ceil.log2Word_succ]
    exact (log2Word_uses b j).trans (.observe _ _)

end

end ProverX64V3Clmul.Execute.SegWalk

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Room.uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.putEachSeg_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.log2Word_uses
