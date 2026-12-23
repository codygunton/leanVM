module

public import ProverAsm.Model.Segments.SegMachine

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the model's read as the code runs it

`JUMP`'s read (`execute.rs:1373`) is `m.read(cell)?` then `in_k`, with `Segment`'s
`Machine::read` (`segments.rs:643`) and `bump` (`segments.rs:659`) inlined. The code tests `own`
once for the read and once for the bump, and calls `Segment::over` twice for a cell not its own:
the second call finds the overlay entry the first made or found.

- `read_own`: an own cell, read in place: the count raised in the page, `counts` raised;
- `read_not_own`: another cell, `over`'s, the count raised in the overlay, the pending count
  pushed; `over_again` is the second `over`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open ProverAsm.Model.Segments (Segment SegMem Over setAt)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

variable {T : Type} {s : SegMem T} {c : Nat}

/-! ## `abandon`, `ensure`, `over` -/

theorem abandon_of (h : s.seg.abandoned = true) : s.abandon = s := by
  obtain ⟨m, g⟩ := s
  cases g
  simp_all [SegMem.abandon]

theorem abandon_abandon : s.abandon.abandon = s.abandon := abandon_of rfl

theorem ensure_of (h : c + 1 ≤ s.seg.used) : s.ensure c = s := by
  obtain ⟨m, g⟩ := s
  cases g
  simp_all [SegMem.ensure]

/-- **`over` once more**: the entry `over` made or found, and its machine. -/
theorem over_overlay (s : SegMem T) (c : Nat) :
    ∃ o, (s.over c).2.seg.overlay c = some o ∧ o.cell = (s.over c).1 := by
  by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [SegMem.over, hf, ho, SegMem.abandon, setAt]

/-- `over` keeps what the machine's other fields hold but the overlay and `abandoned`. -/
theorem over_fields (s : SegMem T) (c : Nat) :
    (s.over c).2.mem = s.mem ∧ (s.over c).2.seg.own = s.seg.own ∧
      (s.over c).2.seg.next = s.seg.next ∧ (s.over c).2.seg.parLo = s.seg.parLo ∧
      (s.over c).2.seg.used = s.seg.used ∧ (s.over c).2.seg.pending = s.seg.pending ∧
      (s.over c).2.seg.nbump = s.seg.nbump ∧ (s.over c).2.seg.counts = s.seg.counts := by
  by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
    simp [SegMem.over, hf, ho, SegMem.abandon]

theorem over_foreign (s : SegMem T) (c : Nat) : (s.over c).2.foreign c = s.foreign c := by
  obtain ⟨-, -, h1, h2, -⟩ := over_fields s c
  simp only [SegMem.foreign, h1, h2]

theorem over_abandoned (h : s.foreign c = true) : (s.over c).2.seg.abandoned = true := by
  cases ho : s.seg.overlay c <;> simp [SegMem.over, h, ho, SegMem.abandon]

theorem over_some {o : Over} (ho : s.seg.overlay c = some o) :
    s.over c = (o.cell, if s.foreign c then s.abandon else s) := by
  by_cases hf : s.foreign c = true <;> simp [SegMem.over, hf, ho, SegMem.abandon]

/-- **The second `over`** of `read`'s bump, on the first's machine, abandoned or not, finds its
cell and changes nothing. -/
theorem over_again (s : SegMem T) (c : Nat) (P : Prop) [Decidable P] :
    (if P then (s.over c).2.abandon else (s.over c).2).over c =
      ((s.over c).1, if P then (s.over c).2.abandon else (s.over c).2) := by
  obtain ⟨o, ho, hc⟩ := over_overlay s c
  have hf := over_foreign s c
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    have ho' : (s.over c).2.abandon.seg.overlay c = some o := ho
    have hf' : (s.over c).2.abandon.foreign c = s.foreign c := hf
    rw [over_some ho', hc, hf']
    by_cases h : s.foreign c = true <;> simp [h, abandon_abandon]
  · simp only [hP, ↓reduceIte]
    rw [over_some ho, hc, hf]
    by_cases h : s.foreign c = true
    · simp [h, abandon_of (over_abandoned h)]
    · simp [h]

/-! ## `read` -/

/-- `read`'s machine for an own cell: `used` raised, the cell's count raised in the page,
`abandoned` if the cell was not written, `counts` raised, one more count in the row. -/
def readOwn (s : SegMem T) (c : Nat) : SegMem T :=
  let x := s.mem.cells c
  { mem := s.mem.setCell c { x with count := x.count + 1 }
    seg := { s.seg with
      used := max s.seg.used (c + 1)
      abandoned := s.seg.abandoned || decide (x.state ≠ .written)
      counts := max s.seg.counts (x.count + 1)
      nbump := s.seg.nbump + 1 } }

/-- **`read` of an own cell.** -/
theorem read_own (h : s.own c = true) :
    s.read c = ((s.mem.cells c).word, (s.mem.cells c).count, readOwn s c) := by
  have h1 : (s.ensure c).own c = true := h
  unfold SegMem.read
  simp only [SegMem.slot, h1, ↓reduceIte]
  have he : (s.ensure c).ensure c = s.ensure c := ensure_of (by simp [SegMem.ensure])
  have hae : (s.ensure c).abandon.ensure c = (s.ensure c).abandon :=
    ensure_of (by simp [SegMem.ensure, SegMem.abandon])
  have h2 : (s.ensure c).abandon.own c = true := h
  by_cases hw : (s.mem.cells c).state = .written
  · have hX : (if ((s.ensure c).mem.cells c).state ≠ CellState.written then (s.ensure c).abandon
        else s.ensure c) = s.ensure c := by
      have hw' : ((s.ensure c).mem.cells c).state = .written := hw
      simp [hw']
    rw [hX]
    simp only [SegMem.bump, he, h1, SegMem.slot, SegMem.setSlot, ↓reduceIte]
    simp [readOwn, SegMem.ensure, hw]
  · have hX : (if ((s.ensure c).mem.cells c).state ≠ CellState.written then (s.ensure c).abandon
        else s.ensure c) = (s.ensure c).abandon := by
      have hw' : ¬ ((s.ensure c).mem.cells c).state = .written := hw
      simp [hw']
    rw [hX]
    simp only [SegMem.bump, hae, h2, SegMem.slot, SegMem.setSlot, ↓reduceIte]
    simp [readOwn, SegMem.ensure, SegMem.abandon, hw]

/-- The machine after the read's first `over`, abandoned if the cell was not written. -/
def afterOver (s : SegMem T) (c : Nat) : SegMem T :=
  let p := (s.ensure c).over c
  if p.1.state ≠ .written then p.2.abandon else p.2

/-- `read`'s machine for a cell not its own: the overlay cell's count raised, the pending count
pushed, one more count in the row. -/
def readOver (s : SegMem T) (c : Nat) : SegMem T :=
  let y := ((s.ensure c).over c).1
  let s3 := afterOver s c
  let s6 := s3.setSlot c { y with count := y.count + 1 }
  { s6 with seg.pending := s6.seg.pending.push (s6.seg.nbump, c), seg.nbump := s6.seg.nbump + 1 }

/-- **`read` of a cell not its own.** -/
theorem read_not_own (h : s.own c = false) :
    s.read c = (((s.ensure c).over c).1.word, ((s.ensure c).over c).1.count, readOver s c) := by
  have h1 : (s.ensure c).own c = false := h
  unfold SegMem.read
  simp only [SegMem.slot, h1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨-, hown, -, -, hused, -⟩ := over_fields (s.ensure c) c
  have h3 : (afterOver s c).own c = false := by
    unfold afterOver
    dsimp only
    split <;> simp only [SegMem.own, SegMem.abandon, hown] <;> exact h
  have hens : (afterOver s c).ensure c = afterOver s c := ensure_of (by
    unfold afterOver
    dsimp only
    split <;>
      (show c + 1 ≤ ((s.ensure c).over c).2.seg.used; rw [hused]; exact Nat.le_max_right _ _))
  have hov : (afterOver s c).over c = (((s.ensure c).over c).1, afterOver s c) :=
    over_again (s.ensure c) c (((s.ensure c).over c).1.state ≠ .written)
  have hb : (afterOver s c).bump c = (((s.ensure c).over c).1.count, readOver s c) := by
    unfold SegMem.bump
    simp only [hens, h3, SegMem.slot, Bool.false_eq_true, ↓reduceIte, hov]
    rfl
  change (_, ((afterOver s c).bump c).1, ((afterOver s c).bump c).2) = _
  rw [hb]

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
