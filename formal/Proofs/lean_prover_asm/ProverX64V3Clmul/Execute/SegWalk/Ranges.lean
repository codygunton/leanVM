module

public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.Preserve
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract

/-!
# A segment's ranges never change

Every operation of a segment's machine keeps its own ranges, the next segment's first frame and the start of the parallel run (`SameRanges`), so the cells that the
segment reads from memory's pages (`segReads`) are the same during its whole walk. All but `g_note` and `g_log_below` also keep its cache and the g-power table
(`SameCore`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Cell GPowTable)

namespace SegMem

@[expose] public section

variable {T : Type}

/-- `s'` has the ranges of `s`. -/
def SameRanges (s s' : SegMem T) : Prop := s'.seg.own = s.seg.own ∧ s'.seg.next = s.seg.next ∧ s'.seg.parLo = s.seg.parLo

/-- `s'` has the ranges, the cache and the g-power table of `s`: every operation but `g_note` and `g_log_below`. -/
def SameCore (s s' : SegMem T) : Prop := SameRanges s s' ∧ s'.seg.cache = s.seg.cache ∧ s'.mem.g = s.mem.g

end

public section

variable {T : Type}

theorem SameRanges.refl (s : SegMem T) : SameRanges s s := ⟨rfl, rfl, rfl⟩

theorem SameRanges.trans {s s' s'' : SegMem T} (h : SameRanges s s') (h' : SameRanges s' s'') : SameRanges s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem SameCore.refl (s : SegMem T) : SameCore s s := ⟨.refl s, rfl, rfl⟩

theorem SameCore.trans {s s' s'' : SegMem T} (h : SameCore s s') (h' : SameCore s' s'') : SameCore s s'' :=
  ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- **The cells that a segment reads are the same.** -/
theorem SameRanges.reads {s s' : SegMem T} (h : SameRanges s s') :
    ProverX64V3Clmul.Execute.SegRun.segReads s'.seg = ProverX64V3Clmul.Execute.SegRun.segReads s.seg := by
  funext k
  unfold ProverX64V3Clmul.Execute.SegRun.segReads ProverX64V3Clmul.Execute.SegRun.segOwn ProverX64V3Clmul.Execute.SegRun.segForeign
  rw [h.1, h.2.1, h.2.2]

theorem abandon_core (s : SegMem T) : SameCore s s.abandon := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem event_core (s : SegMem T) (e : Event) : SameCore s (s.event e) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem ensure_core (s : SegMem T) (c : Nat) : SameCore s (s.ensure c) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem row_core (s : SegMem T) (t : Nat) : SameCore s (s.row t) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem over_core (s : SegMem T) (c : Nat) : SameCore s (s.over c).2 := by
  unfold over
  dsimp only
  generalize hs : (if s.foreign c = true then s.abandon else s) = s1
  have h1 : SameCore s s1 := by
    subst hs; split
    · exact abandon_core s
    · exact .refl s
  split
  · exact h1
  · exact h1.trans (⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)

theorem slot_core (s : SegMem T) (c : Nat) : SameCore s (s.slot c).2 := by
  unfold slot; split
  · exact .refl s
  · exact over_core s c

theorem setSlot_core (s : SegMem T) (c : Nat) (x : Cell) : SameCore s (s.setSlot c x) := by
  unfold setSlot; split <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem observe_core (s : SegMem T) (c : Nat) : SameCore s (s.observe c).2 := by
  unfold observe
  dsimp only
  have h := slot_core s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h
  · exact h
  · exact h.trans (abandon_core _)
  · split
    · exact h.trans (abandon_core _)
    · exact h.trans (event_core _ _)
  · exact h.trans (event_core _ _)

theorem store_core (s : SegMem T) (c : Nat) (v : E) : SameCore s (s.store c v).2 := by
  unfold store
  dsimp only
  have h := slot_core s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h.trans (abandon_core _)
  · have h2 := h.trans (setSlot_core s1 c { x with word := v, state := .written })
    split
    · exact h2.trans (event_core _ _)
    · exact h2

theorem spreadTo_core (v : E) : ∀ (ps : List Nat) (acc : List Nat × SegMem T),
    SameCore acc.2 (spreadTo v ps acc).2
  | [], acc => .refl _
  | p :: ps, (todo, s) => by
    unfold spreadTo
    dsimp only
    have h := store_core s p v
    revert h
    rcases s.store p v with ⟨l, s1⟩
    intro h
    exact h.trans (spreadTo_core v ps _)

theorem spreadLoop_core (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    SameCore s (spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => .refl s
  | n + 1, c :: todo, s => by
    unfold spreadLoop
    dsimp only
    have h := spreadTo_core v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
    revert h
    rcases spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] }) with
      ⟨todo', s1⟩
    intro h
    exact SameCore.trans ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ (h.trans (spreadLoop_core v n todo' s1))

theorem spread_core (s : SegMem T) (c : Nat) (v : E) : SameCore s (s.spread c v) :=
  spreadLoop_core v _ _ s

theorem linkTo_core (s : SegMem T) (x y : Nat) : SameCore s (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  have h := (ensure_core s x).trans (slot_core (s.ensure x) x)
  revert h
  rcases (s.ensure x).slot x with ⟨cx, s1⟩
  intro h
  dsimp only
  refine h.trans (SameCore.trans ?_ (⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩))
  split
  · exact setSlot_core _ _ _
  · exact .refl _

theorem link_core (s : SegMem T) (a b : Nat) : SameCore s (s.link a b) :=
  (linkTo_core s a b).trans (linkTo_core _ b a)

theorem put_core (s : SegMem T) (c : Nat) (v : E) : SameCore s (s.put c v) := by
  unfold put
  dsimp only
  have h := (ensure_core s c).trans (store_core (s.ensure c) c v)
  revert h
  rcases (s.ensure c).store c v with ⟨l, s1⟩
  intro h
  dsimp only
  split
  · exact h.trans (spread_core _ _ _)
  · exact h

theorem bump_core (s : SegMem T) (c : Nat) : SameCore s (s.bump c).2 := by
  unfold bump
  dsimp only
  have h := (ensure_core s c).trans (slot_core (s.ensure c) c)
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only
  have h2 := h.trans (setSlot_core s1 c { x with count := x.count + 1 })
  refine SameCore.trans ?_ (⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)
  split
  · exact h2.trans (⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)
  · exact h2.trans (⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)

theorem read_core (s : SegMem T) (c : Nat) : SameCore s (s.read c).2.2 := by
  unfold read
  dsimp only
  have h := (ensure_core s c).trans (slot_core (s.ensure c) c)
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only
  have h2 : SameCore s (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact h.trans (abandon_core _)
    · exact h
  have h3 := h2.trans (bump_core _ c)
  revert h3
  rcases (if x.state ≠ .written then s1.abandon else s1).bump c with ⟨n, s2⟩
  intro h3
  exact h3

theorem derefCell_core (s : SegMem T) (a2 a3 : Nat) : SameCore s (s.derefCell a2 a3) := by
  unfold derefCell
  dsimp only
  generalize hs : (if (!(s.own a2 && s.own a3)) = true then s.event (.link a2 a3) else s) = s0
  have h0 : SameCore s s0 := by
    subst hs; split
    · exact event_core _ _
    · exact .refl _
  have h1 := h0.trans (slot_core s0 a2)
  revert h1
  rcases s0.slot a2 with ⟨c2, s1⟩
  intro h1
  have h2 := h1.trans (slot_core s1 a3)
  revert h2
  rcases s1.slot a3 with ⟨c3, s2⟩
  intro h2
  dsimp only
  split
  · exact h2.trans (put_core _ _ _)
  · split
    · exact h2.trans (put_core _ _ _)
    · exact h2.trans (link_core _ _ _)

theorem abandon_ranges (s : SegMem T) : SameRanges s s.abandon := (abandon_core s).1
theorem event_ranges (s : SegMem T) (e : Event) : SameRanges s (s.event e) := (event_core s e).1
theorem ensure_ranges (s : SegMem T) (c : Nat) : SameRanges s (s.ensure c) := (ensure_core s c).1
theorem row_ranges (s : SegMem T) (t : Nat) : SameRanges s (s.row t) := (row_core s t).1
theorem over_ranges (s : SegMem T) (c : Nat) : SameRanges s (s.over c).2 := (over_core s c).1
theorem slot_ranges (s : SegMem T) (c : Nat) : SameRanges s (s.slot c).2 := (slot_core s c).1
theorem setSlot_ranges (s : SegMem T) (c : Nat) (x : Cell) : SameRanges s (s.setSlot c x) := (setSlot_core s c x).1
theorem observe_ranges (s : SegMem T) (c : Nat) : SameRanges s (s.observe c).2 := (observe_core s c).1
theorem store_ranges (s : SegMem T) (c : Nat) (v : E) : SameRanges s (s.store c v).2 := (store_core s c v).1
theorem spread_ranges (s : SegMem T) (c : Nat) (v : E) : SameRanges s (s.spread c v) := (spread_core s c v).1
theorem linkTo_ranges (s : SegMem T) (x y : Nat) : SameRanges s (s.linkTo x y) := (linkTo_core s x y).1
theorem link_ranges (s : SegMem T) (a b : Nat) : SameRanges s (s.link a b) := (link_core s a b).1
theorem put_ranges (s : SegMem T) (c : Nat) (v : E) : SameRanges s (s.put c v) := (put_core s c v).1
theorem bump_ranges (s : SegMem T) (c : Nat) : SameRanges s (s.bump c).2 := (bump_core s c).1
theorem read_ranges (s : SegMem T) (c : Nat) : SameRanges s (s.read c).2.2 := (read_core s c).1
theorem derefCell_ranges (s : SegMem T) (a2 a3 : Nat) : SameRanges s (s.derefCell a2 a3) := (derefCell_core s a2 a3).1

variable [GPowTable T] [SharedGPowTable T]

theorem gNote_ranges (s : SegMem T) (k : Nat) : SameRanges s (s.gNote k) := by
  unfold gNote; split
  · exact ⟨rfl, rfl, rfl⟩
  · exact abandon_ranges s

omit [GPowTable T] in
theorem gGrow_ranges (s : SegMem T) (k : Nat) : SameRanges s (s.gGrow k) := by
  unfold gGrow; split
  · exact .refl s
  · exact abandon_ranges s

theorem gPow_ranges (s : SegMem T) (k : Nat) : SameRanges s (s.gPow k).2 := by
  unfold gPow; split
  · exact .refl s
  · exact abandon_ranges s

theorem gPow_core (s : SegMem T) (k : Nat) : SameCore s (s.gPow k).2 := by
  unfold gPow; split
  · exact .refl s
  · exact abandon_core s

omit [GPowTable T] in
theorem gLogBelow_ranges (s : SegMem T) (x : K) (b : Nat) : SameRanges s (s.gLogBelow x b).2 := by
  unfold gLogBelow
  split
  · exact .refl s
  · split
    · exact .refl s
    · exact ⟨rfl, rfl, rfl⟩

/-- **Every operation of the segment's machine keeps its ranges.** -/
theorem ranges_preserves (s0 : SegMem T) : ProverAsm.Model.Execute.Preserves (M := SegMem T) (SameRanges s0) where
  ensure s c h := h.trans (ensure_ranges s c)
  written s c h := by
    show SameRanges s0 (match s.observe c with | (x, s) => (x.state == Execute.CellState.written, s)).2
    have := h.trans (observe_ranges s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show SameRanges s0 (match s.observe c with | (x, s) => (x.word, s)).2
    have := h.trans (observe_ranges s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := h.trans (read_ranges s c)
  put s c v m' h e := by cases e; exact h.trans (put_ranges s c v)
  bump s c h := h.trans (bump_ranges s c)
  derefCell s a b m' h e := by cases e; exact h.trans (derefCell_ranges s a b)
  row s t h := h.trans (row_ranges s t)
  gNote s k h := h.trans (gNote_ranges s k)
  gGrow s k h := h.trans (gGrow_ranges s k)
  gPow s k h := h.trans (gPow_ranges s k)
  gLogBelow s x b h := h.trans (gLogBelow_ranges s x b)

end

end SegMem

end ProverAsm.Model.Segments
