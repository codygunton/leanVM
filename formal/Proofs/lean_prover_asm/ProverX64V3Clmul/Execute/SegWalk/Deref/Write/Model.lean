module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Count
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `Deref` handler: the write's model

The write (`writeOf`, `Deref/Model.lean`) by its mode:

- `Pc` and `Fp` are one code with `k` (`pc + 2`, `fp`): `g_note(k)` then `g_pow(k)` (`powOf`),
  `g^k` if the shared table covers `k` (`powOf_covered`), else `1` and the segment given up
  (`powOf_uncovered`), then `put(a2, ·)` (`powPut`);
- `Cell` is `deref_cell(a2, a3)` (`derefCell_cases`): the event `Link` unless both cells are
  own, the two slots, then `put(a3, word(a2))`, `put(a2, word(a3))` or `link(a2, a3)`.

Every mode keeps what the bumps need (`WriteKeeps`): the own ranges, the rows, every slot's
count, `nbump`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (SegMem SharedGPowTable Event setAt)
open ProverAsm.Model.Segments.SegMem (slot_ownR slot_rows put_own put_rows put_count put_nbump)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back (slot_fst slot_fst_congr over_slot)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`g_note(k)`, then `g_pow(k)`**: `Pc`'s and `Fp`'s power and machine. -/
def powOf (s : SegMem GPow) (k : Nat) : K × SegMem GPow := (s.gNote k).gPow k

/-- **`Pc`'s and `Fp`'s write**: `g^k` into `a2`. -/
def powPut (s : SegMem GPow) (k a2 : Nat) : SegMem GPow :=
  (powOf s k).2.put a2 (ofK (powOf s k).1)

/-- **What a write keeps** for the bumps: the own ranges, the rows, every slot's count,
`nbump`. -/
structure WriteKeeps (s s' : SegMem GPow) : Prop where
  own : s'.seg.own = s.seg.own
  rows : s'.seg.rows = s.seg.rows
  counts : ∀ k, (s'.slot k).1.count = (s.slot k).1.count
  nbump : s'.seg.nbump = s.seg.nbump

end

public section

variable (s : SegMem GPow)

theorem writeOf_pc (pc fp a2 a3 : Nat) : writeOf .pc pc fp s a2 a3 = powPut s (pc + 2) a2 := rfl
theorem writeOf_fp (pc fp a2 a3 : Nat) : writeOf .fp pc fp s a2 a3 = powPut s fp a2 := rfl
theorem writeOf_cell (pc fp a2 a3 : Nat) : writeOf .cell pc fp s a2 a3 = s.derefCell a2 a3 := rfl

/-! ## `g_note` and `g_pow` -/

theorem gNote_mem (k : Nat) : (s.gNote k).mem = s.mem := by
  unfold SegMem.gNote
  split <;> rfl

theorem abandon_abandon : s.abandon.abandon = s.abandon := rfl

variable {s}

/-- **`k` covered**: `g^k`, the cache noting it. -/
theorem powOf_covered {k : Nat} (h : s.mem.g.covers k = true) :
    powOf s k = (s.mem.g.pow k, s.gNote k) := by
  unfold powOf SegMem.gPow
  rw [gNote_mem]
  simp only [show SharedGPowTable.covers s.mem.g k = true from h, ↓reduceIte]
  rfl

/-- **`k` not covered**: `1`, the segment given up. -/
theorem powOf_uncovered {k : Nat} (h : s.mem.g.covers k = false) :
    powOf s k = (1, s.abandon) := by
  unfold powOf
  rw [FrameAddress.gNote_uncovered h]
  unfold SegMem.gPow
  simp only [show s.abandon.mem.g = s.mem.g from rfl,
    show SharedGPowTable.covers s.mem.g k = false from h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## What a write keeps -/

theorem WriteKeeps.refl (s : SegMem GPow) : WriteKeeps s s := ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩

theorem WriteKeeps.trans {s1 s2 s3 : SegMem GPow} (h1 : WriteKeeps s1 s2)
    (h2 : WriteKeeps s2 s3) : WriteKeeps s1 s3 :=
  ⟨h2.own.trans h1.own, h2.rows.trans h1.rows, fun k ↦ (h2.counts k).trans (h1.counts k),
    h2.nbump.trans h1.nbump⟩

/-- A step that keeps what a slot reads, the rows and `nbump`. -/
theorem WriteKeeps.of_fields {s s' : SegMem GPow} (hown : s'.seg.own = s.seg.own)
    (hnext : s'.seg.next = s.seg.next) (hpar : s'.seg.parLo = s.seg.parLo)
    (hseeds : s'.seg.seeds = s.seg.seeds) (hov : s'.seg.overlay = s.seg.overlay)
    (hmem : s'.mem = s.mem) (hrows : s'.seg.rows = s.seg.rows)
    (hn : s'.seg.nbump = s.seg.nbump) : WriteKeeps s s' :=
  ⟨hown, hrows, fun k ↦ by rw [slot_fst_congr hown hnext hpar hseeds (congrFun hov k) hmem], hn⟩

theorem keeps_abandon (s : SegMem GPow) : WriteKeeps s s.abandon :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl rfl

theorem keeps_event (s : SegMem GPow) (e : Event) : WriteKeeps s (s.event e) :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl rfl

theorem keeps_ensure (s : SegMem GPow) (c : Nat) : WriteKeeps s (s.ensure c) :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl rfl

theorem slot_nbump (s : SegMem GPow) (c : Nat) : (s.slot c).2.seg.nbump = s.seg.nbump := by
  unfold SegMem.slot
  split
  · rfl
  · exact (ReadK.over_fields s c).2.2.2.2.2.2.1

/-- **The slot keeps every slot's cell**: an own cell's machine is unchanged, any other's
`over` enters the cell the slot gave. -/
theorem slot_slot (s : SegMem GPow) (c k : Nat) : ((s.slot c).2.slot k).1 = (s.slot k).1 := by
  cases hc : s.own c
  · have e : (s.slot c).2 = (s.over c).2 := by simp [SegMem.slot, hc]
    rw [e, over_slot hc]
  · simp [SegMem.slot, hc]

theorem keeps_slot (s : SegMem GPow) (c : Nat) : WriteKeeps s (s.slot c).2 :=
  ⟨slot_ownR s c, slot_rows s c, fun k ↦ by rw [slot_slot], slot_nbump s c⟩

theorem keeps_put (s : SegMem GPow) (c : Nat) (v : E) : WriteKeeps s (s.put c v) :=
  ⟨put_own s c v, put_rows s c v, put_count s c v, put_nbump s c v⟩

theorem keeps_gNote (s : SegMem GPow) (k : Nat) : WriteKeeps s (s.gNote k) := by
  unfold SegMem.gNote
  split
  · exact .of_fields rfl rfl rfl rfl rfl rfl rfl rfl
  · exact keeps_abandon s

theorem keeps_powOf (s : SegMem GPow) (k : Nat) : WriteKeeps s (powOf s k).2 := by
  refine (keeps_gNote s k).trans ?_
  show WriteKeeps _ ((s.gNote k).gPow k).2
  unfold SegMem.gPow
  split
  · exact .refl _
  · exact keeps_abandon _

theorem keeps_powPut (s : SegMem GPow) (k a2 : Nat) : WriteKeeps s (powPut s k a2) :=
  (keeps_powOf s k).trans (keeps_put _ a2 _)

/-- **A slot rewritten with its own count** keeps every slot's count. -/
theorem setSlot_count (t : SegMem GPow) (x : Nat) (cl : Cell)
    (hx : cl.count = (t.slot x).1.count) (k : Nat) :
    ((t.setSlot x cl).slot k).1.count = (t.slot k).1.count := by
  have hown : (t.setSlot x cl).own = t.own := by
    unfold SegMem.setSlot; split <;> rfl
  rw [slot_fst, slot_fst, hown]
  rw [slot_fst] at hx
  cases hox : t.own x
  · have e : t.setSlot x cl =
        { t with seg.overlay := setAt t.seg.overlay x ((t.seg.overlay x).map ({ · with cell := cl })) } := by
      simp [SegMem.setSlot, hox]
    rw [e]
    simp only [hox, Bool.false_eq_true, ↓reduceIte] at hx
    split
    · rfl
    · show (((setAt t.seg.overlay x _ k).map (·.cell)).getD (t.fresh k)).count = _
      by_cases hk : k = x
      · subst hk
        cases ho : t.seg.overlay k with
        | none => simp [setAt]
        | some o => simp only [setAt, ↓reduceIte, ho, Option.map_some, Option.getD_some] at hx ⊢; exact hx
      · simp [setAt, hk]
  · have e : t.setSlot x cl = { t with mem := t.mem.setCell x cl } := by simp [SegMem.setSlot, hox]
    rw [e]
    simp only [hox, ↓reduceIte] at hx
    by_cases hk : k = x
    · subst hk
      simp only [hox, ↓reduceIte]
      show (if k = k then cl else t.mem.cells k).count = _
      simp only [↓reduceIte]; exact hx
    · have hfr : ({ t with mem := t.mem.setCell x cl } : SegMem GPow).fresh k = t.fresh k := by
        simp [SegMem.fresh, SegMem.foreign, ProverAsm.Model.Execute.Mem.setCell, hk]
      split
      · show (if k = x then cl else t.mem.cells k).count = _
        simp only [hk, ↓reduceIte]
      · rw [hfr]

theorem keeps_setSlot (t : SegMem GPow) (x : Nat) (cl : Cell)
    (hx : cl.count = (t.slot x).1.count) : WriteKeeps t (t.setSlot x cl) := by
  refine ⟨?_, ?_, setSlot_count t x cl hx, ?_⟩ <;> (unfold SegMem.setSlot; split <;> rfl)

/-- One direction of `link` keeps the counts: the slot's cell only becomes linked. -/
theorem keeps_linkTo (s : SegMem GPow) (x y : Nat) : WriteKeeps s (s.linkTo x y) := by
  have h1 := (keeps_ensure s x).trans (keeps_slot (s.ensure x) x)
  have hsc := slot_slot (s.ensure x) x x
  unfold SegMem.linkTo
  dsimp only
  generalize (s.ensure x).slot x = p at h1 hsc ⊢
  rcases p with ⟨c, t2⟩
  dsimp only at h1 hsc ⊢
  refine WriteKeeps.trans
    (s2 := if c.state = .unwritten then t2.setSlot x { c with state := .linked } else t2) ?_
    (.of_fields rfl rfl rfl rfl rfl rfl rfl rfl)
  split
  · exact h1.trans (keeps_setSlot _ x _ (by rw [hsc]))
  · exact h1

theorem keeps_link (s : SegMem GPow) (a b : Nat) : WriteKeeps s (s.link a b) :=
  (keeps_linkTo s a b).trans (keeps_linkTo _ b a)

/-- **`deref_cell` keeps what the bumps need.** -/
theorem keeps_derefCell (s : SegMem GPow) (a2 a3 : Nat) : WriteKeeps s (s.derefCell a2 a3) := by
  unfold SegMem.derefCell
  have h0 : WriteKeeps s (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) := by
    split
    · exact keeps_event s _
    · exact .refl s
  generalize (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) = s1 at h0 ⊢
  have h2 := h0.trans (keeps_slot s1 a2)
  rcases hp2 : s1.slot a2 with ⟨c2, t2⟩
  rw [hp2] at h2
  have h3 := h2.trans (keeps_slot t2 a3)
  rcases hp3 : t2.slot a3 with ⟨c3, t3⟩
  rw [hp3] at h3
  simp only [hp2, hp3]
  split
  · exact h3.trans (keeps_put _ _ _)
  · split
    · exact h3.trans (keeps_put _ _ _)
    · exact h3.trans (keeps_link _ _ _)

/-- **Every mode's write keeps what the bumps need.** -/
theorem keeps_writeOf (mode : DerefMode) (pc fp a2 a3 : Nat) :
    WriteKeeps s (writeOf mode pc fp s a2 a3) := by
  cases mode
  · exact keeps_derefCell s a2 a3
  · exact keeps_powPut s _ a2
  · exact keeps_powPut s _ a2

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
