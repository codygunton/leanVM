module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Model
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Heavy

/-!
# How far a step raises the cells' counts

The code keeps each cell's access count (`Cell.count`) in a `u32`, which the model's `Nat` matches
while no count passes `2^32`. A hint raises no count, and an op raises each cell's at most
`cellBumps` (`10`) times: `KECCAK` reads a cell at most once per operand run and writes it at most
once (`ProverAsm.Model.Execute.CountBound`), the other ops name three cells. So the loop keeps
room for `cellBumps` bumps of each cell per step left (`ModelOk.room`), which gives each op's
`CountsFit 3` and `KECCAK`'s `CountsFit cellBumps` (every prefix of a step's bumps raises a cell at
most `cellBumps` times too).

- `Grow j s s'`: every cell as the segment sees it (`SegMem.view`, `slot`'s cell) has its count at
  least `s`'s and at most `j` above it (`Grow 0` keeps every count: `Grow.segCnt`);
- `GrowL l s s'`: each cell's count at least `s`'s, at most its multiplicity in `l` above it;
- `GrowS j x`, `GrowSL l x`: `x` raises the counts so where it succeeds;
- `runHintS_grow`: a hint raises none; `runOpS_grow`: an op at most `cellBumps`; `gGrow_grow`:
  none.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open ProverAsm.Model.Execute ProverAsm.Model.Execute.Machine
open ProverAsm.Model.Segments (SegMem setAt)
open ProverAsm.Model.Segments.SegMem
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The segment's primitives -/

section Prims

variable {T : Type}

/-- **Every count at most `j` higher**: each cell as `s'` sees it (`view`) has its count at least
`s`'s, at most `j` above it. -/
def Grow (j : Nat) (s s' : SegMem T) : Prop :=
  ∀ k, (s.view k).count ≤ (s'.view k).count ∧ (s'.view k).count ≤ (s.view k).count + j

namespace Grow

variable {i j : Nat} {s s' s'' : SegMem T}

theorem of_view (h : s'.view = s.view) : Grow j s s' := fun k ↦ by rw [h]; omega

theorem refl (s : SegMem T) : Grow j s s := of_view rfl

theorem trans (h : Grow i s s') (h' : Grow j s' s'') : Grow (i + j) s s'' := fun k ↦ by
  have := h k; have := h' k; omega

theorem mono (h : Grow i s s') (hij : i ≤ j) : Grow j s s' := fun k ↦ by have := h k; omega

/-- A step that changes one cell's view, to a count at most `j` higher. -/
theorem of_setAt {c : Nat} {x : Cell} (h : s'.view = setAt s.view c x)
    (hx : (s.view c).count ≤ x.count ∧ x.count ≤ (s.view c).count + j) : Grow j s s' := fun k ↦ by
  rw [h]; unfold setAt; split
  · subst_vars; exact hx
  · omega

/-- **`Grow 0` keeps every count** (`segCnt`). -/
theorem segCnt (h : Grow 0 s s') : ProverAsm.Model.Segments.segCnt s' =
    ProverAsm.Model.Segments.segCnt s := funext fun k ↦ by
  have := h k
  unfold ProverAsm.Model.Segments.segCnt
  rw [slot_fst, slot_fst]
  omega

end Grow

open Grow

theorem grow_slot (s : SegMem T) (c : Nat) : Grow 0 s (s.slot c).2 := of_view (slot_view s c)

theorem view_observe (s : SegMem T) (c : Nat) : (s.observe c).2.view = s.view := by
  unfold SegMem.observe
  dsimp only
  split <;> (try split) <;> simp [slot_view]

theorem grow_store (s : SegMem T) (c : Nat) (v : E) : Grow 0 s (s.store c v).2 := by
  rw [ProverAsm.Model.Segments.SegMem.store_eq]
  split
  · exact of_view (by rw [view_abandon, slot_view])
  · have hv : ((s.slot c).2.setSlot c { s.view c with word := v, state := .written }).view =
        setAt s.view c { s.view c with word := v, state := .written } := by
      rw [setSlot_view _ (slot_entered s c), slot_view]
    dsimp only
    split
    · exact of_setAt (by rw [view_event]; exact hv) (by simp)
    · exact of_setAt hv (by simp)

theorem grow_spreadTo (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    Grow 0 s (spreadTo v ps (todo, s)).2
  | [], _, s => .refl s
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    exact (grow_store s p v).trans (grow_spreadTo v ps _ _)

theorem grow_spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    Grow 0 s (spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => by rw [spreadLoop_nil]; exact .refl s
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    exact ((of_view rfl : Grow 0 s (s.clearLinks c)).trans (grow_spreadTo v _ _ _)).trans
      (grow_spreadLoop v n _ _)

theorem grow_put (s : SegMem T) (c : Nat) (v : E) : Grow 0 s (s.put c v) := by
  have h1 : Grow 0 s ((s.ensure c).store c v).2 :=
    (of_view (view_ensure c) : Grow 0 s (s.ensure c)).trans (grow_store _ c v)
  unfold SegMem.put
  dsimp only
  split
  · exact h1.trans (grow_spreadLoop v _ _ _)
  · exact h1

theorem grow_linkTo (s : SegMem T) (x y : Nat) : Grow 0 s (s.linkTo x y) := by
  unfold linkTo
  dsimp only
  split
  · show Grow 0 s ((((s.ensure x).slot x).2).setSlot x _)
    refine of_setAt (c := x) (x := { ((s.ensure x).slot x).1 with state := .linked }) ?_ ?_
    · rw [setSlot_view _ (slot_entered _ _), slot_view, view_ensure]
    · simp [slot_fst]
  · show Grow 0 s ((s.ensure x).slot x).2
    exact of_view (by rw [slot_view, view_ensure])

theorem grow_link (s : SegMem T) (a b : Nat) : Grow 0 s (s.link a b) :=
  (grow_linkTo s a b).trans (grow_linkTo _ b a)

theorem grow_derefCell (s : SegMem T) (a2 a3 : Nat) : Grow 0 s (s.derefCell a2 a3) := by
  have h0 : Grow 0 s (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) := by
    split
    · exact of_view rfl
    · exact .refl s
  rw [ProverAsm.Model.Segments.SegMem.derefCell_eq]
  generalize (if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s) = s0 at h0 ⊢
  beta_reduce
  have h1 := h0.trans ((grow_slot s0 a2).trans (grow_slot _ a3))
  split
  · exact h1.trans (grow_put _ a3 _)
  · split
    · exact h1.trans (grow_put _ a2 _)
    · exact h1.trans (grow_link _ a2 a3)

theorem grow_bump (s : SegMem T) (c : Nat) : Grow 1 s (s.bump c).2 := by
  have hv : (((s.ensure c).slot c).2.setSlot c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }).view =
      setAt s.view c { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } := by
    rw [setSlot_view _ (slot_entered _ _), slot_view, view_ensure]
  have hx : (s.view c).count ≤ ({ ((s.ensure c).slot c).1 with
      count := ((s.ensure c).slot c).1.count + 1 } : Cell).count ∧
      ({ ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } : Cell).count
        ≤ (s.view c).count + 1 := by
    simp [slot_fst]
  unfold SegMem.bump
  dsimp only
  split
  · exact of_setAt hv hx
  · exact of_setAt hv hx

theorem grow_read (s : SegMem T) (c : Nat) : Grow 1 s (s.read c).2.2 := by
  have h1 : Grow 0 s ((s.ensure c).slot c).2 :=
    (of_view (view_ensure c) : Grow 0 s (s.ensure c)).trans (grow_slot _ c)
  unfold SegMem.read
  dsimp only
  split
  · exact ((h1.trans (of_view view_abandon : Grow 0 _ ((s.ensure c).slot c).2.abandon)).trans
      (grow_bump _ c)).mono (by omega)
  · exact (h1.trans (grow_bump _ c)).mono (by omega)

theorem grow_row (s : SegMem T) (t : Nat) : Grow 0 s (s.row t) := of_view rfl

/-! ### Per cell -/

/-- **Each count at most its multiplicity in `l` higher**: each cell as `s'` sees it (`view`) has
its count at least `s`'s, at most `l.count k` above it. -/
def GrowL (l : List Nat) (s s' : SegMem T) : Prop :=
  ∀ k, (s.view k).count ≤ (s'.view k).count ∧ (s'.view k).count ≤ (s.view k).count + l.count k

namespace GrowL

variable {l l' : List Nat} {s s' s'' : SegMem T}

theorem of_grow0 (h : Grow 0 s s') : GrowL l s s' := fun k ↦ by have := h k; omega

theorem trans (h : GrowL l s s') (h' : GrowL l' s' s'') : GrowL (l ++ l') s s'' := fun k ↦ by
  have := h k; have := h' k; rw [List.count_append]; omega

theorem mono (h : GrowL l s s') (hl : List.Sublist l l') : GrowL l' s s' := fun k ↦ by
  have := h k; have := hl.count_le k; omega

/-- Each multiplicity at most `j`: every count at most `j` higher. -/
theorem grow (h : GrowL l s s') {j : Nat} (hj : ∀ k, l.count k ≤ j) : Grow j s s' := fun k ↦ by
  have := h k; have := hj k; omega

/-- A step that changes one cell's view, to a count at most one higher. -/
theorem of_setAt {c : Nat} {x : Cell} (h : s'.view = setAt s.view c x)
    (hx : (s.view c).count ≤ x.count ∧ x.count ≤ (s.view c).count + 1) : GrowL [c] s s' := fun k ↦ by
  rw [h]; unfold setAt; split
  · subst_vars; rw [List.count_singleton_self]; exact hx
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

end GrowL

theorem growL_bump (s : SegMem T) (c : Nat) : GrowL [c] s (s.bump c).2 := by
  have hv : (((s.ensure c).slot c).2.setSlot c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }).view =
      setAt s.view c { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } := by
    rw [setSlot_view _ (slot_entered _ _), slot_view, view_ensure]
  have hx : (s.view c).count ≤ ({ ((s.ensure c).slot c).1 with
      count := ((s.ensure c).slot c).1.count + 1 } : Cell).count ∧
      ({ ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } : Cell).count
        ≤ (s.view c).count + 1 := by
    simp [slot_fst]
  unfold SegMem.bump
  dsimp only
  split
  · exact GrowL.of_setAt hv hx
  · exact GrowL.of_setAt hv hx

theorem growL_read (s : SegMem T) (c : Nat) : GrowL [c] s (s.read c).2.2 := by
  have h1 : Grow 0 s ((s.ensure c).slot c).2 :=
    (of_view (view_ensure c) : Grow 0 s (s.ensure c)).trans (grow_slot _ c)
  unfold SegMem.read
  dsimp only
  split
  · exact (GrowL.of_grow0 (l := []) (h1.trans
      (of_view view_abandon : Grow 0 _ ((s.ensure c).slot c).2.abandon))).trans (growL_bump _ c)
  · exact (GrowL.of_grow0 (l := []) h1).trans (growL_bump _ c)

variable [ProverAsm.Model.Execute.GPowTable T] [ProverAsm.Model.Segments.SharedGPowTable T]

theorem grow_gNote (s : SegMem T) (k : Nat) : Grow 0 s (s.gNote k) := by
  unfold SegMem.gNote; split <;> exact of_view rfl

omit [ProverAsm.Model.Execute.GPowTable T] in
theorem grow_gGrow (s : SegMem T) (k : Nat) : Grow 0 s (s.gGrow k) := by
  unfold SegMem.gGrow; split <;> exact of_view rfl

theorem grow_gPow (s : SegMem T) (k : Nat) : Grow 0 s (s.gPow k).2 := by
  unfold SegMem.gPow; split <;> exact of_view rfl

omit [ProverAsm.Model.Execute.GPowTable T] in
theorem grow_gLogBelow (s : SegMem T) (x : K) (b : Nat) : Grow 0 s (s.gLogBelow x b).2 := by
  unfold SegMem.gLogBelow
  split
  · exact of_view rfl
  · split <;> exact of_view rfl

end Prims

/-! ## The interpreter's computations -/

/-- **`x` raises no count by more than `j`** where it succeeds. -/
def GrowS {α : Type} (j : Nat) (x : MachineM (SegMem GPow) α) : Prop :=
  ∀ m a m', x m = .ok (a, m') → Grow j m m'

namespace GrowS

variable {α β : Type} {i j : Nat}

theorem mono {x : MachineM (SegMem GPow) α} (h : GrowS i x) (hij : i ≤ j) : GrowS j x :=
  fun m a m' hx ↦ (h m a m' hx).mono hij

theorem pure (a : α) : GrowS j (Pure.pure a : MachineM (SegMem GPow) α) := by
  intro m _ m' h; cases h; exact .refl m

theorem throw (e : Fault) : GrowS j (MonadExcept.throw e : MachineM (SegMem GPow) α) := by
  intro _ _ _ h; cases h

theorem throw_bind (e : Fault) {f : α → MachineM (SegMem GPow) β} :
    GrowS j ((MonadExcept.throw e : MachineM (SegMem GPow) α) >>= f) := by
  intro _ _ _ h; cases h

theorem lift (x : Except Fault α) : GrowS j (MonadLiftT.monadLift x : MachineM (SegMem GPow) α) := by
  intro m a m' h
  cases x with
  | error => cases h
  | ok => cases h; exact .refl m

theorem bind {x : MachineM (SegMem GPow) α} {f : α → MachineM (SegMem GPow) β} (hx : GrowS i x)
    (hf : ∀ a, GrowS j (f a)) : GrowS (i + j) (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact (hx m p.1 p.2 hxm).trans (hf p.1 p.2 b m' h)

/-- A last step that returns a value. -/
theorem bind_pure {x : MachineM (SegMem GPow) α} (hx : GrowS j x) (f : α → β) :
    GrowS j (x >>= fun a ↦ Pure.pure (f a)) := by
  simpa using bind hx fun a ↦ pure (j := 0) (f a)

/-- A first step that raises no count. -/
theorem bind0 {x : MachineM (SegMem GPow) α} {f : α → MachineM (SegMem GPow) β} (hx : GrowS 0 x)
    (hf : ∀ a, GrowS j (f a)) : GrowS j (x >>= f) := by
  simpa using bind hx hf

/-- A first step that raises a count once. -/
theorem bind1 {x : MachineM (SegMem GPow) α} {f : α → MachineM (SegMem GPow) β} (hx : GrowS 1 x)
    (hf : ∀ a, GrowS j (f a)) : GrowS (j + 1) (x >>= f) := by
  simpa [Nat.add_comm] using bind hx hf

/-- A lifted step, whose result the rest may use. -/
theorem bindLift {x : Except Fault α} {f : α → MachineM (SegMem GPow) β}
    (hf : ∀ a, x = .ok a → GrowS j (f a)) :
    GrowS j ((MonadLiftT.monadLift x : MachineM (SegMem GPow) α) >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases x with
  | error => cases h
  | ok a => exact hf a rfl m b m' h

theorem map {f : α → β} {x : MachineM (SegMem GPow) α} (hx : GrowS j x) : GrowS j (f <$> x) := by
  intro m b m' h
  rw [MachineM.map_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; cases h; exact hx m p.1 p.2 hxm

theorem discard {x : MachineM (SegMem GPow) α} (hx : GrowS j x) : GrowS j (Functor.discard x) := by
  intro m b m' h
  rw [MachineM.discard_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; cases h; exact hx m p.1 p.2 hxm

/-- Each element's step at most `j`: the list's at most `j` per element. -/
theorem forM {γ : Type} {f : γ → MachineM (SegMem GPow) PUnit} (hf : ∀ a, GrowS j (f a)) :
    ∀ l : List γ, GrowS (j * l.length) (l.forM f)
  | [] => pure _
  | a :: l => by
    have := bind (hf a) fun _ ↦ forM hf l
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact this

theorem forM0 {γ : Type} {f : γ → MachineM (SegMem GPow) PUnit} (hf : ∀ a, GrowS 0 (f a))
    (l : List γ) : GrowS 0 (l.forM f) := by
  simpa using forM hf l

theorem foldlM0 {γ : Type} {f : β → γ → MachineM (SegMem GPow) β} (hf : ∀ b a, GrowS 0 (f b a)) :
    ∀ (l : List γ) (b : β), GrowS 0 (l.foldlM f b)
  | [], b => pure b
  | a :: l, b => bind0 (hf b a) fun b' ↦ foldlM0 hf l b'

theorem mapM0 {γ : Type} {f : γ → MachineM (SegMem GPow) β} (hf : ∀ a, GrowS 0 (f a)) :
    ∀ l : List γ, GrowS 0 (l.mapM f)
  | [] => by
    intro m a m' h
    exact pure (j := 0) ([] : List β) m a m' h
  | a :: l => by
    rw [List.mapM_cons]
    exact bind0 (hf a) fun b ↦ bind0 (mapM0 hf l) fun bs ↦ pure _

/-! ### The machine's primitives -/

/-- A primitive's step, as `Prod.snd` of its result. -/
private theorem snd_eq {m' : SegMem GPow} {a : α} {p : α × SegMem GPow}
    (h : (Except.ok p : Except Fault _) = .ok (a, m')) : m' = p.2 :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

open Machine

theorem ensureS (c : Nat) : GrowS 0 (ensureS c : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact Grow.of_view rfl
theorem writtenS (c : Nat) : GrowS 0 (writtenS c : MachineM (SegMem GPow) Bool) := by
  intro m _ m' h; rw [snd_eq h]; exact Grow.of_view (view_observe m c)
theorem getS (c : Nat) : GrowS 0 (getS c : MachineM (SegMem GPow) E) := by
  intro m _ m' h; rw [snd_eq h]; exact Grow.of_view (view_observe m c)
theorem readS (c : Nat) : GrowS 1 (readS c : MachineM (SegMem GPow) E) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_read m c
theorem putS (c : Nat) (v : E) : GrowS 0 (putS c v : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h
  simp only [Machine.putS] at h
  cases h
  exact grow_put m c v
theorem bumpS (c : Nat) : GrowS 1 (bumpS c : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_bump m c
theorem derefCellS (a b : Nat) : GrowS 0 (derefCellS a b : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h
  simp only [Machine.derefCellS] at h
  cases h
  exact grow_derefCell m a b
theorem rowS (t : Nat) : GrowS 0 (rowS t : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_row m t
theorem gNoteS (k : Nat) : GrowS 0 (gNoteS k : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_gNote m k
theorem gGrowS (k : Nat) : GrowS 0 (gGrowS k : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_gGrow m k
theorem gPowS (k : Nat) : GrowS 0 (gPowS k : MachineM (SegMem GPow) K) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_gPow m k
theorem gNotePowS (k : Nat) : GrowS 0 (gNotePowS k : MachineM (SegMem GPow) K) := by
  intro m _ m' h; rw [snd_eq h]; exact (grow_gNote m k).trans (grow_gPow _ k)
theorem gGrowPowS (k : Nat) : GrowS 0 (gGrowPowS k : MachineM (SegMem GPow) K) := by
  intro m _ m' h; rw [snd_eq h]; exact (grow_gGrow m k).trans (grow_gPow _ k)
theorem gLogBelowS (x : K) (b : Nat) :
    GrowS 0 (gLogBelowS x b : MachineM (SegMem GPow) (Option Nat)) := by
  intro m _ m' h; rw [snd_eq h]; exact grow_gLogBelow m x b

theorem putCountedS (c : Nat) (v : E) : GrowS 1 (putCountedS c v : MachineM (SegMem GPow) Unit) :=
  bind0 (putS c v) fun _ ↦ bumpS c

end GrowS

/-! ### Per cell -/

/-- **`x` raises each count by at most its multiplicity in `l`** where it succeeds. -/
def GrowSL {α : Type} (l : List Nat) (x : MachineM (SegMem GPow) α) : Prop :=
  ∀ m a m', x m = .ok (a, m') → GrowL l m m'

namespace GrowSL

variable {α β : Type} {l l' : List Nat}

theorem of_growS0 {x : MachineM (SegMem GPow) α} (h : GrowS 0 x) : GrowSL l x :=
  fun m a m' hx ↦ GrowL.of_grow0 (h m a m' hx)

theorem toGrowS {x : MachineM (SegMem GPow) α} (h : GrowSL l x) {j : Nat}
    (hj : ∀ k, l.count k ≤ j) : GrowS j x :=
  fun m a m' hx ↦ (h m a m' hx).grow hj

theorem mono {x : MachineM (SegMem GPow) α} (h : GrowSL l x) (hl : List.Sublist l l') : GrowSL l' x :=
  fun m a m' hx ↦ (h m a m' hx).mono hl

theorem of_append_nil {x : MachineM (SegMem GPow) α} (h : GrowSL (l ++ []) x) : GrowSL l x := by
  rwa [List.append_nil] at h

theorem throw (e : Fault) : GrowSL l (MonadExcept.throw e : MachineM (SegMem GPow) α) := by
  intro _ _ _ h; cases h

theorem bind {x : MachineM (SegMem GPow) α} {f : α → MachineM (SegMem GPow) β} (hx : GrowSL l x)
    (hf : ∀ a, GrowSL l' (f a)) : GrowSL (l ++ l') (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact (hx m p.1 p.2 hxm).trans (hf p.1 p.2 b m' h)

/-- A first step that raises no count. -/
theorem bind0 {x : MachineM (SegMem GPow) α} {f : α → MachineM (SegMem GPow) β} (hx : GrowS 0 x)
    (hf : ∀ a, GrowSL l (f a)) : GrowSL l (x >>= f) :=
  bind (l := []) (of_growS0 hx) hf

/-- A last step that returns a value. -/
theorem bind_pure {x : MachineM (SegMem GPow) α} (hx : GrowSL l x) (f : α → β) :
    GrowSL l (x >>= fun a ↦ Pure.pure (f a)) :=
  of_append_nil (bind hx fun a ↦ of_growS0 (GrowS.pure (j := 0) (f a)))

/-- A lifted step, whose result the rest may use. -/
theorem bindLift {x : Except Fault α} {f : α → MachineM (SegMem GPow) β}
    (hf : ∀ a, x = .ok a → GrowSL l (f a)) :
    GrowSL l ((MonadLiftT.monadLift x : MachineM (SegMem GPow) α) >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases x with
  | error => cases h
  | ok a => exact hf a rfl m b m' h

/-- Each element's step raises its cell's count: the list's raise the cells' of the list. -/
theorem forM {γ : Type} (cell : γ → Nat) {f : γ → MachineM (SegMem GPow) PUnit}
    (hf : ∀ a, GrowSL [cell a] (f a)) : ∀ l : List γ, GrowSL (l.map cell) (l.forM f)
  | [] => of_growS0 (GrowS.pure _)
  | a :: l => bind (hf a) fun _ ↦ forM cell hf l

theorem readS (c : Nat) : GrowSL [c] (Machine.readS c : MachineM (SegMem GPow) E) := by
  intro m _ m' h; rw [GrowS.snd_eq h]; exact growL_read m c

theorem bumpS (c : Nat) : GrowSL [c] (Machine.bumpS c : MachineM (SegMem GPow) Unit) := by
  intro m _ m' h; rw [GrowS.snd_eq h]; exact growL_bump m c

theorem putCountedS (c : Nat) (v : E) :
    GrowSL [c] (Machine.putCountedS c v : MachineM (SegMem GPow) Unit) :=
  bind0 (GrowS.putS c v) fun _ ↦ bumpS c

end GrowSL

/-- The first components of a zip, a prefix of the first list. -/
theorem map_fst_zip_sublist {α β : Type} : ∀ (l₁ : List α) (l₂ : List β), List.Sublist ((l₁.zip l₂).map Prod.fst) l₁
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by simpa using (map_fst_zip_sublist l₁ l₂).cons_cons a

/-! ## Hints raise no count -/

section Hints

/-- One step of `grow0`: a primitive, a combinator, or a split. -/
local syntax "grow0_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| grow0_step) => `(tactic| first
  | split
  | dsimp only
  | with_reducible exact GrowS.pure _ | with_reducible exact GrowS.throw _
  | with_reducible exact GrowS.lift _
  | with_reducible exact GrowS.ensureS _ | with_reducible exact GrowS.writtenS _
  | with_reducible exact GrowS.getS _ | with_reducible exact GrowS.putS _ _
  | with_reducible exact GrowS.derefCellS _ _ | with_reducible exact GrowS.rowS _
  | with_reducible exact GrowS.gNoteS _ | with_reducible exact GrowS.gGrowS _
  | with_reducible exact GrowS.gNotePowS _ | with_reducible exact GrowS.gGrowPowS _
  | with_reducible exact GrowS.gPowS _ | with_reducible exact GrowS.gLogBelowS _ _
  | with_reducible refine GrowS.bind0 ?_ fun _ ↦ ?_ | with_reducible refine GrowS.map ?_
  | with_reducible refine GrowS.discard ?_
  | with_reducible refine GrowS.forM0 (fun _ ↦ ?_) _
  | with_reducible refine GrowS.foldlM0 (fun _ _ ↦ ?_) _ _
  | with_reducible refine GrowS.mapM0 (fun _ ↦ ?_) _)

/-- Close a goal `GrowS 0 x` by `x`'s structure, `x` reading and bumping nothing. -/
local macro "grow0" : tactic => `(tactic| repeat' grow0_step)

theorem gLogOrS_grow (x : K) (b : Nat) (f : Fault) :
    GrowS 0 (gLogOrS x b f : MachineM (SegMem GPow) Nat) := by
  unfold gLogOrS; grow0

set_option hygiene false in
local macro_rules | `(tactic| grow0_step) => `(tactic| with_reducible exact gLogOrS_grow _ _ _)

theorem heapBaseS_grow (c : Nat) : GrowS 0 (heapBaseS c : MachineM (SegMem GPow) Nat) := by
  unfold heapBaseS; grow0

set_option hygiene false in
local macro_rules | `(tactic| grow0_step) => `(tactic| with_reducible exact heapBaseS_grow _)

theorem bitsBaseS_grow (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    GrowS 0 (bitsBaseS fp d len : MachineM (SegMem GPow) Nat) := by
  unfold bitsBaseS; grow0

theorem putRunS_grow (b : Nat) (vs : List E) : GrowS 0 (putRunS b vs : MachineM (SegMem GPow) Unit) := by
  unfold putRunS; grow0

theorem putEachS_grow (b n : Nat) (f : Nat → E) :
    GrowS 0 (putEachS b n f : MachineM (SegMem GPow) Unit) := by
  unfold putEachS; grow0

theorem allocateS_grow (r : Run) (ptr size : Nat) :
    GrowS 0 (allocateS r ptr size : MachineM (SegMem GPow) Run) := by
  unfold allocateS; grow0

theorem log2CeilWordS_grow (b nbits : Nat) :
    GrowS 0 (log2CeilWordS b nbits : MachineM (SegMem GPow) Nat) := by
  unfold log2CeilWordS; grow0

set_option hygiene false in
local macro_rules | `(tactic| grow0_step) => `(tactic| first
  | with_reducible exact bitsBaseS_grow _ _ _ | with_reducible exact putRunS_grow _ _
  | with_reducible exact putEachS_grow _ _ _ | with_reducible exact allocateS_grow _ _ _
  | with_reducible exact log2CeilWordS_grow _ _)

/-- **A hint raises no count**: it reads and bumps no cell. -/
theorem runHintS_grow (r : Run) (h : RHint) (sid : Nat) :
    GrowS 0 (runHintS r h sid : MachineM (SegMem GPow) Run) := by
  unfold runHintS; cases h <;> grow0

/-- **The hints of a list raise no count.** -/
theorem hintsFold_grow (hs : List (RHint × Nat)) (r : Run) :
    GrowS 0 (hs.foldlM hintStepS r : MachineM (SegMem GPow) Run) :=
  GrowS.foldlM0 (f := hintStepS) (fun r x ↦ runHintS_grow r x.1 x.2) hs r

/-! ## An op raises each count at most `30` times -/

/-- One step of `grow`: `grow0`'s, or a first step bumping once. -/
local syntax "grow_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| grow_step) => `(tactic| first
  | split
  | dsimp only
  | with_reducible exact GrowS.pure _ | with_reducible exact GrowS.throw _
  | with_reducible exact (GrowS.readS _).mono (by omega)
  | with_reducible exact (GrowS.bumpS _).mono (by omega)
  | with_reducible exact (GrowS.putCountedS _ _).mono (by omega)
  | with_reducible refine GrowS.bind1 (GrowS.readS _) fun _ ↦ ?_
  | with_reducible refine GrowS.bind1 (GrowS.bumpS _) fun _ ↦ ?_
  | with_reducible refine GrowS.bind1 (GrowS.putCountedS _ _) fun _ ↦ ?_
  | with_reducible refine GrowS.bindLift fun _ _ ↦ ?_
  | with_reducible refine GrowS.bind0 (by grow0) fun _ ↦ ?_
  | with_reducible exact (show GrowS 0 _ by grow0).mono (Nat.zero_le _))

/-- Close a goal `GrowS j x` by `x`'s structure: its reads, bumps and counted puts at most `j`. -/
local macro "grow" : tactic => `(tactic| repeat' grow_step)

theorem runArithS_grow (isXor : Bool) (r : Run) (a b c : Nat) :
    GrowS 3 (runArithS isXor r a b c : MachineM (SegMem GPow) Run) := by
  unfold runArithS; grow

/-- `KECCAK`'s reads, per cell: one bump per time a cell is read. -/
theorem keccakReadsS_growL : ∀ cs : List Nat,
    GrowSL cs (keccakReadsS cs : MachineM (SegMem GPow) (List (K × K)))
  | [] => GrowSL.of_growS0 (GrowS.pure _)
  | c :: cs => by
    unfold keccakReadsS
    refine GrowSL.bind (l := [c]) (l' := cs) (GrowSL.readS _) fun _ ↦ ?_
    dsimp only
    split
    · exact GrowSL.throw _
    · exact GrowSL.bind_pure (keccakReadsS_growL cs) _

/-- `KECCAK`'s writes, per cell: one counted put on each of the consecutive cells written. -/
theorem keccakWriteS_growL (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    GrowSL ((List.range flags.written).map (base + ·))
      (keccakWriteS base flags output : MachineM (SegMem GPow) Unit) := by
  unfold keccakWriteS
  split
  · refine GrowSL.bindLift fun outs houts ↦ ?_
    have ho : outs = (List.range flags.written).map (base + ·) :=
      except_mapM_map (fun _ _ hb ↦ cellAt_ok' hb) houts
    refine GrowSL.bind0 (GrowS.mapM0 (fun _ ↦ GrowS.getS _) _) fun _ ↦ ?_
    rw [← ho]
    refine GrowSL.mono (GrowSL.forM Prod.fst (fun x ↦ ?_) _) (map_fst_zip_sublist _ _)
    obtain ⟨a, w0, w1⟩ := x
    exact GrowSL.putCountedS _ _
  · refine GrowSL.forM (fun j ↦ base + j) (fun j ↦ GrowSL.bindLift fun c hc ↦ ?_) _
    obtain rfl := cellAt_ok' hc
    exact GrowSL.putCountedS _ _

/-- **An op raises each count at most `cellBumps` times**: `KECCAK` each cell once per run it
reads and once written (`keccakReads_count_le`, `range_shift_count_le`), the others three. -/
theorem runOpS_grow (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    GrowS cellBumps (runOpS plan ks r op : MachineM (SegMem GPow) (Run × Array KeccakState)) := by
  have h3 := three_le_cellBumps
  cases op <;> dsimp only [runOpS]
  case xor a b c => exact (GrowS.bind_pure (runArithS_grow true r a b c) _).mono h3
  case mul a b c => exact (GrowS.bind_pure (runArithS_grow false r a b c) _).mono h3
  case set o k => refine GrowS.mono (i := 1) ?_ (by omega); grow
  case deref o1 o2 o3 mode => refine GrowS.mono (i := 3) ?_ h3; grow
  case jump oc od of => refine GrowS.mono (i := 3) ?_ h3; grow
  case keccak mo tail b8 cap out x flags =>
    refine GrowSL.toGrowS
      (l := ((List.range 17).map fun c ↦
          let (o, s) := cellParts (keccakOffsets mo tail b8 cap out x) c; r.fp + o + s) ++
        (List.range flags.written).map fun j ↦ r.fp + out + j) ?_ fun k ↦ ?_
    · refine GrowSL.bindLift fun cells hcells ↦ ?_
      obtain rfl := keccakCellsOf_ok hcells
      refine GrowSL.bind (keccakReadsS_growL _) fun _ ↦ ?_
      split
      · refine GrowSL.bindLift fun base hb ↦ ?_
        obtain rfl := cellAt_ok' hb
        refine GrowSL.of_append_nil (GrowSL.bind (keccakWriteS_growL _ _ _) fun _ ↦ ?_)
        exact GrowSL.of_growS0 (GrowS.bind0 (GrowS.rowS _) fun _ ↦ GrowS.pure _)
      · exact GrowSL.throw _
    · rw [List.count_append]
      exact (Nat.add_le_add (keccakReads_count_le r.fp (keccakOffsets mo tail b8 cap out x) k)
        (range_shift_count_le (r.fp + out) flags.written k)).trans keccak_le_cellBumps

end Hints

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.runOpS_grow

/-! ## The room the loop keeps -/

/-- **Room for `j` more bumps from room for `j + i` and `i` bumps.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CountsFit.of_grow {i j : Nat} {s s' : SegMem GPow}
    (h : CountsFit (j + i) s)
    (hg : Grow i s s') : CountsFit j s' := fun k ↦ by
  have h1 := h k
  have h2 := hg k
  rw [ProverAsm.Model.Segments.SegMem.slot_fst] at h1 ⊢
  omega

theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CountsFit.of_grow0 {j : Nat} {s s' : SegMem GPow}
    (h : CountsFit j s) (hg : Grow 0 s s') : CountsFit j s' :=
  CountsFit.of_grow (i := 0) h hg

theorem _root_.ProverX64V3Clmul.Execute.SegWalk.CountsFit.mono {i j : Nat} {s : SegMem GPow}
    (h : CountsFit j s) (hij : i ≤ j) : CountsFit i s := fun k ↦ by have := h k; omega

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
