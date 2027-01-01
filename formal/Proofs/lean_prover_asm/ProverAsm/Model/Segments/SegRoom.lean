module

public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.RowsPc
public import ProverAsm.Model.Segments.ListCount
import ProverAsm.Heavy

/-!
# Room for what one step adds to a segment's lists

- `RoomIn s r`: the segment `s` has room for `r` more fixups, pending counts and links of each cell.
- `Uses j s t`: from `s` to `t` there are at most `j` more fixups and pending counts, and links of each cell. Each operation of a segment has one, and `RoomIn.uses` takes it off
  the room. A hint adds none (`RoomIn.hint`).
- `WalkRoom plan x`: each state that a walk from `x` reaches, and goes on from below the step limit, has room for its step, and its lanes are at most `MAX_STEPS`.
  `WalkRoom.next` passes it along a step, so a loop can carry it; `walkRoom_init`: each segment's walk has it from its start, by the step limit alone.

The list of events has no bound here: a program's hints may look at any number of cells. That its growth is valid follows from its live block.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan Run RHint Mem GPowTable Machine MachineM maxCells maxSteps runHintS runHintS_pres walkStepM_pres)

@[expose] public section

/-- **Room for `r` more fixups and pending counts, and links of each cell.** -/
structure RoomIn {T : Type} (s : SegMem T) (r : Nat) : Prop where
  /-- Each link is a cell of the segment. -/
  back : s.LB
  used : s.seg.used ≤ maxCells
  counts : s.seg.fixups.size + s.seg.pending.size + r ≤ 2 ^ 40
  links : ∀ k, (s.seg.links k).length + r ≤ 2 ^ 40

/-- **What a part of a step adds**: at most `j` fixups and pending counts, and `j` links of each cell. -/
structure Uses {T : Type} (j : Nat) (s t : SegMem T) : Prop where
  step : SegMem.Step s t
  counts : t.counted ≤ s.counted + j
  links : ∀ c, (t.seg.links c).length ≤ (s.seg.links c).length + j
  used : s.seg.used ≤ maxCells → t.seg.used ≤ maxCells

/-- **The room along a segment's walk** from `x`: where it goes on below the step limit, the state has room for its step, and at most `MAX_STEPS` lanes. -/
def WalkRoom {T : Type} [GPowTable T] [SharedGPowTable T] (plan : Plan) (x : WalkState T × SegOut) : Prop :=
  ∀ t, Reaches (segInterp (T := T) plan) x t → (segInterp (T := T) plan).head t = .ok false → t.2.1.steps < maxSteps →
    RoomIn (toSegMem t) 64 ∧ t.2.2.2.size ≤ maxSteps

end

public section

variable {T : Type} {s t u : SegMem T} {r j : Nat}

theorem RoomIn.mono {r' : Nat} (h : RoomIn s r) (hr : r' ≤ r) : RoomIn s r' :=
  ⟨h.back, h.used, (Nat.add_le_add_left hr _).trans h.counts, fun k ↦ (Nat.add_le_add_left hr _).trans (h.links k)⟩

/-- **A part of a step uses its room.** -/
theorem RoomIn.uses (h : RoomIn s (r + j)) (hu : Uses j s t) : RoomIn t r := by
  refine ⟨(hu.step h.back).2, hu.used h.used, ?_, fun c ↦ ?_⟩
  · have h1 := h.counts
    have h2 : t.seg.fixups.size + t.seg.pending.size ≤ s.seg.fixups.size + s.seg.pending.size + j := hu.counts
    omega
  · have h1 := h.links c
    have h2 := hu.links c
    omega

namespace Uses

theorem trans {j' : Nat} (h : Uses j s t) (h' : Uses j' t u) : Uses (j + j') s u :=
  ⟨h.step.trans h'.step, by have := h.counts; have := h'.counts; omega, fun c ↦ by have := h.links c; have := h'.links c; omega,
    fun hs ↦ h'.used (h.used hs)⟩

theorem mono {j' : Nat} (h : Uses j s t) (hj : j ≤ j') : Uses j' s t :=
  ⟨h.step, h.counts.trans (Nat.add_le_add_left hj _), fun c ↦ (h.links c).trans (Nat.add_le_add_left hj _), h.used⟩

theorem refl (s : SegMem T) : Uses 0 s s := ⟨.refl s, Nat.le_refl _, fun _ ↦ Nat.le_refl _, id⟩

theorem abandon (s : SegMem T) : Uses 0 s s.abandon :=
  ⟨.of_keep (SegMem.keep_abandon s) fun _ _ ↦ id, Nat.le_refl _, fun _ ↦ Nat.le_refl _, id⟩

/-- `ensure` of a cell below `MAX_CELLS`. -/
theorem ensure (s : SegMem T) {c : Nat} (hc : c < maxCells) : Uses 0 s (s.ensure c) :=
  ⟨SegMem.step_ensure s c, Nat.le_refl _, fun _ ↦ Nat.le_refl _, fun h ↦ Nat.max_le.mpr ⟨h, hc⟩⟩

theorem slot (s : SegMem T) (c : Nat) : Uses 0 s (s.slot c).2 :=
  ⟨SegMem.step_slot s c, Nat.le_of_eq (SegMem.counted_slot s c), (SegMem.Le.slot s c).links, fun h ↦ (SegMem.slot_seg_used s c).trans_le h⟩

/-- **A look at a cell**: an event at most, no count and no link. -/
theorem observe (s : SegMem T) (c : Nat) : Uses 0 s (s.observe c).2 :=
  ⟨SegMem.step_observe s c, Nat.le_of_eq (SegMem.counted_observe s c), (SegMem.Le.observe s c).links,
    fun h ↦ (SegMem.observe_seg_used s c).trans_le h⟩

/-- A store to a cell below the segment's `used`, as in `spread`. -/
theorem store (s : SegMem T) {c : Nat} (hc : c < s.seg.used) (v : E) : Uses 0 s (s.store c v).2 :=
  ⟨.of_keep (SegMem.keep_store s c v hc) (SegMem.store_links_sub s c v), Nat.le_of_eq (SegMem.counted_store s c v), (SegMem.Le.store s c v).links,
    fun h ↦ (SegMem.store_seg_used s c v).trans_le h⟩

/-- **`put` up to its store event**, for a cell that was not written: the machine before `spread`. -/
theorem stored (s : SegMem T) {c : Nat} (hc : c < maxCells) (v : E) (hw : ((s.ensure c).slot c).1.state ≠ .written) :
    Uses 0 s (let x := (s.ensure c).slot c
      let t := x.2.setSlot c { x.1 with word := v, state := .written }
      if s.own c then t else t.event (.put c v)) := by
  have h : Uses 0 s ((s.ensure c).store c v).2 := (ensure s hc).trans (store (s.ensure c) (Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_max_right _ _)) v)
  rw [SegMem.slot_fst] at hw
  have hb : (((s.ensure c).view c).state != .written) = true := by
    cases hs : ((s.ensure c).view c).state with
    | written => exact absurd hs hw
    | _ => rfl
  have ho : (s.ensure c).own c = s.own c := rfl
  rw [SegMem.store_eq, ite_eq_right fun h ↦ hw h.1] at h
  dsimp only at h ⊢
  rw [ho, hb, Bool.and_true] at h
  rw [SegMem.slot_fst]
  cases hs : s.own c with
  | false => rw [hs] at h; exact h
  | true => rw [hs] at h; exact h

/-- **A write to a cell below `MAX_CELLS`**: no count and no link. -/
theorem put (s : SegMem T) {c : Nat} (hc : c < maxCells) (v : E) : Uses 0 s (s.put c v) :=
  ⟨SegMem.step_put s c v, Nat.le_of_eq (SegMem.counted_put s c v), (SegMem.Le.put s c v).links,
    fun h ↦ (SegMem.put_seg_used s c v).trans_le (Nat.max_le.mpr ⟨h, hc⟩)⟩

/-- **An access count**: one fixup or pending count. -/
theorem bump (s : SegMem T) {c : Nat} (hc : c < maxCells) : Uses 1 s (s.bump c).2 :=
  ⟨SegMem.step_bump s c, SegMem.counted_bump s c, fun k ↦ Nat.le_succ_of_le ((SegMem.Le.bump s c).links k),
    fun h ↦ (SegMem.bump_seg_used s c).trans_le (Nat.max_le.mpr ⟨h, hc⟩)⟩

theorem read (s : SegMem T) {c : Nat} (hc : c < maxCells) : Uses 1 s (s.read c).2.2 :=
  ⟨SegMem.step_read s c, SegMem.counted_read s c, fun k ↦ Nat.le_succ_of_le ((SegMem.Le.read s c).links k),
    fun h ↦ (SegMem.read_seg_used s c).trans_le (Nat.max_le.mpr ⟨h, hc⟩)⟩

/-- **A `deref_cell`**: two links of a cell. -/
theorem derefCell (s : SegMem T) {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) : Uses 2 s (s.derefCell a b) :=
  ⟨SegMem.step_derefCell s a b, (Nat.le_of_eq (SegMem.counted_derefCell s a b)).trans (Nat.le_add_right _ _),
    (SegMem.Le.derefCell s a b).links, fun h ↦ (SegMem.derefCell_seg_used s a b).trans (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h, ha⟩, hb⟩)⟩

end Uses

variable [GPowTable T] [SharedGPowTable T]

/-- **A hint keeps the room.** -/
theorem RoomIn.hint {r₀ r₁ : Run} {hd : RHint} {sid : Nat} (h : RoomIn s r) (hx : (runHintS r₀ hd sid : MachineM (SegMem T) Run) s = .ok (r₁, t)) :
    RoomIn t r := by
  have h1 : t.counted ≤ s.counted := SegMem.counted_costs.runHintS r₀ hd sid s r₁ t hx
  have h2 : SegMem.Le 0 0 s t := by
    have e : @runHintS (SegMem T) inferInstance r₀ hd sid = @runHintS (SegMem T) (Machine.noDeref inferInstance) r₀ hd sid := by cases hd <;> rfl
    rw [e] at hx
    exact @runHintS_pres (SegMem T) (Machine.noDeref inferInstance) _ (SegMem.le_keepsOff s 0 0) r₀ hd sid s r₁ t (.of_eq rfl rfl) hx
  have h3 := (runHintS_pres (SegMem.keep_preserves s) r₀ hd sid s r₁ t ⟨.refl s, h.back⟩ hx).2
  exact ⟨h3, (CellsSmall.runHintS_keep r₀ hd sid s r₁ t h.used hx).1, (Nat.add_le_add_right h1 r).trans h.counts, fun c ↦ (Nat.add_le_add_right (h2.links c) r).trans (h.links c)⟩

/-- The room at the walk's own state. -/
theorem WalkRoom.here {plan : Plan} {x : WalkState T × SegOut} (h : WalkRoom plan x) (hh : (segInterp (T := T) plan).head x = .ok false)
    (hs : x.2.1.steps < maxSteps) : RoomIn (toSegMem x) 64 ∧ x.2.2.2.size ≤ maxSteps := h x (.refl x) hh hs

/-- **The room passes along a step of the walk.** -/
theorem WalkRoom.next {plan : Plan} {x y : WalkState T × SegOut} (h : WalkRoom plan x) (hh : (segInterp (T := T) plan).head x = .ok false)
    (hs : (segInterp (T := T) plan).step x = .ok y) : WalkRoom plan y := fun t ht ↦ h t (.step hh hs ht)

/-- Each link of a state of a segment's walk is a cell of the segment, and the segment uses `MAX_CELLS` cells at most. -/
private theorem small_reaches {plan : Plan} {s0 : SegMem T} {x t : WalkState T × SegOut} (h : Reaches (segInterp (T := T) plan) x t)
    (hx : (s0.Keep (toSegMem x) ∧ (toSegMem x).LB) ∧ (toSegMem x).seg.used ≤ maxCells) : (toSegMem t).LB ∧ (toSegMem t).seg.used ≤ maxCells := by
  induction h with
  | refl => exact ⟨hx.1.2, hx.2⟩
  | @step x z t hh hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    have h1 := walkStepM_pres (SegMem.keep_preserves s0) hx.1 hw
    have h2 : y'.seg.used ≤ maxCells := CellsSmall.walkStepM_small (M := SegMem T) hx.2 hw
    exact ih (hz ▸ ⟨h1, h2⟩)

/-- **The room of a segment's walk from its start**: at most thirty counts and links a step. -/
theorem walkRoom_init (plan : Plan) (si : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) : WalkRoom plan (segInit si p bs c) := fun t ht _ hs ↦ by
  obtain ⟨h1, h2⟩ := segLists ht
  obtain ⟨h4, h5⟩ := small_reaches ht ⟨⟨.refl _, segInit_LB si bs c⟩, Nat.zero_le _⟩
  have h3 : 30 * maxSteps + 64 ≤ 2 ^ 40 := by decide
  refine ⟨⟨h4, h5, ?_, fun k ↦ ?_⟩, (segLanes ht).trans (Nat.le_of_lt hs)⟩
  · change t.2.2.1.fixups.size + t.2.2.1.pending.size + 64 ≤ _
    omega
  · change (t.2.2.1.links k).length + 64 ≤ _
    have := h1 k
    omega

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.RoomIn.uses
#guard_axioms ProverAsm.Model.Segments.RoomIn.hint
#guard_axioms ProverAsm.Model.Segments.Uses.stored
#guard_axioms ProverAsm.Model.Segments.Uses.derefCell
#guard_axioms ProverAsm.Model.Segments.WalkRoom.next
#guard_axioms ProverAsm.Model.Segments.walkRoom_init
