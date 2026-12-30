module

public import ProverAsm.Model.Segments.EventsFit
public import ProverAsm.Model.Segments.ListCount
import ProverAsm.Heavy

/-!
# Room for what one step adds to a segment's lists

- `RoomIn s n r`: the segment `s` has room for `n` more events that are no store (`Fits`), and for `r` more fixups, pending counts and links of each cell.
- `Uses k j s t`: from `s` to `t` there are at most `k` events more that are no store, and `j` more fixups and pending counts, and links of each cell. Each operation of a segment
  has one, and `RoomIn.uses` takes it off the room. `RoomIn.hint` does it for a whole hint: its looks at cells, no count and no link.
- `WalkRoom plan x`: each state that a walk from `x` reaches, and goes on from below the step limit, has room for its step, and its lanes are at most `MAX_STEPS`.
  `WalkRoom.next` passes it along a step, so a loop can carry it; `walkRoom_init` gives it at a segment's start.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan PlanRel Run RHint Mem GPowTable Machine MachineM maxCells maxSteps runHintS runHintS_pres)

@[expose] public section

/-- **Room for `n` more events that are no store**, and `r` more fixups and pending counts, and links of each cell. -/
structure RoomIn {T : Type} (s : SegMem T) (n r : Nat) : Prop where
  fits : Fits s n
  counts : s.seg.fixups.size + s.seg.pending.size + r ≤ 2 ^ 40
  links : ∀ k, (s.seg.links k).length + r ≤ 2 ^ 40

/-- **What a part of a step adds**: at most `k` events that are no store, `j` fixups and pending counts, and `j` links of each cell. -/
structure Uses {T : Type} (k j : Nat) (s t : SegMem T) : Prop where
  adv : SegMem.Adv k s t
  step : SegMem.Step s t
  counts : t.counted ≤ s.counted + j
  links : ∀ c, (t.seg.links c).length ≤ (s.seg.links c).length + j
  used : s.seg.used ≤ maxCells → t.seg.used ≤ maxCells

/-- **The room along a segment's walk** from `x`: where it goes on below the step limit, the state has room for its step, and at most `MAX_STEPS` lanes. -/
def WalkRoom {T : Type} [GPowTable T] [SharedGPowTable T] (plan : Plan) (x : WalkState T × SegOut) : Prop :=
  ∀ t, Reaches (segInterp (T := T) plan) x t → (segInterp (T := T) plan).head t = .ok false → t.2.1.steps < maxSteps →
    RoomIn (toSegMem t) (plan.readsAt t.2.1.pc + 6) 64 ∧ t.2.2.2.size ≤ maxSteps

end

public section

variable {T : Type} {s t u : SegMem T} {n r k j : Nat}

theorem RoomIn.mono {n' r' : Nat} (h : RoomIn s n r) (hn : n' ≤ n) (hr : r' ≤ r) : RoomIn s n' r' :=
  ⟨h.fits.mono hn, (Nat.add_le_add_left hr _).trans h.counts, fun k ↦ (Nat.add_le_add_left hr _).trans (h.links k)⟩

/-- **A part of a step uses its room.** -/
theorem RoomIn.uses (h : RoomIn s (n + k) (r + j)) (hu : Uses k j s t) : RoomIn t n r := by
  refine ⟨h.fits.step hu.adv hu.step (hu.used h.fits.used), ?_, fun c ↦ ?_⟩
  · have h1 := h.counts
    have h2 : t.seg.fixups.size + t.seg.pending.size ≤ s.seg.fixups.size + s.seg.pending.size + j := hu.counts
    omega
  · have h1 := h.links c
    have h2 := hu.links c
    omega

namespace Uses

theorem trans {k' j' : Nat} (h : Uses k j s t) (h' : Uses k' j' t u) : Uses (k + k') (j + j') s u :=
  ⟨h.adv.trans h'.adv, h.step.trans h'.step, by have := h.counts; have := h'.counts; omega, fun c ↦ by have := h.links c; have := h'.links c; omega,
    fun hs ↦ h'.used (h.used hs)⟩

theorem mono {k' j' : Nat} (h : Uses k j s t) (hk : k ≤ k') (hj : j ≤ j') : Uses k' j' s t :=
  ⟨h.adv.mono hk, h.step, h.counts.trans (Nat.add_le_add_left hj _), fun c ↦ (h.links c).trans (Nat.add_le_add_left hj _), h.used⟩

theorem refl (s : SegMem T) : Uses 0 0 s s := ⟨.refl s, .refl s, Nat.le_refl _, fun _ ↦ Nat.le_refl _, id⟩

theorem abandon (s : SegMem T) : Uses 0 0 s s.abandon :=
  ⟨.abandon s, .of_keep (SegMem.keep_abandon s) fun _ _ ↦ id, Nat.le_refl _, fun _ ↦ Nat.le_refl _, id⟩

/-- `ensure` of a cell below `MAX_CELLS`. -/
theorem ensure (s : SegMem T) {c : Nat} (hc : c < maxCells) : Uses 0 0 s (s.ensure c) :=
  ⟨.ensure s c, SegMem.step_ensure s c, Nat.le_refl _, fun _ ↦ Nat.le_refl _, fun h ↦ Nat.max_le.mpr ⟨h, hc⟩⟩

theorem slot (s : SegMem T) (c : Nat) : Uses 0 0 s (s.slot c).2 :=
  ⟨.slot s c, SegMem.step_slot s c, Nat.le_of_eq (SegMem.counted_slot s c), (SegMem.Le.slot s c).links, fun h ↦ (SegMem.slot_seg_used s c).trans_le h⟩

/-- **A look at a cell**: one event at most. -/
theorem observe (s : SegMem T) (c : Nat) : Uses 1 0 s (s.observe c).2 :=
  ⟨.observe s c, SegMem.step_observe s c, Nat.le_of_eq (SegMem.counted_observe s c), (SegMem.Le.observe s c).links,
    fun h ↦ (SegMem.observe_seg_used s c).trans_le h⟩

/-- A store to a cell below the segment's `used`, as in `spread`. -/
theorem store (s : SegMem T) {c : Nat} (hc : c < s.seg.used) (v : E) : Uses 0 0 s (s.store c v).2 :=
  ⟨.store s c v, .of_keep (SegMem.keep_store s c v hc) (SegMem.store_links_sub s c v), Nat.le_of_eq (SegMem.counted_store s c v), (SegMem.Le.store s c v).links,
    fun h ↦ (SegMem.store_seg_used s c v).trans_le h⟩

/-- **`put` up to its store event**, for a cell that was not written: the machine before `spread`. -/
theorem stored (s : SegMem T) {c : Nat} (hc : c < maxCells) (v : E) (hw : ((s.ensure c).slot c).1.state ≠ .written) :
    Uses 0 0 s (let x := (s.ensure c).slot c
      let t := x.2.setSlot c { x.1 with word := v, state := .written }
      if s.own c then t else t.event (.put c v)) := by
  have h : Uses 0 0 s ((s.ensure c).store c v).2 := (ensure s hc).trans (store (s.ensure c) (Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_max_right _ _)) v)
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

/-- **A write to a cell below `MAX_CELLS`**: no event but stores. -/
theorem put (s : SegMem T) {c : Nat} (hc : c < maxCells) (v : E) : Uses 0 0 s (s.put c v) :=
  ⟨.put s c v, SegMem.step_put s c v, Nat.le_of_eq (SegMem.counted_put s c v), (SegMem.Le.put s c v).links,
    fun h ↦ (SegMem.put_seg_used s c v).trans_le (Nat.max_le.mpr ⟨h, hc⟩)⟩

/-- **An access count**: one fixup or pending count. -/
theorem bump (s : SegMem T) {c : Nat} (hc : c < maxCells) : Uses 0 1 s (s.bump c).2 :=
  ⟨.bump s c, SegMem.step_bump s c, SegMem.counted_bump s c, fun k ↦ Nat.le_succ_of_le ((SegMem.Le.bump s c).links k),
    fun h ↦ (SegMem.bump_seg_used s c).trans_le (Nat.max_le.mpr ⟨h, hc⟩)⟩

theorem read (s : SegMem T) {c : Nat} (hc : c < maxCells) : Uses 0 1 s (s.read c).2.2 :=
  ⟨.read s c, SegMem.step_read s c, SegMem.counted_read s c, fun k ↦ Nat.le_succ_of_le ((SegMem.Le.read s c).links k),
    fun h ↦ (SegMem.read_seg_used s c).trans_le (Nat.max_le.mpr ⟨h, hc⟩)⟩

/-- **A `deref_cell`**: one event and two links of a cell. -/
theorem derefCell (s : SegMem T) {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) : Uses 1 2 s (s.derefCell a b) :=
  ⟨.derefCell s a b, SegMem.step_derefCell s a b, (Nat.le_of_eq (SegMem.counted_derefCell s a b)).trans (Nat.le_add_right _ _),
    (SegMem.Le.derefCell s a b).links, fun h ↦ (SegMem.derefCell_seg_used s a b).trans (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h, ha⟩, hb⟩)⟩

end Uses

variable [GPowTable T] [SharedGPowTable T]

/-- **A hint uses the room of its looks**, and no other. -/
theorem RoomIn.hint {r₀ r₁ : Run} {hd : RHint} {sid : Nat} (h : RoomIn s (n + hd.reads) r) (hx : (runHintS r₀ hd sid : MachineM (SegMem T) Run) s = .ok (r₁, t)) :
    RoomIn t n r := by
  have h1 : t.counted ≤ s.counted := SegMem.counted_costs.runHintS r₀ hd sid s r₁ t hx
  have h2 : SegMem.Le 0 0 s t := by
    have e : @runHintS (SegMem T) inferInstance r₀ hd sid = @runHintS (SegMem T) (Machine.noDeref inferInstance) r₀ hd sid := by cases hd <;> rfl
    rw [e] at hx
    exact @runHintS_pres (SegMem T) (Machine.noDeref inferInstance) _ (SegMem.le_keepsOff s 0 0) r₀ hd sid s r₁ t (.of_eq rfl rfl) hx
  exact ⟨h.fits.hint hx, (Nat.add_le_add_right h1 r).trans h.counts, fun c ↦ (Nat.add_le_add_right (h2.links c) r).trans (h.links c)⟩

/-- The room at the walk's own state. -/
theorem WalkRoom.here {plan : Plan} {x : WalkState T × SegOut} (h : WalkRoom plan x) (hh : (segInterp (T := T) plan).head x = .ok false)
    (hs : x.2.1.steps < maxSteps) : RoomIn (toSegMem x) (plan.readsAt x.2.1.pc + 6) 64 ∧ x.2.2.2.size ≤ maxSteps := h x (.refl x) hh hs

/-- **The room passes along a step of the walk.** -/
theorem WalkRoom.next {plan : Plan} {x y : WalkState T × SegOut} (h : WalkRoom plan x) (hh : (segInterp (T := T) plan).head x = .ok false)
    (hs : (segInterp (T := T) plan).step x = .ok y) : WalkRoom plan y := fun t ht ↦ h t (.step hh hs ht)

/-- **The room of a segment's walk from its start**, if `eventsFit` holds for the program's hints. -/
theorem walkRoom_init {names : Array String} {plan : Plan} {C : Exec.Ctx} {prog : LeanIsaProgram} {adv : Exec.Advice} (hP : PlanRel names plan C)
    (hC : Exec.Ctx.of prog adv = .ok C) (hd : (adv.hints.map (·.1)).Nodup) (hf : eventsFit adv = true) (h0 : 0 < plan.prog.size)
    (si : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) : WalkRoom plan (segInit si p bs c) := fun t ht hh hs ↦ by
  obtain ⟨h1, h2⟩ := segLists ht
  have h3 : 30 * maxSteps + 64 ≤ 2 ^ 40 := by decide
  refine ⟨⟨segFits_of hP hC hd hf h0 ht hh hs, ?_, fun k ↦ ?_⟩, (segLanes ht).trans (Nat.le_of_lt hs)⟩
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
