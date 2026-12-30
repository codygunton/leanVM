module

public import ProverAsm.Model.Segments.ReadCost
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.RowsPc
import ProverAsm.Heavy

/-!
# How many events a segment records

A segment's list of events holds, in each state that its walk reaches:

- store events: at most one for each cell, as a store records one only when the cell was not written before (`SegMem.Once`), and the cells are below `MAX_CELLS`;
- the others (`SegMem.noted`): a `link` event for a `deref_cell`, an `unwritten` event for a look at another's unwritten cell. A step makes no more of them than its
  hints look at cells, and five (`Costs`).

`Fits s n`: the state `s` has room for `n` more events that are no store: then the list has at most `2 ^ 57` events in all. `segFits`: each state at the loop's head has
room for its step, if no pc's hints look at more than `2 ^ 30 - 8` cells. `Fits.step` and `Fits.hint` carry it through a step's operations, and `Fits.size_lt` gives
fewer than `2 ^ 57` events where one more is to come.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run RHint Mem Cell CellState GPowTable Machine MachineM Preserves Costs maxCells maxSteps runHintS walkStepM walkStepM_steps
  walkStepM_pres walkHead_pc_le runHintS_pres)

@[expose] public section

/-- The cell of a store event. -/
def Event.stored : Event → Option Nat
  | .put c _ => some c
  | _ => none

namespace SegMem

variable {T : Type}

/-- The cells of the store events, in order. -/
def stored (s : SegMem T) : List Nat := s.seg.events.toList.filterMap Event.stored

/-- **The number of events that are no store.** -/
def noted (s : SegMem T) : Nat := s.seg.events.toList.countP fun e ↦ e.stored.isNone

/-- **Each cell has one store event at most**, and it is written. -/
structure Once (s : SegMem T) : Prop where
  nodup : s.stored.Nodup
  written : ∀ c ∈ s.stored, (s.view c).state = .written

/-- From `s` to `t`, at most `n` events more that are no store, and still one store event at most for a cell. -/
structure Adv (n : Nat) (s t : SegMem T) : Prop where
  noted : t.noted ≤ s.noted + n
  once : s.Once → t.Once

end SegMem

end

public section

namespace SegMem

variable {T : Type}

/-- The list's length by kinds. -/
theorem size_events (s : SegMem T) : s.seg.events.size = s.stored.length + s.noted := by
  have h : ∀ l : List Event, l.length = (l.filterMap Event.stored).length + l.countP fun e ↦ e.stored.isNone := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => cases e <;> simp [List.filterMap_cons, Event.stored, ih] <;> omega
  exact h s.seg.events.toList

theorem Once.of_empty {s : SegMem T} (h : s.seg.events = #[]) : s.Once := by
  have e : s.stored = [] := by unfold stored; rw [h]; rfl
  exact ⟨by rw [e]; exact List.nodup_nil, fun c hc ↦ by rw [e] at hc; cases hc⟩

namespace Adv

variable {s t u : SegMem T} {n k : Nat}

theorem trans (h : Adv n s t) (h' : Adv k t u) : Adv (n + k) s u :=
  ⟨by have h1 := h.noted; have h2 := h'.noted; omega, fun ho ↦ h'.once (h.once ho)⟩

theorem mono (h : Adv n s t) (hn : n ≤ k) : Adv k s t := ⟨h.noted.trans (Nat.add_le_add_left hn _), h.once⟩

/-- No event, and a written cell stays written. -/
theorem of_same (he : t.seg.events = s.seg.events) (hv : ∀ c, (s.view c).state = .written → (t.view c).state = .written) : Adv 0 s t := by
  have h1 : t.stored = s.stored := by unfold stored; rw [he]
  have h2 : t.noted = s.noted := by unfold SegMem.noted; rw [he]
  exact ⟨by rw [h2]; exact Nat.le_refl _, fun ho ↦ ⟨by rw [h1]; exact ho.nodup, fun c hc ↦ hv c (ho.written c (h1 ▸ hc))⟩⟩

theorem refl (s : SegMem T) : Adv 0 s s := of_same rfl fun _ ↦ id

/-- An event that is no store. -/
theorem event (s : SegMem T) {e : Event} (he : e.stored = none) : Adv 1 s (s.event e) := by
  have h0 : (s.event e).seg.events.toList = s.seg.events.toList ++ [e] := Array.toList_push
  have h1 : (s.event e).stored = s.stored := by
    unfold stored
    rw [h0, List.filterMap_append, List.filterMap_cons, he, List.filterMap_nil, List.append_nil]
  have h2 : (s.event e).noted = s.noted + 1 := by
    unfold SegMem.noted
    rw [h0, List.countP_append, List.countP_singleton, he]
    rfl
  exact ⟨by rw [h2], fun ho ↦ ⟨by rw [h1]; exact ho.nodup, fun c hc ↦ ho.written c (h1 ▸ hc)⟩⟩

/-- **A store event for a cell that was not written and now is.** -/
theorem putEvent {c : Nat} (v : E) (he : t.seg.events = s.seg.events) (hv : ∀ c, (s.view c).state = .written → (t.view c).state = .written)
    (hc : (s.view c).state ≠ .written) (hc' : (t.view c).state = .written) : Adv 0 s (t.event (.put c v)) := by
  have h0 : (t.event (.put c v)).seg.events.toList = s.seg.events.toList ++ [.put c v] := by rw [← he]; exact Array.toList_push
  have h1 : (t.event (.put c v)).stored = s.stored ++ [c] := by unfold stored; rw [h0, List.filterMap_append]; rfl
  have h2 : (t.event (.put c v)).noted = s.noted := by unfold SegMem.noted; rw [h0, List.countP_append]; rfl
  refine ⟨by rw [h2]; exact Nat.le_refl _, fun ho ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · rw [h1]
    exact List.nodup_append.mpr ⟨ho.nodup, List.nodup_singleton _, fun a ha b hb e ↦ by
      rw [List.mem_singleton] at hb
      subst hb e
      exact hc (ho.written _ ha)⟩
  · rw [h1] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hv x (ho.written x hx)
    · rw [List.mem_singleton] at hx
      subst hx
      exact hc'

theorem abandon (s : SegMem T) : Adv 0 s s.abandon := of_same rfl fun _ ↦ id

theorem ensure (s : SegMem T) (c : Nat) : Adv 0 s (s.ensure c) := of_same rfl fun _ ↦ id

theorem slot (s : SegMem T) (c : Nat) : Adv 0 s (s.slot c).2 := of_same (slot_events s c) fun x h ↦ by rw [slot_view]; exact h

/-- A write through `slot`'s reference that leaves a written cell written. -/
theorem setSlot (s : SegMem T) (c : Nat) (x : Cell) (he : s.own c = true ∨ (s.seg.overlay c).isSome)
    (hx : (s.view c).state = .written → x.state = .written) : Adv 0 s (s.setSlot c x) :=
  of_same (setSlot_rest s c x).2.2.2.1 fun i h ↦ by
    rw [setSlot_view x he]
    unfold setAt
    split
    · subst_vars; exact hx h
    · exact h

/-- **A look records one event at most.** -/
theorem observe (s : SegMem T) (c : Nat) : Adv 1 s (s.observe c).2 := by
  have h := slot s c
  unfold SegMem.observe
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  split
  · exact h.mono (Nat.zero_le _)
  · exact h.mono (Nat.zero_le _)
  · exact (h.trans (abandon s1)).mono (Nat.zero_le _)
  · split
    · exact (h.trans (abandon s1)).mono (Nat.zero_le _)
    · exact h.trans (event s1 rfl)
  · exact h.trans (event s1 rfl)

/-- **A store records an event only for a cell that was not written.** -/
theorem store (s : SegMem T) (c : Nat) (v : E) : Adv 0 s (s.store c v).2 := by
  have h1 := slot s c
  rw [store_eq]
  split
  · exact h1.trans (abandon _)
  · dsimp only
    have he := slot_entered s c
    have hv : ((s.slot c).2.setSlot c { s.view c with word := v, state := .written }).view = setAt s.view c { s.view c with word := v, state := .written } := by
      rw [setSlot_view _ he, slot_view]
    split
    · rename_i hne
      have hw : (s.view c).state ≠ .written := by
        intro h
        rw [h, Bool.and_eq_true] at hne
        exact absurd hne.2 (by decide)
      refine putEvent v ((setSlot_rest _ c _).2.2.2.1.trans (slot_events s c)) (fun i hi ↦ ?_) hw ?_
      · rw [hv]
        unfold setAt
        split
        · rfl
        · exact hi
      · rw [hv]
        unfold setAt
        rw [ite_eq_left rfl]
    · exact h1.trans (setSlot _ c _ he fun _ ↦ rfl)

theorem spreadTo (v : E) : ∀ (ps todo : List Nat) (s : SegMem T), Adv 0 s (SegMem.spreadTo v ps (todo, s)).2
  | [], _, s => refl s
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    exact (store s p v).trans (spreadTo v ps _ _)

theorem spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T), Adv 0 s (SegMem.spreadLoop v n todo s)
  | 0, _, s => refl s
  | _ + 1, [], s => refl s
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    have h0 : Adv 0 s (s.clearLinks c) := of_same rfl fun _ ↦ id
    exact h0.trans ((spreadTo v _ _ _).trans (spreadLoop v n _ _))

theorem put (s : SegMem T) (c : Nat) (v : E) : Adv 0 s (s.put c v) := by
  unfold SegMem.put
  have h : Adv 0 s ((s.ensure c).store c v).2 := (ensure s c).trans (store (s.ensure c) c v)
  revert h
  dsimp only
  rcases (s.ensure c).store c v with ⟨b, s1⟩
  intro h
  dsimp only at h ⊢
  split
  · exact h.trans (spreadLoop v _ _ _)
  · exact h

theorem bump (s : SegMem T) (c : Nat) : Adv 0 s (s.bump c).2 := by
  unfold SegMem.bump
  dsimp only
  have h1 := (ensure s c).trans (slot (s.ensure c) c)
  have he := slot_entered (s.ensure c) c
  have hf := slot_fst (s.ensure c) c
  have hv := slot_view (s.ensure c) c
  generalize (s.ensure c).slot c = pp at he hf h1 hv
  obtain ⟨x, s1⟩ := pp
  dsimp only at he hf h1 hv ⊢
  have hx : x = s1.view c := by rw [hv, hf]
  have h2 := h1.trans (setSlot s1 c { x with count := x.count + 1 } he fun hw ↦ by rw [← hx] at hw; exact hw)
  refine h2.trans (n := 0) (k := 0) ?_
  split <;> exact of_same rfl fun _ ↦ id

theorem read (s : SegMem T) (c : Nat) : Adv 0 s (s.read c).2.2 := by
  unfold SegMem.read
  dsimp only
  have h1 := (ensure s c).trans (slot (s.ensure c) c)
  generalize (s.ensure c).slot c = pp at h1
  obtain ⟨x, s1⟩ := pp
  dsimp only at h1 ⊢
  have h2 : Adv 0 s (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact h1.trans (abandon _)
    · exact h1
  exact h2.trans (bump _ c)

theorem linkTo (s : SegMem T) (x y : Nat) : Adv 0 s (s.linkTo x y) := by
  unfold SegMem.linkTo
  dsimp only
  have h1 := (ensure s x).trans (slot (s.ensure x) x)
  have he := slot_entered (s.ensure x) x
  have hf := slot_fst (s.ensure x) x
  have hv := slot_view (s.ensure x) x
  generalize (s.ensure x).slot x = pp at he hf h1 hv
  obtain ⟨cx, s1⟩ := pp
  dsimp only at he hf h1 hv ⊢
  have hx : cx = s1.view x := by rw [hv, hf]
  have h2 : Adv 0 s1 (if cx.state = .unwritten then s1.setSlot x { cx with state := .linked } else s1) := by
    split
    · rename_i hun
      exact setSlot s1 x _ he fun hw ↦ by rw [← hx, hun] at hw; cases hw
    · exact refl _
  refine (h1.trans h2).trans (n := 0) (k := 0) ?_
  exact of_same rfl fun _ ↦ id

/-- **A `deref_cell` records one event at most that is no store.** -/
theorem derefCell (s : SegMem T) (a b : Nat) : Adv 1 s (s.derefCell a b) := by
  rw [SegMem.derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0 : Adv 1 s s0 := by
    rw [← hs0]
    split
    · exact event s rfl
    · exact (refl s).mono (Nat.zero_le _)
  have h1 : Adv 1 s ((s0.slot a).2.slot b).2 := (h0.trans (slot s0 a)).trans (slot _ b)
  beta_reduce
  split
  · exact h1.trans (put _ _ _)
  · split
    · exact h1.trans (put _ _ _)
    · exact h1.trans ((linkTo _ a b).trans (linkTo _ b a))

variable [GPowTable T] [SharedGPowTable T]

theorem written (s : SegMem T) (c : Nat) : Adv 1 s (Machine.written s c).2 := by
  show Adv 1 s (match s.observe c with | (x, u) => (x.state == CellState.written, u)).2
  have h := observe s c
  revert h
  rcases s.observe c with ⟨x, u⟩
  exact id

theorem get (s : SegMem T) (c : Nat) : Adv 1 s (Machine.get s c).2 := by
  show Adv 1 s (match s.observe c with | (x, u) => (x.word, u)).2
  have h := observe s c
  revert h
  rcases s.observe c with ⟨x, u⟩
  exact id

theorem gNote (s : SegMem T) (k : Nat) : Adv 0 s (s.gNote k) := by
  unfold SegMem.gNote; split
  · exact of_same rfl fun _ ↦ id
  · exact abandon s

omit [GPowTable T] in
theorem gGrow (s : SegMem T) (k : Nat) : Adv 0 s (s.gGrow k) := by
  unfold SegMem.gGrow; split
  · exact refl s
  · exact abandon s

theorem gPow (s : SegMem T) (k : Nat) : Adv 0 s (s.gPow k).2 := by
  unfold SegMem.gPow; split
  · exact refl s
  · exact abandon s

omit [GPowTable T] in
theorem gLogBelow (s : SegMem T) (x : K) (b : Nat) : Adv 0 s (s.gLogBelow x b).2 := by
  unfold SegMem.gLogBelow; split
  · exact refl s
  · split
    · exact refl s
    · exact of_same rfl fun _ ↦ id

end Adv

variable [GPowTable T] [SharedGPowTable T]

/-- **Only a look and a `deref_cell` record an event that is no store**, one at most. -/
theorem noted_costs : Costs (M := SegMem T) noted where
  ensure s c := (Adv.ensure s c).noted
  written s c := (Adv.written s c).noted
  get s c := (Adv.get s c).noted
  read s c := (Adv.read s c).noted
  put s c v _ h := by cases h; exact (Adv.put s c v).noted
  bump s c := (Adv.bump s c).noted
  derefCell s a b _ h := by cases h; exact (Adv.derefCell s a b).noted
  row _ _ := Nat.le_refl _
  gNote s k := (Adv.gNote s k).noted
  gGrow s k := (Adv.gGrow s k).noted
  gPow s k := (Adv.gPow s k).noted
  gLogBelow s x b := (Adv.gLogBelow s x b).noted

/-- **Every operation keeps one store event at most for a cell.** -/
theorem once_preserves : Preserves (M := SegMem T) Once where
  ensure s c := (Adv.ensure s c).once
  written s c := (Adv.written s c).once
  get s c := (Adv.get s c).once
  read s c := (Adv.read s c).once
  put s c v _ ho h := by cases h; exact (Adv.put s c v).once ho
  bump s c := (Adv.bump s c).once
  derefCell s a b _ ho h := by cases h; exact (Adv.derefCell s a b).once ho
  row s t := (Adv.of_same (s := s) (t := s.row t) rfl fun _ ↦ id).once
  gNote s k := (Adv.gNote s k).once
  gGrow s k := (Adv.gGrow s k).once
  gPow s k := (Adv.gPow s k).once
  gLogBelow s x b := (Adv.gLogBelow s x b).once

end SegMem

end

@[expose] public section

/-- **Room for `n` more events that are no store**: with them, and one store event for each cell, the list has at most `2 ^ 57`. -/
structure Fits {T : Type} (s : SegMem T) (n : Nat) : Prop where
  once : s.Once
  /-- The segment's own walk brought it here, from a list without events. -/
  kept : ∃ s0 : SegMem T, s0.seg.events = #[] ∧ s0.Keep s
  links : s.LB
  used : s.seg.used ≤ maxCells
  room : s.noted + n + maxCells ≤ 2 ^ 57

end

public section

variable {T : Type}

namespace Fits

variable {s t : SegMem T} {n k : Nat}

/-- **The store events are at most `MAX_CELLS`**: one for a cell, each below it. -/
theorem stored_le (h : Fits s n) : s.stored.length ≤ maxCells := by
  obtain ⟨s0, h0, hk⟩ := h.kept
  obtain ⟨X, hX, hP⟩ := hk.events
  rw [h0, Array.toList_empty, List.nil_append] at hX
  have hlt : ∀ c ∈ s.stored, c ∈ List.range maxCells := fun c hc ↦ by
    obtain ⟨e, he, hs⟩ := List.mem_filterMap.mp hc
    cases e with
    | put c' v =>
      cases hs
      exact List.mem_range.mpr (Nat.lt_of_lt_of_le (hP.1 c v (hX ▸ he)).1 h.used)
    | link => cases hs
    | unwritten => cases hs
  have h1 := (List.subperm_of_subset h.once.nodup hlt).length_le
  rwa [List.length_range] at h1

/-- **Fewer than `2 ^ 57` events, where one more is to come.** -/
theorem size_lt (h : Fits s (n + 1)) : s.seg.events.size < 2 ^ 57 := by
  have h1 := h.stored_le
  have h2 := s.size_events
  have h3 := h.room
  omega

/-- **An operation of the segment uses the room that it needs.** -/
theorem step (h : Fits s (n + k)) (ha : SegMem.Adv k s t) (hs : SegMem.Step s t) (hu : t.seg.used ≤ maxCells) : Fits t n := by
  obtain ⟨s0, h0, hk⟩ := h.kept
  obtain ⟨h1, h2⟩ := hs h.links
  exact ⟨ha.once h.once, ⟨s0, h0, hk.trans h1⟩, h2, hu, by have := h.room; have := ha.noted; omega⟩

theorem mono (h : Fits s n) (hk : k ≤ n) : Fits s k :=
  ⟨h.once, h.kept, h.links, h.used, by have := h.room; omega⟩

variable [GPowTable T] [SharedGPowTable T]

/-- **A hint uses the room of its looks.** -/
theorem hint {r r' : Run} {hd : RHint} {sid : Nat} (h : Fits s (n + hd.reads)) (hx : (runHintS r hd sid : MachineM (SegMem T) Run) s = .ok (r', t)) :
    Fits t n := by
  obtain ⟨s0, h0, hk⟩ := h.kept
  obtain ⟨h1, h2⟩ := runHintS_pres (SegMem.keep_preserves s0) r hd sid s r' t ⟨hk, h.links⟩ hx
  refine ⟨runHintS_pres SegMem.once_preserves r hd sid s r' t h.once hx, ⟨s0, h0, h1⟩, h2, (CellsSmall.runHintS_keep r hd sid s r' t h.used hx).1, ?_⟩
  have h3 := h.room
  have h4 := SegMem.noted_costs.runHintS r hd sid s r' t hx
  omega

end Fits

variable [GPowTable T] [SharedGPowTable T]

/-- **The step limit and the cells**: `2 ^ 27` steps of `2 ^ 30 - 3` events each, one store event for each of `2 ^ 28` cells, and one event more are `2 ^ 57` at most. -/
theorem steps_room : maxSteps * (2 ^ 30 - 8 + 5) + 1 + maxCells ≤ 2 ^ 57 := by decide

/-- What a segment's walk keeps from `s0` on, `H` bounding the looks of a pc's hints. -/
private structure Inv (H : Nat) (s0 : SegMem T) (x : WalkState T × SegOut) : Prop where
  once : (toSegMem x).Once
  keep : s0.Keep (toSegMem x) ∧ (toSegMem x).LB
  used : (toSegMem x).seg.used ≤ maxCells
  noted : (toSegMem x).noted ≤ x.2.1.steps * (H + 5)

private theorem Inv.reaches {plan : Plan} {H : Nat} {s0 : SegMem T} (hH : ∀ pc ≤ plan.prog.size - 1, plan.readsAt pc ≤ H)
    {x t : WalkState T × SegOut} (h : Reaches (segInterp (T := T) plan) x t) (hx : Inv H s0 x) : Inv H s0 t := by
  induction h with
  | refl => exact hx
  | @step x z t hh hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    have h1 := walkStepM_pres SegMem.once_preserves hx.once hw
    have h2 := walkStepM_pres (SegMem.keep_preserves s0) hx.keep hw
    have h3 : y'.seg.used ≤ maxCells := CellsSmall.walkStepM_small (M := SegMem T) hx.used hw
    have h4 := SegMem.noted_costs.walkStepM hw
    have h5 := (walkStepM_steps hw).1
    have h6 := hH _ (walkHead_pc_le hh)
    have h7 := hx.noted
    refine ih ⟨hz ▸ h1, hz ▸ h2, hz ▸ h3, ?_⟩
    rw [hz, h5, Nat.succ_mul]
    dsimp only at h4
    omega

/-- **The room at each state of a segment's walk**: where the loop goes on below the step limit, all the events of the next step fit, and one more, if the hints of no pc look at more
than `2 ^ 30 - 8` cells. -/
theorem segFits {plan : Plan} (hH : ∀ pc ≤ plan.prog.size - 1, plan.readsAt pc ≤ 2 ^ 30 - 8) {si : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {t : WalkState T × SegOut} (h : Reaches (segInterp (T := T) plan) (segInit si p bs c) t) (hd : (segInterp (T := T) plan).head t = .ok false)
    (hst : t.2.1.steps < maxSteps) : Fits (toSegMem t) (plan.readsAt t.2.1.pc + 6) := by
  have h0 : Inv (2 ^ 30 - 8) (toSegMem (segInit si p bs c)) (segInit si p bs c) :=
    ⟨.of_empty rfl, ⟨.refl _, segInit_LB si bs c⟩, Nat.zero_le _, Nat.zero_le _⟩
  have h1 := h0.reaches hH h
  refine ⟨h1.once, ⟨_, rfl, h1.keep.1⟩, h1.keep.2, h1.used, ?_⟩
  have h2 := h1.noted
  have h3 := hH _ (walkHead_pc_le hd)
  have h4 : (t.2.1.steps + 1) * (2 ^ 30 - 8 + 5) ≤ maxSteps * (2 ^ 30 - 8 + 5) := Nat.mul_le_mul_right _ hst
  have h5 := steps_room
  rw [Nat.succ_mul] at h4
  omega

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.segFits
#guard_axioms ProverAsm.Model.Segments.Fits.size_lt
#guard_axioms ProverAsm.Model.Segments.Fits.hint
