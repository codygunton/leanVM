module

public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.SegWalk
import ProverAsm.Heavy

/-!
# How long a cell's links get

The code keeps a cell's links in a `Vec<u32>`, whose growth panics when the new layout is too large. A step lengthens a
list by few entries only, so the step limit bounds every list.

- Only a `DEREF` between two unwritten cells links (`Machine::deref_cell`), and a step makes at most one: at most two
  entries at a cell (`walkStep_links_le`; `walkStepM_once`: a step is a run of the other operations, but for one
  `deref_cell`).
- A segment does the same on its own lists and records at most one `link` event a step (`segWalk_links`). Its merge puts
  its own cells' lists behind memory's, then replays the events: at most four entries for each step the segment took.
- `LinksBy x`: every list has at most `linkBumps` entries for each step of `x`. Memory without links has it
  (`LinksBy.of_empty`); a serial piece (`LinksBy.reaches`) and a merged dispatch (`linksBy_dispatch`) keep it.
- `LinksFit w gs`: the lists before the merge of the outputs `gs` into `w`. `LinksFit.room`: memory's list, the output's
  and what the replay adds have together fewer than `2 ^ 31` entries.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics Machine

@[expose] public section

/-! ## A step over a machine makes one `deref_cell` at most -/

variable {M : Type}

/-- The machine `I` whose `deref_cell` does nothing: a property that `I`'s other operations keep is `Preserves`'
there. -/
@[reducible] def Machine.noDeref (I : Machine M) : Machine M := { I with derefCell := fun m _ _ ↦ .ok m }

/-- `P` is kept by every operation of the machine but `deref_cell`. -/
def KeepsOff (I : Machine M) (P : M → Prop) : Prop := @Preserves M I.noDeref P

/-- The computation `x` takes `P` to `Q` where it succeeds. -/
def StepS {α : Type} (P Q : M → Prop) (x : MachineM M α) : Prop := ∀ m a m', P m → x m = .ok (a, m') → Q m'

namespace StepS

variable {P Q : M → Prop} {α β : Type}

theorem of_pres {x : MachineM M α} (h : ∀ m, P m → Q m) (hx : PresS P x) : StepS P Q x :=
  fun m a m' hm he ↦ h m' (hx m a m' hm he)

theorem throw (e : Fault) : StepS P Q (MonadExcept.throw e : MachineM M α) := by
  intro _ _ _ _ h; cases h

theorem bindL {x : MachineM M α} {f : α → MachineM M β} (hx : PresS P x) (hf : ∀ a, StepS P Q (f a)) :
    StepS P Q (x >>= f) := by
  intro m b m' hm h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 p.2 b m' (hx m p.1 p.2 hm hxm) h

theorem bindR {x : MachineM M α} {f : α → MachineM M β} (hx : StepS P Q x) (hf : ∀ a, PresS Q (f a)) :
    StepS P Q (x >>= f) := by
  intro m b m' hm h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 p.2 b m' (hx m p.1 p.2 hm hxm) h

end StepS

section Once

variable [I : Machine M] {P Q : M → Prop}

namespace KeepsOff

variable (hP : KeepsOff I P)
include hP

theorem readS (c : Nat) : PresS P (readS c : MachineM M E) := @PresS.readS M I.noDeref P hP c
theorem bumpS (c : Nat) : PresS P (bumpS c : MachineM M Unit) := @PresS.bumpS M I.noDeref P hP c
theorem rowS (t : Nat) : PresS P (rowS t : MachineM M Unit) := @PresS.rowS M I.noDeref P hP t
theorem gGrowS (k : Nat) : PresS P (gGrowS k : MachineM M Unit) := @PresS.gGrowS M I.noDeref P hP k
theorem gLogBelowS (x : K) (b : Nat) : PresS P (gLogBelowS x b : MachineM M (Option Nat)) :=
  @PresS.gLogBelowS M I.noDeref P hP x b
theorem gLogOrS (x : K) (b : Nat) (f : Fault) : PresS P (gLogOrS x b f : MachineM M Nat) :=
  @gLogOrS_pres M I.noDeref P hP x b f

/-- The hints call no `deref_cell`. -/
theorem runHintS (r : Run) (h : RHint) (sid : Nat) : PresS P (runHintS r h sid : MachineM M Run) := by
  have e : @Execute.runHintS M I r h sid = @Execute.runHintS M I.noDeref r h sid := by cases h <;> rfl
  rw [e]
  exact @runHintS_pres M I.noDeref P hP r h sid

omit hP in
theorem keccakReadsS_eq : ∀ cs : List Nat, @keccakReadsS M I cs = @keccakReadsS M I.noDeref cs
  | [] => rfl
  | c :: cs => by
    unfold keccakReadsS
    rw [keccakReadsS_eq cs]
    rfl

theorem getS (c : Nat) : PresS P (getS c : MachineM M E) := @PresS.getS M I.noDeref P hP c
theorem putCountedS (c : Nat) (v : E) : PresS P (putCountedS c v : MachineM M Unit) :=
  @putCountedS_pres M I.noDeref P hP c v

theorem keccakReadsS (cs : List Nat) : PresS P (keccakReadsS cs : MachineM M (List (K × K))) := by
  rw [keccakReadsS_eq]
  exact @keccakReadsS_pres M I.noDeref P hP cs

theorem keccakWriteS (b : Nat) (flags : KeccakFlags) (output : KeccakState) :
    PresS P (keccakWriteS b flags output : MachineM M Unit) := by
  unfold Execute.keccakWriteS
  split
  · refine .bind (.lift _) fun _ ↦ .bind (.mapM (fun _ ↦ hP.getS _) _) fun _ ↦ .forM (fun _ ↦ ?_) _
    exact hP.putCountedS _ _
  · exact .forM (fun _ ↦ .bind (.lift _) fun _ ↦ hP.putCountedS _ _) _

/-- Nor does an instruction but `DEREF` in cell mode. -/
theorem runOpS (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op)
    (h : ∀ o1 o2 o3, op ≠ .deref o1 o2 o3 .cell) :
    PresS P (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  have of_eq : @Execute.runOpS M I plan ks r op = @Execute.runOpS M I.noDeref plan ks r op →
      PresS P (Execute.runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := fun e ↦ by
    rw [e]
    exact @runOpS_pres M I.noDeref P hP plan ks r op
  cases op with
  | deref o1 o2 o3 mode =>
    cases mode with
    | cell => exact absurd rfl (h o1 o2 o3)
    | pc => exact of_eq rfl
    | fp => exact of_eq rfl
  | keccak mo tail b8 cap out x flags =>
    unfold Execute.runOpS
    dsimp only
    refine .bind (.lift _) fun _ ↦ .bind (hP.keccakReadsS _) fun _ ↦ ?_
    split
    · exact .bind (.lift _) fun _ ↦ .bind (hP.keccakWriteS _ _ _) fun _ ↦ .bind (hP.rowS _) fun _ ↦ .pure _
    · exact .throw _
  | _ => exact of_eq rfl

end KeepsOff

/-- **A step of the walk**, `P` before its `deref_cell` and `Q` after it. -/
theorem walkStepM_once (hP : KeepsOff I P) (hQ : KeepsOff I Q) (hPQ : ∀ m, P m → Q m)
    (hd : ∀ m a b m', P m → Machine.derefCell m a b = .ok m' → Q m') {plan : Plan} {ks : Array KeccakState} {m : M}
    {r : Run} {y : M × Run × Array KeccakState} (hm : P m) (hy : walkStepM plan ks m r = .ok y) : Q y.1 := by
  have hdS : ∀ a b, StepS P Q (derefCellS a b : MachineM M Unit) := fun a b m _ m' hm h ↦ by
    simp only [derefCellS] at h
    rcases hp : Machine.derefCell m a b with _ | m1
    · rw [hp] at h; cases h
    · rw [hp] at h; cases h; exact hd m a b _ hm hp
  have hop : ∀ (r : Run) (op : Op), StepS P Q (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
    intro r op
    by_cases hc : ∃ o1 o2 o3, op = .deref o1 o2 o3 .cell
    · obtain ⟨o1, o2, o3, rfl⟩ := hc
      unfold runOpS
      dsimp only
      repeat' first
        | with_reducible exact StepS.throw _
        | with_reducible refine StepS.bindR (hdS _ _) fun _ ↦ ?_
        | with_reducible refine StepS.bindL ?_ fun _ ↦ ?_
        | with_reducible refine PresS.bind ?_ fun _ ↦ ?_
        | with_reducible exact PresS.pure _
        | with_reducible exact PresS.lift _
        | with_reducible exact hP.readS _
        | with_reducible exact hP.gLogBelowS _ _
        | with_reducible exact hP.gLogOrS _ _ _
        | with_reducible exact hQ.bumpS _
        | with_reducible exact hQ.rowS _
        | split
    · exact .of_pres hPQ (hP.runOpS plan ks r op fun o1 o2 o3 h ↦ hc ⟨o1, o2, o3, h⟩)
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      refine (?_ : StepS P Q (stepAtS plan ks r : MachineM M (Run × Array KeccakState))) m _ m' hm heq
      unfold stepAtS
      exact .bindL (PresS.foldlM (fun _ _ ↦ hP.runHintS _ _ _) _ _) fun _ ↦ .bindL (hP.gGrowS _) fun _ ↦ hop _ _

end Once

/-! ## Memory's links -/

namespace Mem

variable {T : Type}

/-- Each list of `m'` has at most `n` entries more than `m`'s. -/
def LinksLe (n : Nat) (m m' : Mem T) : Prop := ∀ k, (m'.links k).length ≤ (m.links k).length + n

namespace LinksLe

variable {m m' m'' : Mem T} {n n' : Nat}

theorem of_eq (h : m'.links = m.links) : LinksLe n m m' := fun k ↦ by rw [h]; exact Nat.le_add_right _ _

theorem trans (h : LinksLe n m m') (h' : LinksLe n' m' m'') : LinksLe (n + n') m m'' := fun k ↦ by
  have h1 := h k
  have h2 := h' k
  omega

theorem mono (h : LinksLe n m m') (hn : n ≤ n') : LinksLe n' m m' := fun k ↦
  (h k).trans (Nat.add_le_add_left hn _)

theorem store {c : Nat} {v : E} {p : Bool × Mem T} (h : m.store c v = .ok p) : p.2.links = m.links := by
  simp only [Mem.store] at h
  split_ifs at h
  cases h
  rw [links_setCell, links_ensure]

theorem spreadTo {v : E} : ∀ {ps : List Nat} {a b : List Nat × Mem T}, Mem.spreadTo v ps a = .ok b →
    b.2.links = a.2.links
  | [], a, b, h => by cases h; rfl
  | p :: ps, (todo, m), b, h => by
    simp only [Mem.spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      exact (spreadTo h).trans (store hq)

theorem spreadLoop {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T}, Mem.spreadLoop v n todo m = .ok m' →
    LinksLe 0 m m'
  | 0, _, _, _, h => by cases h; exact of_eq rfl
  | _ + 1, [], _, _, h => by cases h; exact of_eq rfl
  | n + 1, c :: todo, m, m', h => by
    simp only [Mem.spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      have h0 : LinksLe 0 m (m.setLinks c []) := fun k ↦ by
        rw [links_setLinks]
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      exact h0.trans ((of_eq (n := 0) (spreadTo hq)).trans (spreadLoop h))

theorem put {c : Nat} {v : E} (h : m.put c v = .ok m') : LinksLe 0 m m' := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · exact (of_eq (n := 0) (store hq)).trans (spreadLoop h)
    · cases h; exact of_eq (store hq)

theorem linkTo (m : Mem T) (x y : Nat) : LinksLe 1 m (m.linkTo x y) := fun k ↦ by
  rw [linkTo_links]
  split
  · subst k; rw [List.length_append]; exact Nat.le_refl _
  · exact Nat.le_succ _

theorem derefCell {a b : Nat} (h : m.derefCell a b = .ok m') : LinksLe 2 m m' := by
  unfold Mem.derefCell at h
  split at h
  · exact (put h).mono (Nat.zero_le _)
  split at h
  · exact (put h).mono (Nat.zero_le _)
  · cases h; exact (linkTo m a b).trans (linkTo _ b a)

end LinksLe

variable [GPowTable T]

/-- Lists of at most `B` entries stay so under every operation but `deref_cell`. -/
theorem links_keepsOff (B : Nat → Nat) :
    KeepsOff (inferInstance : Machine (Mem T)) fun m ↦ ∀ k, (m.links k).length ≤ B k := by
  refine @Preserves.mk (Mem T) (Machine.noDeref inferInstance) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m c h k; show ((m.ensure c).links k).length ≤ _; rw [links_ensure]; exact h k
  · intro m c h; exact h
  · intro m c h; exact h
  · intro m c h k; show ((m.read c).2.2.links k).length ≤ _; rw [read_links]; exact h k
  · intro m c v m' h e k; exact (LinksLe.put e k).trans (h k)
  · intro m c h k; show ((m.bump c).2.links k).length ≤ _; rw [bump_links]; exact h k
  · intro m a b m' h e; cases e; exact h
  · intro m t h; exact h
  · intro m k h; exact h
  · intro m k h; exact h
  · intro m k h; exact h
  · intro m x b h; exact h

end Mem

/-- **A step of the serial walk lengthens a cell's links by at most two.** -/
theorem walkStep_links_le {T : Type} [GPowTable T] {plan : Plan} {ks ks' : Array KeccakState} {m m' : Mem T}
    {r r' : Run} (h : walkStep plan ks m r = .ok (m', r', ks')) : Mem.LinksLe 2 m m' :=
  walkStepM_once (Mem.links_keepsOff fun k ↦ (m.links k).length) (Mem.links_keepsOff fun k ↦ (m.links k).length + 2)
    (fun _ h k ↦ (h k).trans (Nat.le_add_right _ _))
    (fun _ _ _ _ h e k ↦ (Mem.LinksLe.derefCell e k).trans (Nat.add_le_add_right (h k) 2))
    (fun _ ↦ Nat.le_refl _) ((walkStep_eq_M _ _ _ _).trans h)

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell GPowTable KeepsOff Machine maxSteps walkStep walkStepM
  walkStepM_steps walkStep_steps walkStepM_once walkStep_links_le Preserves)

@[expose] public section

/-! ## A segment's links and `link` events -/

/-- A `link` event. -/
def Event.isLink : Event → Bool
  | .link .. => true
  | _ => false

/-- The `link` events among `evs`. -/
def linkEvents (evs : List Event) : Nat := evs.countP Event.isLink

namespace SegMem

variable {T : Type}

/-- The `link` events of `s`. -/
def evs (s : SegMem T) : Nat := linkEvents s.seg.events.toList

theorem evs_event (s : SegMem T) (e : Event) : (s.event e).evs = s.evs + (if e.isLink then 1 else 0) := by
  unfold evs linkEvents event
  rw [Array.toList_push, List.countP_append, List.countP_singleton]

theorem evs_slot (s : SegMem T) (c : Nat) : (s.slot c).2.evs = s.evs := by
  unfold slot
  split
  · rfl
  · unfold over
    dsimp only
    split <;> split <;> rfl

theorem evs_setSlot (s : SegMem T) (c : Nat) (x : Cell) : (s.setSlot c x).evs = s.evs := by
  unfold setSlot
  split <;> rfl

/-- `t`'s lists have at most `n` entries more than `s`'s, and `t` has at most `e` more `link` events. -/
structure Le (n e : Nat) (s t : SegMem T) : Prop where
  links : ∀ k, (t.seg.links k).length ≤ (s.seg.links k).length + n
  evs : t.evs ≤ s.evs + e

namespace Le

variable {s t u : SegMem T} {n e n' e' : Nat}

theorem of_eq (h : t.seg.links = s.seg.links) (h' : t.evs = s.evs) : Le n e s t :=
  ⟨fun k ↦ by rw [h]; exact Nat.le_add_right _ _, by rw [h']; exact Nat.le_add_right _ _⟩

theorem trans (h : Le n e s t) (h' : Le n' e' t u) : Le (n + n') (e + e') s u :=
  ⟨fun k ↦ by have h1 := h.links k; have h2 := h'.links k; omega, by have h1 := h.evs; have h2 := h'.evs; omega⟩

theorem mono (h : Le n e s t) (hn : n ≤ n') (he : e ≤ e') : Le n' e' s t :=
  ⟨fun k ↦ (h.links k).trans (Nat.add_le_add_left hn _), h.evs.trans (Nat.add_le_add_left he _)⟩

theorem slot (s : SegMem T) (c : Nat) : Le 0 0 s (s.slot c).2 := of_eq (slot_links s c) (evs_slot s c)

theorem observe (s : SegMem T) (c : Nat) : Le 0 0 s (s.observe c).2 := by
  refine of_eq (observe_same s c).1 ?_
  unfold SegMem.observe
  have h := evs_slot s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h
  · exact h
  · exact h
  · split
    · exact h
    · rw [evs_event]; exact h
  · rw [evs_event]; exact h

theorem store (s : SegMem T) (c : Nat) (v : E) : Le 0 0 s (s.store c v).2 := by
  refine of_eq (store_links s c v) ?_
  rw [store_eq]
  split
  · exact evs_slot s c
  · dsimp only
    split
    · rw [evs_event, evs_setSlot, evs_slot]; rfl
    · rw [evs_setSlot, evs_slot]

theorem bump (s : SegMem T) (c : Nat) : Le 0 0 s (s.bump c).2 := by
  refine of_eq (bump_same s c).1 ?_
  have h : (((s.ensure c).slot c).2).evs = s.evs := evs_slot _ c
  unfold SegMem.bump
  dsimp only
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  have h1 := evs_setSlot s1 c { x with count := x.count + 1 }
  split
  · exact h1.trans h
  · exact h1.trans h

theorem read (s : SegMem T) (c : Nat) : Le 0 0 s (s.read c).2.2 := by
  refine of_eq (read_same s c).1 ?_
  have h : (((s.ensure c).slot c).2).evs = s.evs := evs_slot _ c
  unfold SegMem.read
  dsimp only
  revert h
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h
  dsimp only at h ⊢
  have hb : ∀ u : SegMem T, (u.bump c).2.evs = u.evs := fun u ↦ by
    have h1 : (((u.ensure c).slot c).2).evs = u.evs := evs_slot _ c
    unfold SegMem.bump
    dsimp only
    revert h1
    rcases (u.ensure c).slot c with ⟨x, s1⟩
    intro h1
    dsimp only at h1 ⊢
    have h2 := evs_setSlot s1 c { x with count := x.count + 1 }
    split <;> exact h2.trans h1
  split
  · exact (hb _).trans h
  · exact (hb _).trans h

theorem spreadTo (v : E) : ∀ (ps todo : List Nat) (s : SegMem T), Le 0 0 s (SegMem.spreadTo v ps (todo, s)).2
  | [], _, _ => of_eq rfl rfl
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    exact (store s p v).trans (spreadTo v ps _ _)

theorem spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T), Le 0 0 s (SegMem.spreadLoop v n todo s)
  | 0, _, _ => of_eq rfl rfl
  | _ + 1, [], _ => of_eq rfl rfl
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    have h0 : Le 0 0 s (s.clearLinks c) := by
      refine ⟨fun k ↦ ?_, Nat.le_refl _⟩
      show (setAt s.seg.links c [] k).length ≤ _
      unfold setAt
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    exact h0.trans ((spreadTo v _ _ _).trans (spreadLoop v n _ _))

theorem put (s : SegMem T) (c : Nat) (v : E) : Le 0 0 s (s.put c v) := by
  unfold SegMem.put
  have h0 : Le 0 0 s (s.ensure c) := of_eq rfl rfl
  have h : Le 0 0 s ((s.ensure c).store c v).2 := h0.trans (store (s.ensure c) c v)
  revert h
  dsimp only
  rcases (s.ensure c).store c v with ⟨b, s1⟩
  intro h
  dsimp only at h ⊢
  split
  · exact h.trans (spreadLoop v _ _ _)
  · exact h

theorem linkTo (s : SegMem T) (x y : Nat) : Le 1 0 s (s.linkTo x y) := by
  refine ⟨fun k ↦ ?_, Nat.le_of_eq ?_⟩
  · rw [linkTo_links]
    unfold setAt
    split
    · subst k; rw [List.length_append]; exact Nat.le_refl _
    · exact Nat.le_succ _
  · have h : (((s.ensure x).slot x).2).evs = s.evs := evs_slot _ x
    unfold SegMem.linkTo
    dsimp only
    split
    · exact (evs_setSlot _ _ _).trans h
    · exact h

theorem derefCell (s : SegMem T) (a b : Nat) : Le 2 1 s (s.derefCell a b) := by
  rw [derefCell_eq]
  generalize hs0 : (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0
  have h0 : Le 0 1 s s0 := by
    rw [← hs0]
    split
    · exact ⟨fun _ ↦ Nat.le_refl _, Nat.le_of_eq (evs_event s _)⟩
    · exact of_eq rfl rfl
  have h1 : Le 0 1 s ((s0.slot a).2.slot b).2 := (h0.trans (slot s0 a)).trans (slot _ b)
  beta_reduce
  split
  · exact (h1.trans (put _ _ _)).mono (Nat.zero_le _) (Nat.le_refl _)
  · split
    · exact (h1.trans (put _ _ _)).mono (Nat.zero_le _) (Nat.le_refl _)
    · exact h1.trans ((linkTo _ a b).trans (linkTo _ b a))

end Le

variable [GPowTable T] [SharedGPowTable T]

/-- The bounds that every operation but `deref_cell` keeps. -/
theorem le_keepsOff (s : SegMem T) (n e : Nat) : KeepsOff (inferInstance : Machine (SegMem T)) (Le n e s) := by
  refine @Preserves.mk (SegMem T) (Machine.noDeref inferInstance) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t c h; exact h.trans (u := t.ensure c) (n' := 0) (e' := 0) (.of_eq rfl rfl)
  · intro t c h
    show Le n e s (match t.observe c with | (x, u) => (x.state == Execute.CellState.written, u)).2
    have h1 := h.trans (Le.observe t c)
    revert h1
    rcases t.observe c with ⟨x, u⟩
    exact id
  · intro t c h
    show Le n e s (match t.observe c with | (x, u) => (x.word, u)).2
    have h1 := h.trans (Le.observe t c)
    revert h1
    rcases t.observe c with ⟨x, u⟩
    exact id
  · intro t c h; exact h.trans (Le.read t c)
  · intro t c v u h e'; cases e'; exact h.trans (Le.put t c v)
  · intro t c h; exact h.trans (Le.bump t c)
  · intro t a b u h e'; cases e'; exact h
  · intro t c h; exact h.trans (u := t.row c) (n' := 0) (e' := 0) (.of_eq rfl rfl)
  · intro t k h
    refine h.trans (u := t.gNote k) (n' := 0) (e' := 0) ?_
    unfold gNote; split <;> exact .of_eq rfl rfl
  · intro t k h
    refine h.trans (u := t.gGrow k) (n' := 0) (e' := 0) ?_
    unfold gGrow; split <;> exact .of_eq rfl rfl
  · intro t k h
    refine h.trans (u := (t.gPow k).2) (n' := 0) (e' := 0) ?_
    unfold gPow; split <;> exact .of_eq rfl rfl
  · intro t x b h
    refine h.trans (u := (t.gLogBelow x b).2) (n' := 0) (e' := 0) ?_
    unfold gLogBelow
    split
    · exact .of_eq rfl rfl
    · split <;> exact .of_eq rfl rfl

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk**: at most two entries more in a list and one more `link` event for each step. -/
theorem segWalk_links {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : x.2.1.steps ≤ maxSteps) :
    x.2.1.steps ≤ y.2.1.steps ∧ y.2.1.steps ≤ maxSteps ∧
      SegMem.Le (2 * (y.2.1.steps - x.2.1.steps)) (y.2.1.steps - x.2.1.steps) (toSegMem x) (toSegMem y) := by
  generalize hr : (Except.ok (b, y) : Except Execute.ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact ⟨Nat.le_refl _, hx, .of_eq rfl rfl⟩
  | fault => cases hr
  | stopped => cases hr; exact ⟨Nat.le_refl _, hx, .of_eq rfl rfl⟩
  | fail => cases hr
  | @next x z _ _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    obtain ⟨h1, h2⟩ := walkStepM_steps hw
    obtain ⟨h3, h4, h5⟩ := ih (by omega) hr
    have h6 : SegMem.Le 2 1 (toSegMem x) y' :=
      walkStepM_once (SegMem.le_keepsOff _ 0 0) (SegMem.le_keepsOff _ 2 1)
        (fun _ h ↦ h.mono (Nat.zero_le _) (Nat.zero_le _))
        (fun m a b m' h e ↦ by cases e; exact (h.trans (.derefCell m a b)).mono (Nat.le_refl _) (Nat.le_refl _))
        (.of_eq rfl rfl) hw
    rw [hz] at h5
    exact ⟨by omega, h4, (h6.trans h5).mono (by omega) (by omega)⟩

/-! ## The replay -/

omit [GPowTable T] [SharedGPowTable T] in
theorem replay_links {skip : Nat → Bool} {e : Event} {m m' : Mem T} (h : replay skip m e = some m') :
    Mem.LinksLe (2 * (if e.isLink then 1 else 0)) m m' := by
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact .of_eq rfl
    · rcases hp : m.put c v with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact (Mem.LinksLe.put hp).mono (Nat.zero_le _)
  | link a b =>
    simp only [replay] at h
    split at h
    · rcases hp : m.derefCell a b with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact .derefCell hp
    · cases h
    · split at h
      · cases h; exact .of_eq rfl
      · cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; exact .of_eq rfl
    · cases h

omit [GPowTable T] [SharedGPowTable T] in
/-- **The replay of events lengthens a list by at most two for each `link`**; `evs` may be any prefix of a segment's. -/
theorem replayAll_links {skip : Nat → Bool} : ∀ {evs : List Event} {m m' : Mem T},
    evs.foldlM (replay skip) m = some m' → Mem.LinksLe (2 * linkEvents evs) m m'
  | [], m, m', h => by cases h; exact .of_eq rfl
  | e :: evs, m, m', h => by
    simp only [List.foldlM_cons] at h
    rcases he : replay skip m e with _ | m1
    · rw [he] at h; cases h
    · rw [he] at h
      refine ((replay_links he).trans (replayAll_links h)).mono (Nat.le_of_eq ?_)
      unfold linkEvents
      rw [List.countP_cons]
      omega

/-! ## The bound -/

/-- **The most entries a list gets for one step**: two in the step, and in a segment two more when the merge replays its
event. -/
def linkBumps : Nat := 4

/-- **Every cell's links have at most `linkBumps` entries for each step taken.** -/
def LinksBy (x : WalkState T) : Prop := ∀ k, (x.1.links k).length ≤ linkBumps * x.2.1.steps

/-- **The lists before the merge of the outputs `gs` into `w`**: `w`'s by its steps; an output's, and its `link` events,
by its own. -/
structure LinksFit (w : WalkState T) (gs : List SegOut) : Prop where
  mem : LinksBy w
  steps : w.2.1.steps ≤ maxSteps
  segs : ∀ g ∈ gs, g.1.steps ≤ maxSteps ∧ (∀ k, (g.2.1.links k).length ≤ 2 * g.1.steps) ∧
    linkEvents g.2.1.events.toList ≤ g.1.steps

section
omit [GPowTable T] [SharedGPowTable T]

/-- Memory without links. -/
theorem LinksBy.of_empty {x : WalkState T} (h : ∀ k, x.1.links k = []) : LinksBy x := fun k ↦ by
  rw [h k]; exact Nat.zero_le _

/-- **Room for one output's merge**: memory's list, the output's and what the replay adds. -/
theorem LinksFit.room {w : WalkState T} {gs : List SegOut} (h : LinksFit w gs) {g : SegOut} (hg : g ∈ gs) (k : Nat) :
    (w.1.links k).length + (g.2.1.links k).length + 2 * linkEvents g.2.1.events.toList < 2 ^ 31 := by
  obtain ⟨h1, h2, h3⟩ := h.segs g hg
  have h4 : _ ≤ 4 * _ := h.mem k
  have h5 := h.steps
  have h6 := h2 k
  have h7 : maxSteps ≤ 134217728 := Nat.min_le_left _ _
  omega

/-- A merge keeps it. -/
theorem LinksFit.step {w w' : WalkState T} {g : SegOut} {gs : List SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : LinksFit w (g :: gs)) (hm : segMerge w g p b last = some w') : LinksFit w' gs := by
  obtain ⟨m1, hr, hlim, -, -, -, -, rfl⟩ := segMerge_some hm
  obtain ⟨-, h2, h3⟩ := h.segs g List.mem_cons_self
  refine ⟨fun k ↦ ?_, Nat.le_of_not_lt hlim, fun g' hg' ↦ h.segs g' (List.mem_cons_of_mem _ hg')⟩
  show ((g.2.1.overlayKeys.foldl (putCount (mergeSkip g.2.1 last) (mergeOverlay w.1 g.2.1 (mergeSkip g.2.1 last)))
    m1).links k).length ≤ 4 * (w.2.1.steps + g.1.steps)
  rw [foldl_putCount_links]
  have h4 := replayAll_links hr k
  have h5 : _ ≤ 4 * _ := h.mem k
  have h6 := h2 k
  have h7 : ((mergeMem0 w.1 g.2.1).links k).length ≤ (w.1.links k).length + (g.2.1.links k).length := by
    have hu : (mergeUsed w.1 g.2.1).links = w.1.links := by
      unfold mergeUsed
      split
      · exact Mem.links_ensure _
      · rfl
    show (if g.2.1.ownIn k then (mergeUsed w.1 g.2.1).links k ++ g.2.1.links k
      else (mergeUsed w.1 g.2.1).links k).length ≤ _
    rw [hu]
    split
    · rw [List.length_append]
    · exact Nat.le_add_right _ _
  omega

end

omit [SharedGPowTable T] in
/-- **A serial piece keeps the bound.** -/
theorem LinksBy.reaches {plan : Plan} {x t : WalkState T} (h : Reaches (execInterp plan) x t) (hx : LinksBy x) :
    LinksBy t := by
  induction h with
  | refl => exact hx
  | @step x t u _ hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    refine ih fun k ↦ ?_
    have h1 := walkStep_links_le hs' k
    have h2 := (walkStep_steps hs').1
    have h3 : _ ≤ 4 * _ := hx k
    show _ ≤ 4 * _
    omega

/-- **After the first `j` merges.** -/
theorem LinksFit.merged {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {gs : List SegOut} {j c : Nat} {w w' : WalkState T}, LinksFit w gs →
      mergeAll (segMachine plan) p bs segs c w (gs.take j) = some w' → LinksFit w' (gs.drop j)
  | _, 0, _, _, _, h, hm => by
    rw [List.take_zero] at hm
    cases hm
    exact h
  | [], j + 1, _, _, _, h, hm => by
    cases hm
    exact h
  | g :: gs, j + 1, c, w, w', h, hm => by
    rw [List.take_succ_cons] at hm
    unfold mergeAll at hm
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    exact (h.step h1).merged h2

/-- **Before the first merge**, the segments run from `yp`, which has `v`'s links and steps. -/
theorem linksFit_start {plan : Plan} {threads : Nat} {s v yp s' : WalkState T} {p : Prediction Arg} {n : Nat}
    {bs : List Nat} {gs : List SegOut} (hs : LinksBy s) (hst : s.2.1.steps ≤ maxSteps)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hy : yp = (execDriver plan).prepare v (reach p n))
    (h : RunSegs (segMachine plan) p bs 0 yp (some (s', gs))) : LinksFit s' gs := by
  obtain ⟨u, -, h1, h2, -⟩ := prep_ready hq
  have hr : Reaches (execInterp plan) s v := h1.trans h2
  have hv := hs.reaches hr
  have hvs : v.2.1.steps ≤ maxSteps := by
    clear hq hy h h1 h2 hv hs
    induction hr with
    | refl => exact hst
    | @step x t u _ hs _ ih =>
      have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
      have := walkStep_steps hs'
      exact ih (by omega)
  obtain ⟨g1, ⟨-, g2⟩, g3⟩ := runSegs_get h
  have hl : s'.1.links = yp.1.links := by
    have h := congrArg Mem.links g2
    exact h
  refine ⟨fun k ↦ ?_, by rw [g1, hy]; exact hvs, fun g hg ↦ ?_⟩
  · rw [hl, g1, hy]
    exact hv k
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
    obtain ⟨si, si', hw, -⟩ := g3 i g hi
    obtain ⟨-, k2, k3⟩ := segWalk_links hw (Nat.zero_le _)
    refine ⟨k2, fun k ↦ ?_, ?_⟩
    · exact (k3.links k).trans (Nat.le_of_eq (Nat.zero_add _))
    · exact k3.evs.trans (Nat.le_of_eq (Nat.zero_add _))

/-- **A merged dispatch keeps the bound.** -/
theorem linksBy_dispatch {plan : Plan} {threads : Nat} {s v yp w : WalkState T} {p : Prediction Arg} {n : Nat}
    {bs : List Nat} (hs : LinksBy s) (hst : s.2.1.steps ≤ maxSteps)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hy : yp = (execDriver plan).prepare v (reach p n))
    (hd : Dispatch (segMachine plan) p bs yp (some w)) : LinksBy w ∧ w.2.1.steps ≤ maxSteps := by
  generalize hx : (some w : Option (WalkState T)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    have h := (linksFit_start hs hst hq hy hr).merged (j := gs.length) (by rw [List.take_length]; exact hm)
    exact ⟨h.mem, h.steps⟩

end

#guard_axioms ProverAsm.Model.Execute.walkStep_links_le
#guard_axioms LinksFit.room
#guard_axioms LinksFit.merged
#guard_axioms linksBy_dispatch

end ProverAsm.Model.Segments
