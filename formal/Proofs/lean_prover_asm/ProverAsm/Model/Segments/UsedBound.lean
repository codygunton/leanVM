module

public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Execute.MemFacts

/-!
# The walks cover cells below `MAX_CELLS`

`Segment::ensure` raises `used` past a cell (`segments.rs:631`), which the walk names through
`run_at` or as a logarithm below `MAX_CELLS`. So a segment's `used` stays at most `maxCells`
(`segWalk_used`): the merge's `m.ensure(seg.used - 1)` (`segments.rs:410`) is of a `u32` cell.

`walk::<Mem>`'s does too (`memWalk_small`), with its links below `MAX_CELLS`: `spread` covers the cells that they lead to.

`CellsSmall` is what the two memories share, and `Post x Q`: from `Small`, where `x` succeeds, `Small`, and its result is in `Q`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Run Cell ExecError GPowTable MachineM Fault Op RHint
  Machine maxCells runAt cellAt Stream popStream keccakCells cellParts walkStepM stepAtS runOpS runHintS
  runArithS keccakReadsS keccakWriteS heapBaseS bitsBaseS putRunS putEachS allocateS log2CeilWordS)

open ProverAsm.Model.Execute.Machine (ensureS writtenS getS readS putS bumpS derefCellS rowS gNoteS
  gGrowS gPowS gNotePowS gGrowPowS gLogBelowS putCountedS gLogOrS)

@[expose] public section

namespace SegMem

variable {T : Type}

/-! ## The operations' `used` -/

theorem observe_seg_used (s : SegMem T) (c : Nat) : (s.observe c).2.seg.used = s.seg.used := by
  have h := slot_seg_used s c
  unfold SegMem.observe
  dsimp only
  split <;> (try split) <;> exact h

theorem spreadTo_used (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    (spreadTo v ps (todo, s)).2.seg.used = s.seg.used
  | [], _, _ => rfl
  | p :: ps, todo, s => by
    have h := store_seg_used s p v
    unfold spreadTo
    dsimp only
    rw [spreadTo_used v ps]
    exact h

theorem spreadLoop_used (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    (spreadLoop v n todo s).seg.used = s.seg.used
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: todo, s => by
    have h := spreadTo_used v (s.seg.links c) todo { s with seg.links := setAt s.seg.links c [] }
    unfold spreadLoop
    dsimp only
    rw [spreadLoop_used v n]
    exact h

theorem put_seg_used (s : SegMem T) (c : Nat) (v : E) :
    (s.put c v).seg.used = max s.seg.used (c + 1) := by
  have h : ((s.ensure c).store c v).2.seg.used = max s.seg.used (c + 1) := store_seg_used _ c v
  unfold SegMem.put
  dsimp only
  split
  · unfold SegMem.spread
    rw [spreadLoop_used]
    exact h
  · exact h

theorem bump_seg_used (s : SegMem T) (c : Nat) :
    (s.bump c).2.seg.used = max s.seg.used (c + 1) := by
  have h : ∀ x : Cell, (((s.ensure c).slot c).2.setSlot c x).seg.used = max s.seg.used (c + 1) :=
    fun x ↦ (setSlot_seg_used c x).trans (slot_seg_used _ c)
  unfold SegMem.bump
  dsimp only
  split <;> exact h _

theorem read_seg_used (s : SegMem T) (c : Nat) :
    (s.read c).2.2.seg.used = max s.seg.used (c + 1) := by
  have h : ((s.ensure c).slot c).2.seg.used = max s.seg.used (c + 1) := slot_seg_used _ c
  unfold SegMem.read
  dsimp only
  rw [bump_seg_used]
  split
  · show max ((s.ensure c).slot c).2.seg.used (c + 1) = _
    rw [h]; omega
  · rw [h]; omega

theorem derefCell_seg_used (s : SegMem T) (a b : Nat) :
    (s.derefCell a b).seg.used ≤ max (max s.seg.used (a + 1)) (b + 1) := by
  unfold SegMem.derefCell
  dsimp only
  generalize hs : (if (!(s.own a && s.own b)) = true then s.event (.link a b) else s) = s1
  have h0 : s1.seg.used = s.seg.used := by subst hs; split <;> rfl
  have h2 : ((s1.slot a).2.slot b).2.seg.used = s.seg.used :=
    (slot_seg_used _ b).trans ((slot_seg_used _ a).trans h0)
  split
  · rw [put_seg_used, h2]; omega
  · split
    · rw [put_seg_used, h2]; omega
    · rw [LinkSim.link_seg_used, h2]

end SegMem

/-- **A machine whose cells are small**: a property `Small` of the machine (it covers no cell at or above `MAX_CELLS`) that each operation keeps, if the cells
that it names are below `MAX_CELLS`. -/
class CellsSmall (M : Type) [Machine M] where
  Small : M → Prop
  ensure {m : M} {c : Nat} : Small m → c < maxCells → Small (Machine.ensure m c)
  written {m : M} (c : Nat) : Small m → Small (Machine.written m c).2
  get {m : M} (c : Nat) : Small m → Small (Machine.get m c).2
  read {m : M} {c : Nat} : Small m → c < maxCells → Small (Machine.read m c).2.2
  put {m m' : M} {c : Nat} {v : E} : Small m → c < maxCells → Machine.put m c v = .ok m' → Small m'
  bump {m : M} {c : Nat} : Small m → c < maxCells → Small (Machine.bump m c).2
  derefCell {m m' : M} {a b : Nat} : Small m → a < maxCells → b < maxCells → Machine.derefCell m a b = .ok m' → Small m'
  row {m : M} (t : Nat) : Small m → Small (Machine.row m t)
  gNote {m : M} (k : Nat) : Small m → Small (Machine.gNote m k)
  gGrow {m : M} (k : Nat) : Small m → Small (Machine.gGrow m k)
  gPow {m : M} (k : Nat) : Small m → Small (Machine.gPow m k).2
  gLogBelow {m : M} (x : K) (b : Nat) : Small m → Small (Machine.gLogBelow m x b).2
  /-- `g_log_below` gives an exponent below its bound. -/
  logLt {m : M} {x : K} {b k : Nat} : (Machine.gLogBelow m x b).1 = some k → k < b

namespace CellsSmall

variable {M : Type} [Machine M] [CellsSmall M] {α β γ : Type}

/-! ## Computations that keep `Small` -/

/-- From `Small`, where `x` succeeds, `Small` and the result in `Q`. -/
def Post (x : MachineM (M) α) (Q : α → Prop) : Prop :=
  ∀ m a m', Small m → x m = .ok (a, m') → Small m' ∧ Q a

/-- No fact of the result. -/
abbrev Keep (x : MachineM (M) α) : Prop := Post x fun _ ↦ True

variable {P : α → Prop} {Q : β → Prop}

theorem Post.mono {P' : α → Prop} {x : MachineM (M) α} (h : Post x P)
    (hP : ∀ a, P a → P' a) : Post x P' :=
  fun m a m' hm hx ↦ (h m a m' hm hx).imp_right (hP a)

theorem Post.keep {x : MachineM (M) α} (h : Post x P) : Keep x := h.mono fun _ _ ↦ trivial

theorem Post.pure {a : α} (h : P a) : Post (Pure.pure a : MachineM (M) α) P := by
  intro m _ m' hm hx; cases hx; exact ⟨hm, h⟩

theorem Post.pure_bind {a : α} {f : α → MachineM (M) β} (h : Post (f a) Q) :
    Post ((Pure.pure a : MachineM (M) α) >>= f) Q := by
  rw [LawfulMonad.pure_bind]
  exact h

theorem Post.throw (e : Fault) : Post (MonadExcept.throw e : MachineM (M) α) P := by
  intro _ _ _ _ h; cases h

theorem Post.lift {x : Except Fault α} (h : ∀ a, x = .ok a → P a) :
    Post (MonadLiftT.monadLift x : MachineM (M) α) P := by
  intro m a m' hm hx
  cases x with
  | error => cases hx
  | ok => cases hx; exact ⟨hm, h _ rfl⟩

theorem Post.bind {x : MachineM (M) α} {f : α → MachineM (M) β} (hx : Post x P)
    (hf : ∀ a, P a → Post (f a) Q) : Post (x >>= f) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    obtain ⟨h1, h2⟩ := hx m p.1 p.2 hm hxm
    exact hf p.1 h2 p.2 b m' h1 h

theorem Post.map {x : MachineM (M) α} {f : α → β} (hx : Post x P)
    (hf : ∀ a, P a → Q (f a)) : Post (f <$> x) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.map_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    cases h
    exact (hx m p.1 p.2 hm hxm).imp_right (hf p.1)

theorem Keep.forM {f : γ → MachineM (M) PUnit} : ∀ (l : List γ),
    (∀ a ∈ l, Keep (f a)) → Keep (l.forM f)
  | [], _ => Post.pure trivial
  | a :: l, h => Post.bind (h a List.mem_cons_self) fun _ _ ↦
      Keep.forM l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

theorem Keep.foldlM {f : β → γ → MachineM (M) β} (hf : ∀ b a, Keep (f b a)) :
    ∀ (l : List γ) (b : β), Keep (l.foldlM f b)
  | [], _ => Post.pure trivial
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact Post.bind (hf b a) fun _ _ ↦ Keep.foldlM hf l _

theorem Keep.mapM {f : γ → MachineM (M) β} (hf : ∀ a, Keep (f a)) :
    ∀ l : List γ, Keep (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Post.pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact Post.bind (hf a) fun _ _ ↦ Post.bind (Keep.mapM hf l) fun _ _ ↦ Post.pure trivial

/-! ## The operations -/

omit [Machine M] [CellsSmall M] in
/-- The state after a step that cannot fail. -/
theorem snd_eq {a a' : α} {m m' : M} (h : (Except.ok (a, m) : Except Fault (α × M)) = .ok (a', m')) : m' = m :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

theorem ensureS_keep {c : Nat} (hc : c < maxCells) : Keep (ensureS c : MachineM M Unit) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.ensure hm hc, trivial⟩

theorem writtenS_keep (c : Nat) : Keep (writtenS c : MachineM M Bool) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.written c hm, trivial⟩

theorem getS_keep (c : Nat) : Keep (getS c : MachineM M E) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.get c hm, trivial⟩

theorem readS_keep {c : Nat} (hc : c < maxCells) : Keep (readS c : MachineM M E) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.read hm hc, trivial⟩

theorem bumpS_keep {c : Nat} (hc : c < maxCells) : Keep (bumpS c : MachineM M Unit) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.bump hm hc, trivial⟩

theorem rowS_keep (t : Nat) : Keep (rowS t : MachineM M Unit) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.row t hm, trivial⟩

theorem gNoteS_keep (k : Nat) : Keep (gNoteS k : MachineM M Unit) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.gNote k hm, trivial⟩

theorem gGrowS_keep (k : Nat) : Keep (gGrowS k : MachineM M Unit) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.gGrow k hm, trivial⟩

theorem gNotePowS_keep (k : Nat) : Keep (gNotePowS k : MachineM M K) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.gPow k (CellsSmall.gNote k hm), trivial⟩

theorem gGrowPowS_keep (k : Nat) : Keep (gGrowPowS k : MachineM M K) := fun _ _ _ hm h ↦
  ⟨by rw [snd_eq h]; exact CellsSmall.gPow k (CellsSmall.gGrow k hm), trivial⟩

theorem putS_keep {c : Nat} (hc : c < maxCells) (v : E) : Keep (putS c v : MachineM M Unit) := fun m _ m' hm h ↦ by
  change (Machine.put m c v).map ((), ·) = _ at h
  rcases h1 : Machine.put m c v with e | m1 <;> rw [h1] at h
  · cases h
  · cases h
    exact ⟨CellsSmall.put hm hc h1, trivial⟩

theorem derefCellS_keep {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) : Keep (derefCellS a b : MachineM M Unit) := fun m _ m' hm h ↦ by
  change (Machine.derefCell m a b).map ((), ·) = _ at h
  rcases h1 : Machine.derefCell m a b with e | m1 <;> rw [h1] at h
  · cases h
  · cases h
    exact ⟨CellsSmall.derefCell hm ha hb h1, trivial⟩

/-- `g_log_below` gives an exponent below its bound. -/
theorem gLogBelowS_post (x : K) (bnd : Nat) :
    Post (gLogBelowS x bnd : MachineM M (Option Nat)) fun o ↦ ∀ k, o = some k → k < bnd := fun m a m' hm h ↦ by
  have h1 : a = (Machine.gLogBelow m x bnd).1 := (congrArg Prod.fst (Except.ok.inj h)).symm
  rw [show m' = (Machine.gLogBelow m x bnd).2 from (congrArg Prod.snd (Except.ok.inj h)).symm, h1]
  exact ⟨CellsSmall.gLogBelow x bnd hm, fun _ hk ↦ CellsSmall.logLt hk⟩

theorem gLogOrS_post (x : K) (bnd : Nat) (f : Fault) :
    Post (gLogOrS x bnd f : MachineM (M) Nat) (· < bnd) := by
  unfold gLogOrS
  refine Post.bind (gLogBelowS_post x bnd) fun o ho ↦ ?_
  cases o with
  | none => exact Post.throw _
  | some k => exact Post.pure (ho k rfl)

theorem putCountedS_keep {c : Nat} (hc : c < maxCells) (v : E) :
    Keep (putCountedS c v : MachineM (M) Unit) :=
  Post.bind (putS_keep hc v) fun _ _ ↦ bumpS_keep hc

/-! ## The runs of cells -/

theorem runAt_ok {b o len a : Nat} (h : runAt b o len = .ok a) : a + len ≤ maxCells := by
  unfold runAt at h
  split at h
  · cases h; assumption
  · cases h

theorem cellAt_ok {b o a : Nat} (h : cellAt b o = .ok a) : a < maxCells := runAt_ok h

theorem runAt_post (b o len : Nat) :
    Post (MonadLiftT.monadLift (runAt b o len) : MachineM (M) Nat) (· + len ≤ maxCells) :=
  Post.lift fun _ h ↦ runAt_ok h

theorem cellAt_post (b o : Nat) :
    Post (MonadLiftT.monadLift (cellAt b o) : MachineM (M) Nat) (· < maxCells) :=
  Post.lift fun _ h ↦ cellAt_ok h

theorem lift_keep (x : Except Fault α) : Keep (MonadLiftT.monadLift x : MachineM (M) α) :=
  Post.lift fun _ _ ↦ trivial

theorem heapBaseS_keep (c : Nat) : Keep (heapBaseS c : MachineM (M) Nat) := by
  unfold heapBaseS
  exact Post.bind (getS_keep c) fun _ _ ↦ Post.bind (lift_keep _) fun _ _ ↦ (gLogOrS_post _ _ _).keep

theorem bitsBaseS_post (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    Post (bitsBaseS fp d len : MachineM (M) Nat) (· + len ≤ maxCells) := by
  unfold bitsBaseS
  split
  · exact runAt_post _ _ _
  · exact Post.bind (cellAt_post _ _) fun _ _ ↦ Post.bind (heapBaseS_keep _) fun _ _ ↦
      runAt_post _ _ _

theorem putRunS_keep {b : Nat} {vs : List E} (h : b + vs.length ≤ maxCells) :
    Keep (putRunS b vs : MachineM (M) Unit) := by
  unfold putRunS
  refine Keep.forM _ fun x hx ↦ ?_
  obtain ⟨v, k⟩ := x
  have hk : k < vs.length := by
    have := (List.mem_zipIdx hx).2.1
    omega
  exact putS_keep (by omega) v

theorem putEachS_keep {b n : Nat} (f : Nat → E) (h : b + n ≤ maxCells) :
    Keep (putEachS b n f : MachineM (M) Unit) := by
  unfold putEachS
  refine Keep.forM _ fun j hj ↦ ?_
  have := List.mem_range.mp hj
  exact putS_keep (by omega) _

theorem allocateS_keep (r : Run) (ptr size : Nat) :
    Keep (allocateS r ptr size : MachineM (M) Run) := by
  unfold allocateS
  refine Post.bind (cellAt_post _ _) fun cell hcell ↦ ?_
  refine Post.bind (runAt_post _ _ _) fun nf hnf ↦ ?_
  refine Post.bind (gGrowS_keep _) fun _ _ ↦ Post.bind (gNotePowS_keep _) fun _ _ ↦ ?_
  have hnf' : nf ≤ maxCells := hnf
  dsimp only
  split
  · exact Post.bind (ensureS_keep (by omega)) fun _ _ ↦ Post.bind (putS_keep hcell _) fun _ _ ↦
      Post.pure trivial
  · exact Post.bind (putS_keep hcell _) fun _ _ ↦ Post.pure trivial

theorem log2CeilWordS_keep (b nbits : Nat) :
    Keep (log2CeilWordS b nbits : MachineM (M) Nat) := by
  unfold log2CeilWordS
  exact Keep.foldlM (fun _ _ ↦ Post.bind (getS_keep _) fun _ _ ↦ Post.pure trivial) _ _

/-- A popped entry has the length asked for. -/
theorem popStream_len {ss : Array Stream} {sid len : Nat} {vs : List E} {ss' : Array Stream}
    (h : popStream ss sid len = .ok (vs, ss')) : vs.length = len := by
  unfold popStream at h
  split at h
  · cases h
  · rename_i s _
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      cases h
      unfold Stream.pop at hq
      split at hq
      · cases hq
      · split at hq
        · cases hq
        · split at hq
          · cases hq
          · rename_i hl
            cases hq
            exact not_not.mp hl

/-! ## The hints -/

/-- One step of `used_keep`: a combinator, an operation, or a split. -/
local syntax "ustep" : tactic

set_option hygiene false in
local macro_rules | `(tactic| ustep) => `(tactic| first
  | with_reducible exact Post.pure trivial | with_reducible exact Post.throw _
  | with_reducible exact getS_keep _ | with_reducible exact gNoteS_keep _
  | with_reducible exact gGrowS_keep _ | with_reducible exact allocateS_keep _ _ _
  | with_reducible exact rowS_keep _
  | with_reducible exact putS_keep (by omega) _
  | with_reducible exact putEachS_keep _ (by omega)
  | with_reducible refine Post.bind (cellAt_post _ _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (runAt_post _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (bitsBaseS_post _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (gLogOrS_post _ _ _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (heapBaseS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (log2CeilWordS_keep _ _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (getS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (writtenS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (gNoteS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (gGrowPowS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (gNotePowS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (rowS_keep _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (readS_keep (by omega)) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (putS_keep (by omega) _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (bumpS_keep (by omega)) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (putCountedS_keep (by omega) _) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (putEachS_keep _ (by omega)) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (derefCellS_keep (by omega) (by omega)) fun _ _ ↦ ?_
  | with_reducible refine Post.bind (gLogBelowS_post _ _) fun _ _ ↦ ?_
  | with_reducible refine Post.pure_bind ?_
  | with_reducible refine Post.bind (lift_keep _) fun _ _ ↦ ?_
  | split
  | dsimp only)

/-- Close a goal `Keep x` by `x`'s structure. -/
local macro "used_keep" : tactic => `(tactic| repeat' ustep)

/-- **A hint keeps `Small`.** -/
theorem runHintS_keep (r : Run) (h : RHint) (sid : Nat) :
    Keep (runHintS r h sid : MachineM (M) Run) := by
  cases h with
  | witnessStack name base len =>
    dsimp only [runHintS]
    refine Post.bind (runAt_post _ _ _) fun b hb ↦ ?_
    refine Post.bind (P := fun q ↦ q.1.length = len)
      (Post.lift fun q hq ↦ popStream_len (vs := q.1) (ss' := q.2) hq) fun q hq ↦ ?_
    obtain ⟨vs, ss⟩ := q
    exact Post.bind (putRunS_keep (by rw [show vs.length = len from hq]; exact hb)) fun _ _ ↦
      Post.pure trivial
  | witnessHeap name ptr lo len =>
    dsimp only [runHintS]
    refine Post.bind (cellAt_post _ _) fun _ _ ↦ Post.bind (heapBaseS_keep _) fun _ _ ↦ ?_
    refine Post.bind (runAt_post _ _ _) fun b hb ↦ ?_
    refine Post.bind (P := fun q ↦ q.1.length = len)
      (Post.lift fun q hq ↦ popStream_len (vs := q.1) (ss' := q.2) hq) fun q hq ↦ ?_
    obtain ⟨vs, ss⟩ := q
    exact Post.bind (putRunS_keep (by rw [show vs.length = len from hq]; exact hb)) fun _ _ ↦
      Post.pure trivial
  | windowsExp value dest pos start width count =>
    dsimp only [runHintS]
    refine Post.bind (cellAt_post _ _) fun _ _ ↦ Post.bind (getS_keep _) fun _ _ ↦ ?_
    refine Post.bind (bitsBaseS_post _ _ _) fun b hb ↦ ?_
    have hm : maxCells < 2 ^ 32 - 1 := by unfold maxCells; decide
    exact Post.bind (putEachS_keep _ (by omega)) fun _ _ ↦ Post.pure trivial
  | print cell =>
    dsimp only [runHintS]
    refine Post.bind (cellAt_post _ _) fun c _ ↦ Post.bind (writtenS_keep c) fun b _ ↦ ?_
    split
    · refine Post.bind (P := fun _ ↦ True) ?_ fun _ _ ↦ Post.pure trivial
      exact Post.map (getS_keep c) fun _ _ ↦ trivial
    · exact Post.pure trivial
  | _ => dsimp only [runHintS]; used_keep

/-! ## The instructions -/

theorem runArithS_keep (isXor : Bool) (r : Run) (a b c : Nat) :
    Keep (runArithS isXor r a b c : MachineM (M) Run) := by
  unfold runArithS
  used_keep

theorem keccakReadsS_keep : ∀ (cs : List Nat), (∀ c ∈ cs, c < maxCells) →
    Keep (keccakReadsS cs : MachineM (M) (List (K × K)))
  | [], _ => Post.pure trivial
  | c :: cs, h => by
    unfold keccakReadsS
    refine Post.bind (readS_keep (h c List.mem_cons_self)) fun _ _ ↦ ?_
    dsimp only
    split
    · exact Post.throw _
    · exact Post.bind (keccakReadsS_keep cs fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) fun _ _ ↦
        Post.pure trivial

/-- What a successful `mapM` gives: each result is one of `f`'s. -/
theorem mapM_ok {f : γ → Except Fault β} : ∀ {l : List γ} {bs : List β}, l.mapM f = .ok bs →
    ∀ b ∈ bs, ∃ a ∈ l, f a = .ok b
  | [], bs, h, b, hb => by
    rw [List.mapM_nil] at h
    cases h
    cases hb
  | a :: l, bs, h, b, hb => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i xs hxs
        cases h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a, List.mem_cons_self, hx⟩
        · obtain ⟨y, hy, he⟩ := mapM_ok hxs b hb
          exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

theorem keccakWriteS_keep (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    Keep (keccakWriteS base flags output : MachineM (M) Unit) := by
  unfold keccakWriteS
  split
  · refine Post.bind (P := fun outs ↦ ∀ a ∈ outs, a < maxCells) (Post.lift fun outs ho a ha ↦ ?_)
      fun outs ho ↦ ?_
    · obtain ⟨_, -, he⟩ := mapM_ok ho a ha
      exact cellAt_ok he
    refine Post.bind (Keep.mapM (fun _ ↦ getS_keep _) _) fun words _ ↦ ?_
    refine Keep.forM _ fun x hx ↦ ?_
    obtain ⟨a, w0, w1⟩ := x
    exact putCountedS_keep (ho a (List.of_mem_zip hx).1) _
  · exact Keep.forM _ fun j _ ↦ Post.bind (cellAt_post _ _) fun _ hc ↦ putCountedS_keep hc _

theorem runOpS_deref_keep (plan : Plan) (ks : Array KeccakState) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) : Keep (runOpS plan ks r (.deref o1 o2 o3 mode) :
      MachineM (M) (Run × Array KeccakState)) := by
  cases mode <;> (dsimp only [runOpS]; used_keep)

theorem runOpS_keccak_keep (plan : Plan) (ks : Array KeccakState) (r : Run) (mo : Vector Nat 4)
    (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags) :
    Keep (runOpS plan ks r (.keccak mo tail b8 cap out x flags) :
      MachineM (M) (Run × Array KeccakState)) := by
  dsimp only [runOpS]
  refine Post.bind (P := fun cells ↦ ∀ a ∈ cells, a < maxCells) (Post.lift fun cells hc a ha ↦ ?_)
    fun cells hc ↦ ?_
  · obtain ⟨_, -, he⟩ := mapM_ok hc a ha
    simp only [bind, Except.bind] at he
    split at he
    · cases he
    · exact cellAt_ok he
  refine Post.bind (keccakReadsS_keep cells hc) fun reads _ ↦ ?_
  split
  · refine Post.bind (cellAt_post _ _) fun _ _ ↦ Post.bind (keccakWriteS_keep _ _ _) fun _ _ ↦ ?_
    exact Post.bind (rowS_keep 5) fun _ _ ↦ Post.pure trivial
  · exact Post.throw _

/-- **An instruction keeps `Small`.** -/
theorem runOpS_keep (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    Keep (runOpS plan ks r op : MachineM (M) (Run × Array KeccakState)) := by
  cases op with
  | xor a b c =>
    dsimp only [runOpS]
    exact Post.bind (runArithS_keep true r a b c) fun _ _ ↦ Post.pure trivial
  | mul a b c =>
    dsimp only [runOpS]
    exact Post.bind (runArithS_keep false r a b c) fun _ _ ↦ Post.pure trivial
  | set o k => dsimp only [runOpS]; used_keep
  | deref o1 o2 o3 mode => exact runOpS_deref_keep plan ks r o1 o2 o3 mode
  | jump oc od of => dsimp only [runOpS]; used_keep
  | keccak mo tail b8 cap out x flags =>
    exact runOpS_keccak_keep plan ks r mo tail b8 cap out x flags

/-- **A pass of `walk` keeps `Small`.** -/
theorem walkStepM_small {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} (hm : Small m)
    (hy : walkStepM plan ks m r = .ok y) : Small y.1 := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      have hs : Keep (stepAtS plan ks r : MachineM (M) (Run × Array KeccakState)) := by
        unfold stepAtS
        refine Post.bind (P := fun _ ↦ True) (Keep.foldlM (fun _ _ ↦ runHintS_keep _ _ _) _ _)
          fun _ _ ↦ ?_
        exact Post.bind (gGrowS_keep _) fun _ _ ↦ runOpS_keep _ _ _ _
      exact (hs m _ m' hm heq).1

end CellsSmall

/-! ## A segment -/

instance {T : Type} [GPowTable T] [SharedGPowTable T] : CellsSmall (SegMem T) where
  Small s := s.seg.used ≤ maxCells
  ensure {m c} h hc := by show max m.seg.used (c + 1) ≤ maxCells; omega
  written {m} c h := (SegMem.observe_seg_used m c).le.trans h
  get {m} c h := (SegMem.observe_seg_used m c).le.trans h
  read {m c} h hc := by show (m.read c).2.2.seg.used ≤ maxCells; rw [SegMem.read_seg_used]; omega
  put {m _ c v} h hc hp := by cases hp; show (m.put c v).seg.used ≤ maxCells; rw [SegMem.put_seg_used]; omega
  bump {m c} h hc := by show (m.bump c).2.seg.used ≤ maxCells; rw [SegMem.bump_seg_used]; omega
  derefCell {m _ a b} h ha hb hp := by
    cases hp
    have := SegMem.derefCell_seg_used m a b
    show (m.derefCell a b).seg.used ≤ maxCells
    omega
  row _ h := h
  gNote {m} k h := by show (m.gNote k).seg.used ≤ maxCells; unfold SegMem.gNote; split <;> exact h
  gGrow {m} k h := by show (m.gGrow k).seg.used ≤ maxCells; unfold SegMem.gGrow; split <;> exact h
  gPow {m} k h := by show (m.gPow k).2.seg.used ≤ maxCells; unfold SegMem.gPow; split <;> exact h
  gLogBelow {m} x b h := by
    show (m.gLogBelow x b).2.seg.used ≤ maxCells
    unfold SegMem.gLogBelow; split
    · exact h
    · split <;> exact h
  logLt {m x b k} h := by
    change (m.gLogBelow x b).1 = some k at h
    unfold SegMem.gLogBelow at h
    split at h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h; assumption
        · cases h

/-! ## The serial memory -/

section
variable {T : Type} {m m' : Execute.Mem T}

/-- **The serial memory covers and links only cells below `MAX_CELLS`.** -/
def _root_.ProverAsm.Model.Execute.Mem.Small (m : Execute.Mem T) : Prop := m.used ≤ maxCells ∧ ∀ c, ∀ p ∈ m.links c, p < maxCells

theorem mem_ensure_small (h : m.Small) {c : Nat} (hc : c < maxCells) : (m.ensure c).Small :=
  ⟨by rw [Execute.Mem.used_ensure]; exact max_le h.1 hc, by rw [Execute.Mem.links_ensure]; exact h.2⟩

theorem mem_store_small {c : Nat} {v : E} {b : Bool} (hm : m.Small) (hc : c < maxCells) (h : m.store c v = .ok (b, m')) : m'.Small := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    exact mem_ensure_small hm hc

theorem mem_spreadTo_small {v : E} : ∀ {ps todo todo' : List Nat} {m m' : Execute.Mem T}, m.Small → (∀ p ∈ ps, p < maxCells) →
    Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m') → m'.Small
  | [], _, _, _, _, hm, _, h => by cases h; exact hm
  | p :: ps, todo, todo', m, m', hm, hp, h => by
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i b m1 hst
      exact mem_spreadTo_small (mem_store_small hm (hp p List.mem_cons_self) hst) (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h

theorem mem_spreadLoop_small {v : E} : ∀ (n : Nat) {todo : List Nat} {m m' : Execute.Mem T}, m.Small → Execute.Mem.spreadLoop v n todo m = .ok m' → m'.Small
  | 0, _, _, _, hm, h => by cases h; exact hm
  | n + 1, todo, m, m', hm, h => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [Execute.Mem.spreadLoop_nil] at h; cases h; exact hm
    · rw [Execute.Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i todo1 m1 hst
        refine mem_spreadLoop_small n (mem_spreadTo_small (m := m.setLinks q []) ⟨hm.1, fun c p hp ↦ ?_⟩ (hm.2 q) hst) h
        rw [Execute.Mem.links_setLinks] at hp
        split at hp
        · cases hp
        · exact hm.2 c p hp

theorem mem_put_small {c : Nat} {v : E} (hm : m.Small) (hc : c < maxCells) (h : m.put c v = .ok m') : m'.Small := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b m1 hst
    have h1 := mem_store_small hm hc hst
    split at h
    · exact mem_spreadLoop_small _ h1 h
    · cases h; exact h1

theorem mem_linkTo_small {x y : Nat} (hm : m.Small) (hx : x < maxCells) (hy : y < maxCells) : (m.linkTo x y).Small := by
  have h := mem_ensure_small hm hx
  unfold Execute.Mem.linkTo
  dsimp only
  generalize hm1 : (if ((m.ensure x).cells x).state = .unwritten then
    (m.ensure x).setCell x { (m.ensure x).cells x with state := .linked } else m.ensure x) = m1
  have h1 : m1.Small := by subst hm1; split <;> exact h
  refine ⟨h1.1, fun c p hp ↦ ?_⟩
  rw [Execute.Mem.links_setLinks] at hp
  split at hp
  · rcases List.mem_append.1 hp with hp | hp
    · exact h1.2 _ p hp
    · rw [List.mem_singleton.1 hp]; exact hy
  · exact h1.2 c p hp

theorem mem_read_small {c : Nat} (hm : m.Small) (hc : c < maxCells) : (m.read c).2.2.Small := by
  have h := mem_ensure_small hm hc
  exact ⟨by rw [Execute.read_used]; exact h.1, by rw [Execute.read_links]; exact hm.2⟩

theorem mem_bump_small {c : Nat} (hm : m.Small) (hc : c < maxCells) : (m.bump c).2.Small := by
  have h := mem_ensure_small hm hc
  exact ⟨by rw [Execute.bump_used]; exact h.1, by rw [Execute.bump_links]; exact hm.2⟩

end

/-- **`g_log_below` gives an exponent below its bound**, on each table. -/
class LogLt (T : Type) [GPowTable T] : Prop where
  lt {t : T} {x : K} {b k : Nat} : (GPowTable.logBelow t x b).1 = some k → k < b

instance : LogLt Hints.GPow where
  lt {t x b k} h := by
    change (Hints.GPow.logBelow t x b).1 = some k at h
    rcases hl : t.lookup x with _ | j
    · rw [Hints.GPow.logBelow_of_lookup_none hl] at h
      exact of_decide_eq_true (Option.filter_eq_some_iff.1 (show (t.findBelow x b) = some k from h)).2
    · rw [Hints.GPow.logBelow_of_lookup_some hl] at h
      exact of_decide_eq_true (Option.filter_eq_some_iff.1 (show (some j).filter (fun n ↦ decide (n < b)) = some k from h)).2

instance {T : Type} [GPowTable T] [LogLt T] : CellsSmall (Execute.Mem T) where
  Small := Execute.Mem.Small
  ensure h hc := mem_ensure_small h hc
  written _ h := h
  get _ h := h
  read h hc := mem_read_small h hc
  put h hc hp := mem_put_small h hc hp
  bump h hc := mem_bump_small h hc
  derefCell {m m' a b} h ha hb hp := by
    change m.derefCell a b = .ok m' at hp
    unfold Execute.Mem.derefCell at hp
    split at hp
    · exact mem_put_small h hb hp
    · split at hp
      · exact mem_put_small h ha hp
      · cases hp
        exact mem_linkTo_small (mem_linkTo_small h ha hb) hb ha
  row _ h := h
  gNote _ h := h
  gGrow _ h := h
  gPow _ h := h
  gLogBelow _ _ h := h
  logLt h := LogLt.lt h


variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk keeps `used` at most `maxCells`.** -/
theorem segWalk_used {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y)))
    (hx : x.2.2.1.used ≤ maxCells) : y.2.2.1.used ≤ maxCells := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    refine ih ?_ hr
    have := CellsSmall.walkStepM_small (m := toSegMem _) hx hw
    rwa [← hz] at this

omit [SharedGPowTable T] in
/-- **`walk::<Mem>` keeps the serial memory's cells below `MAX_CELLS`.** -/
theorem memWalk_small [LogLt T] {plan : Plan} {stop : Stop} {x y : WalkState T} {b : Bool} (h : Walk (execInterp plan) stop x (.ok (b, y))) (hx : x.1.Small) : y.1.Small := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × WalkState T)) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih => exact ih (CellsSmall.walkStepM_small hx ((Execute.walkStep_eq_M _ _ _ _).trans hst)) hr

end

end ProverAsm.Model.Segments
