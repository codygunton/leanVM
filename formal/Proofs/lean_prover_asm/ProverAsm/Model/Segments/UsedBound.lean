module

public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store

/-!
# A segment covers cells below `MAX_CELLS`

`Segment::ensure` raises `used` past a cell (`segments.rs:631`), which the walk names through
`run_at` or as a logarithm below `MAX_CELLS`. So a segment's `used` stays at most `maxCells`
(`segWalk_used`): the merge's `m.ensure(seg.used - 1)` (`segments.rs:410`) is of a `u32` cell.

`Post x Q`: from `used ≤ maxCells`, where `x` succeeds, `used ≤ maxCells`, and its result is in `Q`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Run Cell ExecError GPowTable MachineM Fault Op RHint
  maxCells runAt cellAt Stream popStream keccakCells cellParts walkStepM stepAtS runOpS runHintS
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

namespace SegUsed

variable {T : Type} [GPowTable T] [SharedGPowTable T] {α β γ : Type}

/-! ## Computations that keep `used` at most `maxCells` -/

/-- From `used ≤ maxCells`, where `x` succeeds, `used ≤ maxCells` and the result in `Q`. -/
def Post (x : MachineM (SegMem T) α) (Q : α → Prop) : Prop :=
  ∀ m a m', m.seg.used ≤ maxCells → x m = .ok (a, m') → m'.seg.used ≤ maxCells ∧ Q a

/-- No fact of the result. -/
abbrev Keep (x : MachineM (SegMem T) α) : Prop := Post x fun _ ↦ True

variable {P : α → Prop} {Q : β → Prop}

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.mono {P' : α → Prop} {x : MachineM (SegMem T) α} (h : Post x P)
    (hP : ∀ a, P a → P' a) : Post x P' :=
  fun m a m' hm hx ↦ (h m a m' hm hx).imp_right (hP a)

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.keep {x : MachineM (SegMem T) α} (h : Post x P) : Keep x := h.mono fun _ _ ↦ trivial

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.pure {a : α} (h : P a) : Post (Pure.pure a : MachineM (SegMem T) α) P := by
  intro m _ m' hm hx; cases hx; exact ⟨hm, h⟩

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.pure_bind {a : α} {f : α → MachineM (SegMem T) β} (h : Post (f a) Q) :
    Post ((Pure.pure a : MachineM (SegMem T) α) >>= f) Q := by
  rw [LawfulMonad.pure_bind]
  exact h

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.throw (e : Fault) : Post (MonadExcept.throw e : MachineM (SegMem T) α) P := by
  intro _ _ _ _ h; cases h

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.lift {x : Except Fault α} (h : ∀ a, x = .ok a → P a) :
    Post (MonadLiftT.monadLift x : MachineM (SegMem T) α) P := by
  intro m a m' hm hx
  cases x with
  | error => cases hx
  | ok => cases hx; exact ⟨hm, h _ rfl⟩

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.bind {x : MachineM (SegMem T) α} {f : α → MachineM (SegMem T) β} (hx : Post x P)
    (hf : ∀ a, P a → Post (f a) Q) : Post (x >>= f) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    obtain ⟨h1, h2⟩ := hx m p.1 p.2 hm hxm
    exact hf p.1 h2 p.2 b m' h1 h

omit [GPowTable T] [SharedGPowTable T] in
theorem Post.map {x : MachineM (SegMem T) α} {f : α → β} (hx : Post x P)
    (hf : ∀ a, P a → Q (f a)) : Post (f <$> x) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.map_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    cases h
    exact (hx m p.1 p.2 hm hxm).imp_right (hf p.1)

omit [GPowTable T] [SharedGPowTable T] in
theorem Keep.forM {f : γ → MachineM (SegMem T) PUnit} : ∀ (l : List γ),
    (∀ a ∈ l, Keep (f a)) → Keep (l.forM f)
  | [], _ => Post.pure trivial
  | a :: l, h => Post.bind (h a List.mem_cons_self) fun _ _ ↦
      Keep.forM l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

omit [GPowTable T] [SharedGPowTable T] in
theorem Keep.foldlM {f : β → γ → MachineM (SegMem T) β} (hf : ∀ b a, Keep (f b a)) :
    ∀ (l : List γ) (b : β), Keep (l.foldlM f b)
  | [], _ => Post.pure trivial
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact Post.bind (hf b a) fun _ _ ↦ Keep.foldlM hf l _

omit [GPowTable T] [SharedGPowTable T] in
theorem Keep.mapM {f : γ → MachineM (SegMem T) β} (hf : ∀ a, Keep (f a)) :
    ∀ l : List γ, Keep (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact Post.pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact Post.bind (hf a) fun _ _ ↦ Post.bind (Keep.mapM hf l) fun _ _ ↦ Post.pure trivial

/-! ## The operations -/

omit [GPowTable T] [SharedGPowTable T] in
/-- A step that keeps `used`. -/
theorem keep_same {x : MachineM (SegMem T) α}
    (h : ∀ m a m', x m = .ok (a, m') → m'.seg.used = m.seg.used) : Keep x :=
  fun m a m' hm hx ↦ ⟨by rw [h m a m' hx]; exact hm, trivial⟩

theorem ensureS_keep {c : Nat} (hc : c < maxCells) : Keep (ensureS c : MachineM (SegMem T) Unit) := by
  intro m _ m' hm h
  cases h
  refine ⟨?_, trivial⟩
  show max m.seg.used (c + 1) ≤ maxCells
  omega

theorem writtenS_keep (c : Nat) : Keep (writtenS c : MachineM (SegMem T) Bool) :=
  keep_same fun m a m' h ↦ by
    have h2 : m' = (Execute.Machine.written m c).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [h2]
    exact SegMem.observe_seg_used m c

theorem getS_keep (c : Nat) : Keep (getS c : MachineM (SegMem T) E) :=
  keep_same fun m a m' h ↦ by
    have h2 : m' = (Execute.Machine.get m c).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [h2]
    exact SegMem.observe_seg_used m c

theorem readS_keep {c : Nat} (hc : c < maxCells) : Keep (readS c : MachineM (SegMem T) E) := by
  intro m _ m' hm h
  have h2 : m' = (m.read c).2.2 := (congrArg Prod.snd (Except.ok.inj h)).symm
  rw [h2, SegMem.read_seg_used]
  exact ⟨by omega, trivial⟩

theorem putS_keep {c : Nat} (hc : c < maxCells) (v : E) :
    Keep (putS c v : MachineM (SegMem T) Unit) := by
  intro m _ m' hm h
  have h2 : m' = m.put c v := (congrArg Prod.snd (Except.ok.inj h)).symm
  rw [h2, SegMem.put_seg_used]
  exact ⟨by omega, trivial⟩

theorem bumpS_keep {c : Nat} (hc : c < maxCells) : Keep (bumpS c : MachineM (SegMem T) Unit) := by
  intro m _ m' hm h
  have h2 : m' = (m.bump c).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
  rw [h2, SegMem.bump_seg_used]
  exact ⟨by omega, trivial⟩

theorem derefCellS_keep {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) :
    Keep (derefCellS a b : MachineM (SegMem T) Unit) := by
  intro m _ m' hm h
  have h2 : m' = m.derefCell a b := (congrArg Prod.snd (Except.ok.inj h)).symm
  have := SegMem.derefCell_seg_used m a b
  rw [h2]
  exact ⟨by omega, trivial⟩

theorem rowS_keep (t : Nat) : Keep (rowS t : MachineM (SegMem T) Unit) :=
  keep_same fun _ _ _ h ↦ by cases h; rfl

theorem gNote_used (m : SegMem T) (k : Nat) : (m.gNote k).seg.used = m.seg.used := by
  unfold SegMem.gNote; split <;> rfl

omit [GPowTable T] in
theorem gGrow_used (m : SegMem T) (k : Nat) : (m.gGrow k).seg.used = m.seg.used := by
  unfold SegMem.gGrow; split <;> rfl

theorem gPow_used (m : SegMem T) (k : Nat) : (m.gPow k).2.seg.used = m.seg.used := by
  unfold SegMem.gPow; split <;> rfl

theorem gNoteS_keep (k : Nat) : Keep (gNoteS k : MachineM (SegMem T) Unit) :=
  keep_same fun m _ _ h ↦ by cases h; exact gNote_used m k

theorem gGrowS_keep (k : Nat) : Keep (gGrowS k : MachineM (SegMem T) Unit) :=
  keep_same fun m _ _ h ↦ by cases h; exact gGrow_used m k

theorem gNotePowS_keep (k : Nat) : Keep (gNotePowS k : MachineM (SegMem T) K) :=
  keep_same fun m _ m' h ↦ by
    have h2 : m' = ((m.gNote k).gPow k).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [h2, gPow_used, gNote_used]

theorem gGrowPowS_keep (k : Nat) : Keep (gGrowPowS k : MachineM (SegMem T) K) :=
  keep_same fun m _ m' h ↦ by
    have h2 : m' = ((m.gGrow k).gPow k).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [h2, gPow_used, gGrow_used]

/-- `g_log_below` gives an exponent below its bound. -/
theorem gLogBelowS_post (x : K) (bnd : Nat) :
    Post (gLogBelowS x bnd : MachineM (SegMem T) (Option Nat)) fun o ↦ ∀ k, o = some k → k < bnd := by
  intro m a m' hm h
  have h1 : a = (m.gLogBelow x bnd).1 := (congrArg Prod.fst (Except.ok.inj h)).symm
  have h2 : m' = (m.gLogBelow x bnd).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
  subst h1 h2
  unfold SegMem.gLogBelow
  split
  · refine ⟨hm, fun k hk ↦ ?_⟩
    dsimp only at hk
    split at hk
    · cases hk; assumption
    · cases hk
  · split
    · exact ⟨hm, fun k hk ↦ by cases hk⟩
    · refine ⟨hm, fun k hk ↦ ?_⟩
      dsimp only at hk
      split at hk
      · cases hk; assumption
      · cases hk

theorem gLogOrS_post (x : K) (bnd : Nat) (f : Fault) :
    Post (gLogOrS x bnd f : MachineM (SegMem T) Nat) (· < bnd) := by
  unfold gLogOrS
  refine Post.bind (gLogBelowS_post x bnd) fun o ho ↦ ?_
  cases o with
  | none => exact Post.throw _
  | some k => exact Post.pure (ho k rfl)

theorem putCountedS_keep {c : Nat} (hc : c < maxCells) (v : E) :
    Keep (putCountedS c v : MachineM (SegMem T) Unit) :=
  Post.bind (putS_keep hc v) fun _ _ ↦ bumpS_keep hc

/-! ## The runs of cells -/

theorem runAt_ok {b o len a : Nat} (h : runAt b o len = .ok a) : a + len ≤ maxCells := by
  unfold runAt at h
  split at h
  · cases h; assumption
  · cases h

theorem cellAt_ok {b o a : Nat} (h : cellAt b o = .ok a) : a < maxCells := runAt_ok h

omit [GPowTable T] [SharedGPowTable T] in
theorem runAt_post (b o len : Nat) :
    Post (MonadLiftT.monadLift (runAt b o len) : MachineM (SegMem T) Nat) (· + len ≤ maxCells) :=
  Post.lift fun _ h ↦ runAt_ok h

omit [GPowTable T] [SharedGPowTable T] in
theorem cellAt_post (b o : Nat) :
    Post (MonadLiftT.monadLift (cellAt b o) : MachineM (SegMem T) Nat) (· < maxCells) :=
  Post.lift fun _ h ↦ cellAt_ok h

omit [GPowTable T] [SharedGPowTable T] in
theorem lift_keep (x : Except Fault α) : Keep (MonadLiftT.monadLift x : MachineM (SegMem T) α) :=
  Post.lift fun _ _ ↦ trivial

theorem heapBaseS_keep (c : Nat) : Keep (heapBaseS c : MachineM (SegMem T) Nat) := by
  unfold heapBaseS
  exact Post.bind (getS_keep c) fun _ _ ↦ Post.bind (lift_keep _) fun _ _ ↦ (gLogOrS_post _ _ _).keep

theorem bitsBaseS_post (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    Post (bitsBaseS fp d len : MachineM (SegMem T) Nat) (· + len ≤ maxCells) := by
  unfold bitsBaseS
  split
  · exact runAt_post _ _ _
  · exact Post.bind (cellAt_post _ _) fun _ _ ↦ Post.bind (heapBaseS_keep _) fun _ _ ↦
      runAt_post _ _ _

theorem putRunS_keep {b : Nat} {vs : List E} (h : b + vs.length ≤ maxCells) :
    Keep (putRunS b vs : MachineM (SegMem T) Unit) := by
  unfold putRunS
  refine Keep.forM _ fun x hx ↦ ?_
  obtain ⟨v, k⟩ := x
  have hk : k < vs.length := by
    have := (List.mem_zipIdx hx).2.1
    omega
  exact putS_keep (by omega) v

theorem putEachS_keep {b n : Nat} (f : Nat → E) (h : b + n ≤ maxCells) :
    Keep (putEachS b n f : MachineM (SegMem T) Unit) := by
  unfold putEachS
  refine Keep.forM _ fun j hj ↦ ?_
  have := List.mem_range.mp hj
  exact putS_keep (by omega) _

theorem allocateS_keep (r : Run) (ptr size : Nat) :
    Keep (allocateS r ptr size : MachineM (SegMem T) Run) := by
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
    Keep (log2CeilWordS b nbits : MachineM (SegMem T) Nat) := by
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

/-- **A hint keeps `used` at most `maxCells`.** -/
theorem runHintS_keep (r : Run) (h : RHint) (sid : Nat) :
    Keep (runHintS r h sid : MachineM (SegMem T) Run) := by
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
    Keep (runArithS isXor r a b c : MachineM (SegMem T) Run) := by
  unfold runArithS
  used_keep

theorem keccakReadsS_keep : ∀ (cs : List Nat), (∀ c ∈ cs, c < maxCells) →
    Keep (keccakReadsS cs : MachineM (SegMem T) (List (K × K)))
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
    Keep (keccakWriteS base flags output : MachineM (SegMem T) Unit) := by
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
      MachineM (SegMem T) (Run × Array KeccakState)) := by
  cases mode <;> (dsimp only [runOpS]; used_keep)

theorem runOpS_keccak_keep (plan : Plan) (ks : Array KeccakState) (r : Run) (mo : Vector Nat 4)
    (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags) :
    Keep (runOpS plan ks r (.keccak mo tail b8 cap out x flags) :
      MachineM (SegMem T) (Run × Array KeccakState)) := by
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

/-- **An instruction keeps `used` at most `maxCells`.** -/
theorem runOpS_keep (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    Keep (runOpS plan ks r op : MachineM (SegMem T) (Run × Array KeccakState)) := by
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

/-- **A pass of the segment's walk keeps `used` at most `maxCells`.** -/
theorem walkStepM_used {plan : Plan} {ks : Array KeccakState} {m : SegMem T} {r : Run}
    {y : SegMem T × Run × Array KeccakState} (hm : m.seg.used ≤ maxCells)
    (hy : walkStepM plan ks m r = .ok y) : y.1.seg.used ≤ maxCells := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      have hs : Keep (stepAtS plan ks r : MachineM (SegMem T) (Run × Array KeccakState)) := by
        unfold stepAtS
        refine Post.bind (P := fun _ ↦ True) (Keep.foldlM (fun _ _ ↦ runHintS_keep _ _ _) _ _)
          fun _ _ ↦ ?_
        exact Post.bind (gGrowS_keep _) fun _ _ ↦ runOpS_keep _ _ _ _
      exact (hs m _ m' hm heq).1

end SegUsed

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
    have := SegUsed.walkStepM_used (m := toSegMem _) hx hw
    rwa [← hz] at this

end

end ProverAsm.Model.Segments
