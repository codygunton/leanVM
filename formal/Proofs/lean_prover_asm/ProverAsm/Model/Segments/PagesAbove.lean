module

public import ProverAsm.Model.Segments.Stale.Runs
import ProverAsm.Heavy

/-!
# The pages of a run with segments, from above

A dispatch reserves the pages up to iteration `n-1`'s predicted heap (`reach`), before its segments run. Two facts bound them by the cells that the run covers:

- a merged dispatch leaves `next_free` at `reach`: that is where its last segment ended;
- `next_free` is never above the cells covered: an allocation covers the cells that it gives out (`Mem.ensure`).

**`loops_pages`**: a run with segments that halts has at most one page more than its covered cells fill. The number of threads and of dispatches is not in the bound.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable LawfulGPowTable Preserves Fault RHint maxIndex page OkP okP_pure okP_throw okP_any okP_bind runHint allocate hintStep)

@[expose] public section

/-- **No page above the one of cell `R`, or the one after the last cell covered.** -/
def PagesTo {T : Type} (R : Nat) (m : Mem T) : Prop := m.pages ≤ max R m.used / page + 1

end

public section

variable {T : Type} {R : Nat} {m m' : Mem T}

/-! ## The operations of the memory -/

private theorem PagesTo.ensure (h : PagesTo R m) (c : Nat) : PagesTo R (m.ensure c) := by
  unfold PagesTo at h ⊢
  unfold Execute.Mem.ensure
  split
  · rename_i hc
    show max m.pages (c / page + 1) ≤ max R (c + 1) / page + 1
    have h1 : max R m.used / page ≤ max R (c + 1) / page := Nat.div_le_div_right (by omega)
    have h2 : c / page ≤ max R (c + 1) / page := Nat.div_le_div_right (by omega)
    omega
  · exact h

private theorem PagesTo.put {c : Nat} {v : E} (h : PagesTo R m) (hp : m.put c v = .ok m') : PagesTo R m' :=
  Stale.put_induct (P := PagesTo R) (fun _ c _ h ↦ h.ensure c) (fun _ _ _ h ↦ h) h hp

private theorem PagesTo.linkTo (h : PagesTo R m) (x y : Nat) : PagesTo R (m.linkTo x y) := by
  have h1 := h.ensure x
  unfold Execute.Mem.linkTo
  dsimp only
  split <;> exact h1

private theorem PagesTo.derefCell {a b : Nat} (h : PagesTo R m) (hs : m.derefCell a b = .ok m') : PagesTo R m' := by
  rcases Stale.derefCell_cases hs with ⟨-, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, rfl⟩
  · exact h.put hs
  · exact h.put hs
  · exact (h.linkTo a b).linkTo b a

private theorem pagesTo_preserves [GPowTable T] : Preserves (M := Mem T) (PagesTo R) where
  ensure _ c h := h.ensure c
  written _ _ h := h
  get _ _ h := h
  read _ c h := by
    have h1 := h.ensure c
    show (Mem.read _ c).2.2.pages ≤ max R (Mem.read _ c).2.2.used / _ + 1
    rw [Execute.read_pages, Execute.read_used]
    exact h1
  put _ _ _ _ h hs := h.put hs
  bump _ c h := by
    have h1 := h.ensure c
    show (Mem.bump _ c).2.pages ≤ max R (Mem.bump _ c).2.used / _ + 1
    rw [Execute.bump_pages, Execute.bump_used]
    exact h1
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-! ## `next_free` and the cells covered -/

private theorem used_ensure_le (m : Mem T) (c : Nat) : m.used ≤ (m.ensure c).used := by
  rw [Execute.Mem.used_ensure]; exact le_max_left _ _

private theorem covered_preserves [GPowTable T] (N : Nat) : Preserves (M := Mem T) fun m ↦ N ≤ m.used where
  ensure m c h := h.trans (used_ensure_le m c)
  written _ _ h := h
  get _ _ h := h
  read m c h := by
    show N ≤ (Mem.read _ c).2.2.used
    rw [Execute.read_used]
    exact h.trans (used_ensure_le m c)
  put _ _ _ _ h hs := h.trans (Stale.put_used_le hs)
  bump m c h := by
    show N ≤ (Mem.bump _ c).2.used
    rw [Execute.bump_used]
    exact h.trans (used_ensure_le m c)
  derefCell m a b m' h hs := by
    rcases Stale.derefCell_cases (m := m) hs with ⟨-, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, rfl⟩
    · exact h.trans (Stale.put_used_le hs)
    · exact h.trans (Stale.put_used_le hs)
    · rw [(Stale.link_spec m a b).2.2.2.2.2.2]
      exact h.trans (by omega)
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

variable [GPowTable T]

/-- An allocation covers the cells up to the new `next_free`, if it gives out any. -/
private theorem allocate_covers (m : Mem T) (r : Run) (ptr size : Nat) :
    OkP (fun y : Mem T × Run ↦ y.2.nextFree = r.nextFree ∨ y.2.nextFree ≤ y.1.used) (allocate m r ptr size) := by
  unfold allocate
  have hrun : OkP (fun nf ↦ nf = r.nextFree + size) (Execute.runAt r.nextFree size 0) := by
    unfold Execute.runAt
    split
    · exact okP_pure rfl
    · exact okP_throw _
  refine okP_bind (okP_any _) fun c _ ↦ okP_bind hrun fun nf hnf ↦ ?_
  dsimp only
  intro y hy
  simp only [bind, Except.bind] at hy
  split at hy
  · cases hy
  · rename_i m1 hp
    cases hy
    have h1 := Stale.put_used_le hp
    split at h1
    · rw [Execute.Mem.used_ensure] at h1
      exact .inr (show nf ≤ m1.used by omega)
    · exact .inl (show nf = r.nextFree by omega)

/-- A hint leaves `next_free`, or it is an allocation, which covers the cells up to it. -/
private theorem hint_nextFree (m : Mem T) (r : Run) (h : RHint) (sid : Nat) :
    OkP (fun y : Mem T × Run ↦ y.2.nextFree = r.nextFree ∨ y.2.nextFree ≤ y.1.used) (runHint m r h sid) := by
  cases h
  all_goals
    unfold runHint
    repeat' (first
      | with_reducible exact okP_throw _
      | with_reducible exact allocate_covers _ _ _ _
      | with_reducible exact okP_pure (.inl rfl)
      | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
      | split
      | dsimp only)

private theorem hint_covers {r r' : Run} {h : RHint} {sid : Nat} (hs : runHint m r h sid = .ok (m', r')) (hr : r.nextFree ≤ m.used) : r'.nextFree ≤ m'.used := by
  have h1 := hint_nextFree m r h sid (m', r') hs
  have h3 := congrArg (Except.map Prod.swap) hs
  rw [← Execute.runHint_eq_M] at h3
  have h2 : r.nextFree ≤ m'.used := Execute.runHintS_pres (covered_preserves r.nextFree) r h sid m r' m' hr h3
  exact h1.elim (fun h ↦ h.trans_le h2) id

private theorem hints_cover : ∀ {hs : List (RHint × Nat)} {m : Mem T} {r : Run} {m' : Mem T} {r' : Run}, hs.foldlM hintStep (m, r) = .ok (m', r') → r.nextFree ≤ m.used → r'.nextFree ≤ m'.used
  | [], _, _, _, _, h, hr => by cases h; exact hr
  | x :: xs, m, r, m', r', h, hr => by
    rw [List.foldlM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      exact hints_cover (m := p.1) (r := p.2) h (hint_covers (m' := p.1) (r' := p.2) hp hr)

/-- **A pass of the walk keeps `next_free` within the cells covered.** -/
private theorem walkStep_covers [LawfulGPowTable T] {plan : Plan} {ks ks' : Array KeccakState} {r r' : Run} (h : Execute.walkStep plan ks m r = .ok (m', r', ks')) (hr : r.nextFree ≤ m.used) :
    r'.nextFree ≤ m'.used := by
  unfold Execute.walkStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i m1 r1 ks1 hp
      cases h
      rw [Execute.stepAt_eq] at hp
      simp only [bind, Except.bind] at hp
      split at hp
      · cases hp
      · rename_i q hq
        have h1 := hints_cover (m' := q.1) (r' := q.2) hq hr
        have h2 := ((Execute.arms T).opFrame hp).2.1
        show r1.nextFree ≤ _
        rw [h2]
        have h3 := congrArg (Except.map fun y ↦ ((y.2.1, y.2.2), y.1)) hp
        rw [← Execute.runOp_eq_M] at h3
        exact Execute.runOpS_pres (covered_preserves q.2.nextFree) plan ks _ _ _ _ _ (show _ ≤ (q.1.gGrow _).used from h1) h3

/-! ## The serial pieces -/

/-- **What the serial walk keeps**: at most one page more than the covered cells fill, and `next_free` within them. -/
@[expose] def Filled {T : Type} (s : WalkState T) : Prop := PagesTo 0 s.1 ∧ s.2.1.nextFree ≤ s.1.used

theorem Filled.reaches [LawfulGPowTable T] {plan : Plan} {s t : WalkState T} (hs : Filled s) (h : Reaches (execInterp plan) s t) : Filled t := by
  refine ⟨reaches_pres pagesTo_preserves h hs.1, ?_⟩
  replace hs := hs.2
  induction h with
  | refl => exact hs
  | step _ hst _ ih => exact ih (walkStep_covers hst hs)

/-- `execute_once` starts so. -/
theorem startMem_filled {plan : Plan} {v0 v1 : E} (h : startMem T plan (v0, v1) = .ok m) : Filled (m, run0 plan, #[]) := by
  unfold startMem at h
  rcases h0 : (initMem T plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := Execute.mapError_eq_ok h
  have hn : PagesTo 0 (Mem.new (GPowTable.new (max (plan.prog.size + 2) plan.mainFrame) : T)) := Nat.zero_le _
  refine ⟨((hn.ensure _).put h0).put h1, ?_⟩
  refine le_trans ?_ ((Stale.put_used_le h0).trans (Stale.put_used_le h1))
  show plan.mainFrame ≤ (Mem.ensure _ _).used
  rw [Execute.Mem.used_ensure]
  omega

/-- The bound at a serial state. -/
theorem Filled.pages_le {T : Type} {s : WalkState T} (h : Filled s) : s.1.pages ≤ s.1.used / page + 1 := by
  have h1 := h.1
  unfold PagesTo at h1
  rwa [Nat.zero_max] at h1

/-! ## A dispatch -/

omit [GPowTable T] in
private theorem PagesTo.replay {skip : Nat → Bool} {ev : Event} (h : PagesTo R m) (hr : Segments.replay skip m ev = some m') : PagesTo R m' := by
  have opt : ∀ {x : Except Fault (Mem T)}, x.toOption = some m' → x = .ok m' := fun {x} hx ↦ by
    cases x with
    | error => cases hx
    | ok => cases hx; rfl
  unfold Segments.replay at hr
  split at hr
  · split at hr
    · cases hr; exact h
    · exact h.put (opt hr)
  · split at hr
    · exact h.derefCell (opt hr)
    · cases hr
    · split at hr
      · cases hr; exact h
      · cases hr
  · split at hr
    · cases hr; exact h
    · cases hr

omit [GPowTable T] in
private theorem PagesTo.events {skip : Nat → Bool} : ∀ {evs : List Event} {m : Mem T}, PagesTo R m → evs.foldlM (Segments.replay skip) m = some m' → PagesTo R m'
  | [], _, h, hr => by cases hr; exact h
  | ev :: evs, m, h, hr => by
    rw [List.foldlM_cons] at hr
    cases h1 : Segments.replay skip m ev with
    | none => rw [h1] at hr; cases hr
    | some m1 => rw [h1] at hr; exact (h.replay h1).events hr

omit [GPowTable T] in
private theorem PagesTo.counts {skip : Nat → Bool} {ov : Nat → Option Over} : ∀ {l : List Nat} {m : Mem T}, PagesTo R m → PagesTo R (l.foldl (putCount skip ov) m)
  | [], _, h => h
  | c :: l, m, h => by
    rw [List.foldl_cons]
    refine PagesTo.counts ?_
    rcases hc : putCountN skip ov c with _ | k
    · rw [putCount_of_none skip ov hc]; exact h
    · rw [putCount_of_some skip ov hc]; exact h.ensure c

omit [GPowTable T] in
/-- A merge covers cells, and reserves no page but theirs. It leaves `next_free` where its segment was to stop. -/
private theorem segMerge_pages {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat} {last : Bool} (h : segMerge s g p b last = some s') (hs : PagesTo R s.1) :
    PagesTo R s'.1 ∧ s'.2.1.nextFree = (p.start b).nextFree := by
  obtain ⟨m1, h1, -, -, -, -, -, rfl⟩ := segMerge_some h
  refine ⟨?_, rfl⟩
  have h0 : PagesTo R (mergeMem0 s.1 g.2.1) := by
    show PagesTo R (mergeUsed s.1 g.2.1)
    unfold mergeUsed
    split
    · exact hs.ensure _
    · exact hs
  exact (h0.events h1).counts

private theorem mergeAll_pages [SharedGPowTable T] {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} : ∀ {gs : List SegOut} {c : Nat} {s s' : WalkState T},
    mergeAll (segMachine plan) p bs segs c s gs = some s' → PagesTo R s.1 → PagesTo R s'.1 ∧ (gs ≠ [] → s'.2.1.nextFree = (p.start (bs.getD (c + gs.length) 0)).nextFree)
  | [], _, _, _, h, hs => by cases h; exact ⟨hs, fun h ↦ absurd rfl h⟩
  | g :: gs, c, s, s', h, hs => by
    unfold mergeAll at h
    cases hg : (segMachine plan).merge s g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with
    | none => rw [hg] at h; cases h
    | some s1 =>
      rw [hg] at h
      obtain ⟨h1, h2⟩ := segMerge_pages (R := R) hg hs
      obtain ⟨h3, h4⟩ := mergeAll_pages (gs := gs) h h1
      refine ⟨h3, fun _ ↦ ?_⟩
      rcases gs with _ | ⟨g', gs⟩
      · cases h; exact h2
      · rw [h4 (by simp), show c + 1 + (g' :: gs).length = c + (g :: g' :: gs).length by simp only [List.length_cons]; omega]

/-- **A merged dispatch leaves `next_free` at `reach`**, and no page above the one of `reach`, or the one after the last cell covered. -/
private theorem dispatch_pages [SharedGPowTable T] {plan : Plan} {threads n : Nat} {p : Prediction Arg} {v w : WalkState T} (hq : DispatchReady plan threads p n v)
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) ((execDriver plan).prepare v (reach p n)) (some w)) (hv : PagesTo 0 v.1) :
    PagesTo (reach p n) w.1 ∧ w.2.1.nextFree = reach p n := by
  obtain ⟨hs2, hn⟩ := hq.segs
  generalize hx : (some w : Option (WalkState T)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hrs =>
    cases hm : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) ((bounds n (segmentCount n threads)).length - 1) 0 s' gs with
    | none => rw [hm] at hx; cases hx
    | some m2 =>
      rw [hm] at hx
      cases hx
      have hlen : gs.length = segmentCount n threads := by
        have := RunSegs.length hrs
        rw [bounds_length] at this
        omega
      obtain ⟨-, hoff, -⟩ := runSegs_get hrs
      have h0 : PagesTo (reach p n) s'.1 := by
        have e1 : s'.1.pages = max v.1.pages (reach p n / page + 1) := (congrArg (fun m : Mem T ↦ m.pages) hoff.2 :)
        have e2 : s'.1.used = v.1.used := (congrArg (fun m : Mem T ↦ m.used) hoff.2 :)
        unfold PagesTo at hv ⊢
        rw [e1, e2]
        have h1 : max 0 v.1.used / page ≤ max (reach p n) v.1.used / page := Nat.div_le_div_right (by omega)
        have h2 : reach p n / page ≤ max (reach p n) v.1.used / page := Nat.div_le_div_right (by omega)
        omega
      obtain ⟨h1, h2⟩ := mergeAll_pages hm h0
      refine ⟨h1, (h2 fun h ↦ by rw [h] at hlen; simp at hlen; omega).trans ?_⟩
      rw [Nat.zero_add, hlen, bounds_getD le_rfl, bound_last (by omega) hn]
      unfold reach Prediction.start
      rw [show n - 1 - 2 = n - 3 from rfl]

/-! ## The run -/

/-- **A run with segments that halts has at most one page more than its covered cells fill.** -/
theorem loops_pages {plan : Plan} (hsz : plan.prog.size + 1 < maxIndex) (prog : LeanIsaProgram) (C : Exec.Ctx) {threads : Nat} {s y : WalkState GPow} {rows : List Trace.CountRow}
    (h : LoopsRows plan prog threads s y rows) : Stale.Good s.1 → s.1.g.Inv → Stale.RunOk s.2.1 → Filled s → y.1.pages ≤ y.1.used / page + 1 := by
  have piece : ∀ {s t : WalkState GPow}, Reaches (execInterp plan) s t → Stale.Good s.1 → s.1.g.Inv → Stale.RunOk s.2.1 → Filled s →
      Stale.Good t.1 ∧ t.1.g.Inv ∧ Stale.RunOk t.2.1 ∧ Filled t := fun h a b c d ↦
    let ⟨h1, h2⟩ := Stale.reaches_table hsz h b c
    ⟨Stale.reaches_good h a, h1, h2, d.reaches h⟩
  induction h with
  | done hw => exact fun a b c d ↦ (piece (walk_reaches hw) a b c d).2.2.2.pages_le
  | brk hw _ hq =>
    intro a b c d
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    exact (piece (Reaches.trans hw.reaches (walk_reaches hq')) a b c d).2.2.2.pages_le
  | cont hw _ _ hrr _ ih =>
    intro a b c d
    obtain ⟨a, b, c, d⟩ := piece (Reaches.trans hw.reaches hrr.reaches) a b c d
    exact ih a b c d
  | dispatch hw _ hq hrr hd hrs hsr _ ih =>
    intro a b c d
    obtain ⟨a, b, c, d⟩ := piece (Reaches.trans hw.reaches hrr.reaches) a b c d
    obtain ⟨t, h4, h5, h6⟩ := Stale.dispatch_stale hsz prog C a b c (ready_of_prep hq) hd hrs hsr
    obtain ⟨-, -, c', d'⟩ := piece h4.reaches a b c d
    obtain ⟨h7, h8⟩ := dispatch_pages (ready_of_prep hq) hd d.1
    refine ih h5.goodN h5.tableN (by rw [h6]; exact c') ⟨?_, ?_⟩
    · have h9 := d'.2
      rw [← h6, h8, h5.used] at h9
      unfold PagesTo at h7 ⊢
      rwa [Nat.zero_max, ← Nat.max_eq_right h9]
    · rw [h6, ← h5.used]
      exact d'.2

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.startMem_filled
#guard_axioms ProverAsm.Model.Segments.loops_pages
