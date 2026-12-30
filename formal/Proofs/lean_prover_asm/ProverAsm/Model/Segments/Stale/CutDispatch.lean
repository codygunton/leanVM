module

public import ProverAsm.Model.Segments.Stale.CutRun
public import ProverAsm.Model.Segments.DispatchRows
import ProverAsm.Heavy

/-!
# A merged dispatch from a memory with stale links

**`dispatch_stale`**: from a state `v` that the serial walk reaches, unwritten reads or not, a merged dispatch leaves the state that a serial piece from `v` leaves, but for the order
of the live links and the stale links that no store meets, and its rows made serial are that piece's.

The dispatch from `cut v`, which the statement's run tracks, merges too (`cut_merges`), and is a serial piece (`dispatch_countRows_edges`). That piece is one from `v`
(`reachRows_twin`): no store of it meets a stale link of `v` with another word, for the merges from `v` met them (`Mrg.keep`).
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Cell CellState Plan Run WalkState GPowTable LawfulGPowTable ExecError maxIndex MemRel StRelG walkStepM_pres walkStep_eq_M Preserves)

public section

/-! ## The links that a serial piece keeps -/

section Links

variable {T : Type} [GPowTable T]

/-- Each operation leaves the links of a cell that it leaves unwritten. -/
private theorem links_preserves (v : Mem T) : Preserves (M := Mem T) fun m ↦ Good m ∧ ∀ x y, y ∈ v.links x → ¬ Wr m x → y ∈ m.links x := by
  have hput : ∀ {m m' : Mem T} {c : Nat} {e : E}, (Good m ∧ ∀ x y, y ∈ v.links x → ¬ Wr m x → y ∈ m.links x) → m.put c e = .ok m' →
      ∀ x y, y ∈ v.links x → ¬ Wr m' x → y ∈ m'.links x := fun h hp x y hy hx ↦ by
    rw [(put_spec h.1.within trivial hp).2.2.1 x hx]
    exact h.2 x y hy fun h1 ↦ hx (put_wr h.1.within trivial hp h1).1
  exact {
    ensure := fun _ c h ↦ ⟨h.1.ensure c, fun x y hy hx ↦ by
      show y ∈ (Mem.ensure _ c).links x
      rw [Execute.Mem.links_ensure]
      refine h.2 x y hy fun h1 ↦ hx ?_
      show ((Mem.ensure _ c).cells x).state = _
      rw [Execute.Mem.cells_ensure]
      exact h1⟩
    written := fun _ _ h ↦ h
    get := fun _ _ h ↦ h
    read := fun m c h ↦ ⟨h.1.read c, fun x y hy hx ↦ by
      show y ∈ (Mem.read m c).2.2.links x
      rw [Execute.read_links]
      refine h.2 x y hy fun h1 ↦ hx ?_
      show ((Mem.read m c).2.2.cells x).state = _
      rw [Execute.read_cells]
      split
      · rfl
      · exact h1⟩
    put := fun _ _ _ _ h hs ↦ ⟨h.1.put hs, hput h hs⟩
    bump := fun m c h ↦ ⟨h.1.bump c, fun x y hy hx ↦ by
      show y ∈ (Mem.bump m c).2.links x
      rw [Execute.bump_links]
      refine h.2 x y hy fun h1 ↦ hx ?_
      show ((Mem.bump m c).2.cells x).state = _
      rw [Execute.bump_cells]
      split
      · rename_i he; subst he; exact h1
      · exact h1⟩
    derefCell := fun m a b m' h hs ↦ ⟨h.1.derefCell hs, by
      rcases derefCell_cases hs with ⟨-, hp⟩ | ⟨-, -, hp⟩ | ⟨-, -, rfl⟩
      · exact hput h hp
      · exact hput h hp
      · obtain ⟨h1, -, -, h4, -⟩ := link_spec m a b
        exact fun x y hy hx ↦ (h4 x y).2 (.inl (h.2 x y hy fun hw ↦ hx ((h1 x).2 hw)))⟩
    row := fun _ _ h ↦ h
    gNote := fun _ _ h ↦ ⟨h.1.setG _, h.2⟩
    gGrow := fun _ _ h ↦ ⟨h.1.setG _, h.2⟩
    gPow := fun _ _ h ↦ h
    gLogBelow := fun _ _ _ h ↦ ⟨h.1.setG _, h.2⟩ }

/-- **A serial piece leaves the links of a cell that it leaves unwritten.** -/
theorem reaches_links {plan : Plan} {s t : WalkState T} (h : Reaches (execInterp plan) s t) (hs : Good s.1) : ∀ x y, y ∈ s.1.links x → ¬ Wr t.1 x → y ∈ t.1.links x := by
  suffices ∀ v : Mem T, (Good s.1 ∧ ∀ x y, y ∈ v.links x → ¬ Wr s.1 x → y ∈ s.1.links x) → Good t.1 ∧ ∀ x y, y ∈ v.links x → ¬ Wr t.1 x → y ∈ t.1.links x from
    (this s.1 ⟨hs, fun _ _ h _ ↦ h⟩).2
  intro v
  clear hs
  induction h with
  | refl => exact id
  | step _ hst _ ih => exact fun h ↦ ih (walkStepM_pres (links_preserves v) h ((walkStep_eq_M _ _ _ _).trans hst))

/-- A serial piece keeps each written cell and its word. -/
theorem reaches_kept {plan : Plan} {s t : WalkState T} (h : Reaches (execInterp plan) s t) : s.1.KeepsWritten t.1 := by
  suffices ∀ v : Mem T, v.KeepsWritten s.1 → v.KeepsWritten t.1 from this s.1 (.refl _)
  intro v
  induction h with
  | refl => exact id
  | step _ hst _ ih => exact fun h ↦ ih (walkStepM_pres (mem_keepsWritten_preserves v) h ((walkStep_eq_M _ _ _ _).trans hst))

end Links

/-! ## The merges -/

section Merges

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] [LawfulSharedGPowTable T] {plan : Plan} {threads : Nat} {p : Prediction Arg} {n : Nat} {v : WalkState T}
  {names : Array String} {C : Exec.Ctx}

omit [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T] [LawfulSharedGPowTable T] in
/-- The counts that a merge adds are the same on memories with the same cells. -/
private theorem mergeFix_eq {m k : WalkState T} (h : Twin m.1 k.1) (g : SegOut) (last : Bool) : mergeFix k g last = mergeFix m g last := by
  have : ∀ c, memCell k.1 c = memCell m.1 c := fun x ↦ by unfold memCell Mem.covered; rw [h.cells, h.used]
  funext x
  unfold mergeFix mergeOverlay
  simp only [this]

/-- **The merges from `v` succeed from `v'`**, `v` without its stale links, with the same rows made serial. -/
private theorem cut_merges (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram) {v' : WalkState T} {σ : Exec.St} (hσ : StRelG names C v'.1 v'.2.1 σ) (hvok : v'.1.SerialOk)
    {s' : WalkState T} {gs : List SegOut} (hlen : gs.length = segmentCount n threads) :
    ∀ (d c : Nat), c + d = segmentCount n threads → ∀ (si si' m m' m2 t : WalkState T) (acc : Nat → Nat) (rows : List Trace.CountRow), Par si si' →
      RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) c si (some (s', gs.drop c)) →
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) c si m acc rows →
      mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) c m (gs.drop c) = some m2 → MergeInvG plan threads v' p n gs c m' t →
      Mrg (fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) c k) v.1 m.1 m'.1 → m'.2 = m.2 →
      ∃ m2', mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) c m' (gs.drop c) = some m2' ∧
        Mrg (fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) (segmentCount n threads) k) v.1 m2.1 m2'.1 ∧ m2'.2 = m2.2 ∧
        SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) c si' m' acc rows
  | 0, c, hcd => by
    intro si si' m m' m2 t acc rows _ _ hrows hm _ hM he
    obtain rfl : c = segmentCount n threads := by omega
    have hd : gs.drop (segmentCount n threads) = [] := List.drop_eq_nil_of_le hlen.le
    rw [hd] at hm ⊢
    cases hm
    cases hrows with
    | done hle => exact ⟨m', rfl, hM, he, .done hle⟩
    | ran hlt => rw [bounds_length] at hlt; omega
  | d + 1, c, hcd => by
    intro si si' m m' m2 t acc rows hp hrs hrows hm hinv hM he
    have hc : c < segmentCount n threads := by omega
    have hgc : gs[c]? = some gs[c] := List.getElem?_eq_getElem (by omega)
    have hd : gs.drop c = gs[c] :: gs.drop (c + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hd] at hrs hm ⊢
    cases hrows with
    | done hle => rw [bounds_length] at hle; omega
    | @ran _ _ s1 _ m1 _ g r rs rest hlt hw ho hsr hmg hrest =>
      -- the segment of the rows is the run's
      obtain ⟨hw2, hrs2⟩ : segOut (segMachine plan) r = some (s1, gs[c]) ∧ RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) (c + 1) s1 (some (s', gs.drop (c + 1))) := by
        generalize hx : (some (s', gs[c] :: gs.drop (c + 1)) : Option (WalkState T × List SegOut)) = x at hrs
        cases hrs with
        | done => cases hx
        | failed => cases hx
        | @ran _ _ s2 g2 r2 rest2 _ hw2 ho2 hrs2 =>
          obtain rfl : r2 = r := Walk.det hw2 hw
          rw [ho] at ho2
          cases ho2
          rcases rest2 with _ | ⟨s3, gs3⟩
          · cases hx
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          exact ⟨ho, hrs2⟩
      obtain rfl : g = gs[c] := by
        have := ho.symm.trans hw2
        cases this
        rfl
      have hm1 : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) (c + 1) m1 (gs.drop (c + 1)) = some m2 := by
        unfold mergeAll at hm
        rw [show (segMachine plan).merge m gs[c] p ((bounds n (segmentCount n threads)).getD (c + 1) 0) (Nat.beq (c + 1) (segmentCount n threads)) = some m1 from hmg] at hm
        exact hm
      have hb : (bounds n (segmentCount n threads)).getD (c + 1) 0 = bound n (segmentCount n threads) (c + 1) := bounds_getD (by omega)
      have hmg' := hmg
      rw [hb] at hmg'
      obtain ⟨h1, h2, h3, h4⟩ := merge_facts hvok hinv hgc hmg'
      rw [← hM.used, ← hM.cells] at h1
      obtain ⟨m1', hk1, hk2, hk3⟩ := segMerge_mrg (X' := fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k) hM he hmg' (fun k hk hL ↦ hk (later_of_succ hL)) h1
        (fun x y hx hy ↦ by
          obtain ⟨a1, a2, a3, a4⟩ := h2 x y hx hy
          exact ⟨a1, a2.imp_right (hM.wr y).2, by rw [hM.cells]; exact a3, a4⟩) h3 h4
      obtain ⟨t1, -, hinv1, -⟩ := mergeInv_step_rows hsz hσ hvok hinv hgc hk1
      obtain ⟨si1, g1, g2, g3, -, -, g6⟩ := seg_par hsz hp hw ho
      obtain ⟨m2', k1, k2, k3, k4⟩ := cut_merges hsz prog hσ hvok hlen d (c + 1) (by omega) _ _ _ _ _ _ _ _ g3 hrs2 hrest hm1 hinv1 hk2 hk3
      rw [← hb] at hk1
      refine ⟨m2', ?_, k2, k3, ?_⟩
      · unfold mergeAll
        rw [show (segMachine plan).merge m' gs[c] p ((bounds n (segmentCount n threads)).getD (c + 1) 0) (Nat.beq (c + 1) (segmentCount n threads)) = some m1' from hk1]
        exact k1
      · rw [← mergeFix_eq hM.toTwin gs[c], show m.2.1 = m'.2.1 by rw [he]]
        exact .ran hlt g1 g2 (g6 prog rs hsr) hk1 k4

end Merges

/-! ## The dispatch -/

variable {plan : Plan} {threads : Nat} {p : Prediction Arg} {n : Nat} {v w s' : WalkState GPow}

/-- **A merged dispatch from a state that the serial walk reaches is a serial piece**, with its rows, but for the order of the live links and the stale links that no store meets. -/
theorem dispatch_stale (hsz : plan.prog.size + 1 < maxIndex) (prog : LeanIsaProgram) (C : Exec.Ctx) (hv : Good v.1) (hg : v.1.g.Inv) (hrun : RunOk v.2.1)
    (hq : DispatchReady plan threads p n v) (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) ((execDriver plan).prepare v (reach p n)) (some w)) {gs : List SegOut}
    (hrs : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0 ((execDriver plan).prepare v (reach p n)) (some (s', gs))) {rows : List Trace.CountRow}
    (hrows : SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 ((execDriver plan).prepare v (reach p n)) s' (fun _ ↦ 0) rows) :
    ∃ t, ReachRows (execInterp plan) (serialRow plan prog) v t rows ∧ Sim (fun _ _ ↦ False) #[] t.1 w.1 ∧ w.2 = t.2 := by
  have hsz' : plan.prog.size ≤ maxIndex := by omega
  have hreads := dispatch_reads hd
  -- the dispatch from `cut v`
  have gv := good_cut hv
  have hq' := ready_cut hq
  obtain ⟨σ, hσ⟩ := exists_state (r := v.2.1) C gv cut_no_ob (fun x h ↦ cut_dead h) rfl hg hrun
  have hP : Par ((execDriver plan).prepare v (reach p n)) ((execDriver plan).prepare (cut v.1, v.2) (reach p n)) := ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨t', hrs', hPt, hl, -⟩ := runSegs_par hsz' hrs hP
  have hlen : gs.length = segmentCount n threads := by
    have := RunSegs.length hrs
    rw [bounds_length] at this
    omega
  obtain ⟨m2, hm2, rfl⟩ : ∃ m2, mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 s' gs = some m2 ∧ w = segFinish m2 gs := by
    generalize hx : (some w : Option (WalkState GPow)) = x at hd
    cases hd with
    | failed => cases hx
    | @ran s2 gs2 hrs2 =>
      have e := RunSegs.det hrs2 hrs
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      rw [e.1, e.2, bounds_length, Nat.add_sub_cancel] at hx
      cases hm : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 s' gs with
      | none => rw [hm] at hx; cases hx
      | some m2 => rw [hm] at hx; cases hx; exact ⟨m2, rfl, rfl⟩
  have hinv : MergeInvG plan threads (cut v.1, v.2) p n gs 0 t' (cut v.1, v.2) :=
    ⟨mergeInv_start hq' hrs' fun _ hx ↦ MemRel.linked_of_self hσ.1.mem hx, ⟨σ.mem, hσ.1.mem⟩, fun _ _ h ↦ ⟨h, rfl⟩, hσ.2, gv.ok.1, gv.ok.2.1, gv.ok.2.2, le_rfl, hq'.pc, rfl⟩
  have hcov : (dispatchStart plan v p n).1.used ≤ (dispatchStart plan v p n).1.pages * Execute.page :=
    le_trans hv.cover (Nat.mul_le_mul_right _ (le_max_left _ _))
  obtain ⟨m2', hm2', hM, hMe, hrows'⟩ := cut_merges (v := v) hsz' prog hσ gv.ok hlen (segmentCount n threads) 0 (Nat.zero_add _) _ _ _ _ _ _ _ _ hP (by rw [List.drop_zero]; exact hrs) hrows
    (by rw [List.drop_zero]; exact hm2) hinv (mrg_start hq hv hcov hrs hPt hl) hPt.2.2.symm
  rw [List.drop_zero] at hm2'
  have hd' : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) ((execDriver plan).prepare (cut v.1, v.2) (reach p n)) (some (segFinish m2' gs)) := by
    have := Dispatch.ran hrs'
    rw [bounds_length, Nat.add_sub_cancel, hm2'] at this
    exact this
  -- it is a serial piece from `cut v`, so one from `v`
  obtain ⟨t0, -, hwr, hgw, hr0, hedge⟩ := dispatch_countRows_edges hsz' prog hσ gv.ok hq' hd' hrs' hrows'
  obtain ⟨gt0, hE⟩ := hedge gv
  have hreads' : t0.1.unwrittenReads = #[] := hwr.1.reads.symm.trans (dispatch_reads hd')
  have c0 : m2.1.cells = t0.1.cells := hM.cells.trans hwr.1.cells
  have w0 : ∀ x, Wr m2.1 x ↔ Wr t0.1 x := fun x ↦ wr_congr c0 x
  obtain ⟨hgt0, hrt0⟩ := reaches_table hsz hr0.reaches hg hrun
  obtain ⟨t, hr, hS, ht⟩ := reachRows_twin (t := v) hsz' hr0 (sim_cut hv hg) rfl (by
    rintro (⟨x, e, hx, hw, hne⟩ | h)
    · rcases hM.keep x e hx with h | ⟨-, h⟩
      · exact h.1 ((w0 x).2 hw)
      · exact hne (by rw [← c0]; exact h)
    · exact not_over hgt0 h)
  have ct : t.1.cells = m2.1.cells := hS.cells.trans c0.symm
  have wt : ∀ x, Wr t.1 x ↔ Wr m2.1 x := fun x ↦ wr_congr ct x
  have ut : t.1.used = m2.1.used := hS.used.trans (hwr.1.used.symm.trans hM.used.symm)
  have nt : t.1.counts = m2.1.counts := hS.counts.trans (hwr.1.counts.symm.trans hM.counts.symm)
  have lt : ∀ x y, Live t.1 x y ↔ Live m2.1 x y := fun x y ↦ by
    rw [hS.live x y, hM.live x y]
    unfold Live
    rw [← w0, ← w0, hM.wr, hM.wr]
    refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ (hE x y ?_).symm
    exact fun h ↦ hx ((hM.wr x).1 ((w0 x).2 h))
  have hkeep := reaches_links hr.reaches hv
  refine ⟨t, hr, ⟨⟨ct, ut, nt, lt⟩, hS.goodM, ⟨⟨fun k hk ↦ ?_, fun k ↦ ?_, fun x hx ↦ ?_⟩, hM.wm.linked, hM.belowM, fun x y hy hxy ↦ ?_, fun x hx ↦ ?_, hM.cover⟩, fun x e hx ↦ .inl ?_,
    fun x e hx ↦ ?_, ?_, hS.tableM, ?_⟩, ?_⟩
  · have := hS.goodM.ok.1 k (ut ▸ hk)
    rw [ct] at this
    exact this
  · have := hS.goodM.ok.2.1 k
    rw [ct, nt] at this
    exact this
  · have h1 : (t0.1.cells x).state = .linked := by rw [← c0]; exact hx
    have h2 : ¬ Wr t0.1 x := fun h ↦ by unfold Wr at h; rw [h1] at h; cases h
    obtain ⟨z, hz⟩ := gt0.ok.2.2 x h1
    exact List.exists_mem_of_ne_nil _ (hM.ne x (fun h ↦ h2 ((w0 x).1 h)) (List.ne_nil_of_mem ((hE x z h2).2 hz)))
  · by_cases hx : Wr m2.1 x
    · have h1 := (hM.dead x y hx hxy).resolve_right hy
      have h2 : ¬ Wr v.1 y := fun h ↦ hy ((wt y).1 (reaches_kept hr.reaches y h).1)
      exact hM.pers y x hy (hv.sym x y h2 h1)
    · by_cases he : x = y
      · exact he ▸ hxy
      · exact ((lt y x).1 (hS.goodM.live x y ((lt x y).2 ⟨hx, hy, he, hxy⟩))).2.2.2
  · have := hS.goodM.blank x fun h ↦ hx ((wt x).1 h)
    rw [ct] at this
    exact this
  · rcases hS.obN x e hx with ⟨h1, y, h2, h3, h4⟩ | h
    · refine hM.obN x e ⟨fun h ↦ h1 ((w0 x).1 ((hM.wr x).2 h)), y, (hE x y h1).2 h2, (hM.wr y).1 ((w0 y).2 h3), ?_⟩
      rw [← hM.cells, c0]
      exact h4
    · exact (hM.keep x e h).resolve_right fun h1 ↦ hx.1 ((wt x).2 h1.1)
  · obtain ⟨h1, y, h2, h3, h4⟩ := hx
    have h1' : ¬ Wr t.1 x := fun h ↦ h1 ((wt x).1 h)
    rcases hM.new x y h1 h2 with h5 | h5
    · exact ⟨h1', y, hkeep x y h5 h1', (wt y).2 h3, by rw [ct]; exact h4⟩
    · have h6 : ¬ Wr t0.1 x := fun h ↦ h1 ((w0 x).2 h)
      exact hS.obM x e ⟨h6, y, (hE x y h6).1 h5, (w0 y).1 h3, by rw [← c0]; exact h4⟩
  · rw [hS.reads, hreads', Array.append_empty, Array.empty_append]
    exact hreads.symm
  · show m2.1.g.Inv
    rw [hM.g]
    exact hgw
  · rw [ht, ← hwr.2]
    obtain ⟨a1, a2, a3⟩ := m2
    obtain ⟨b1, b2, b3⟩ := m2'
    cases hMe
    rfl

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.dispatch_stale
