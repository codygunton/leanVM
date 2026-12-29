module

public import ProverAsm.Model.Segments.Stale.Cut
public import ProverAsm.Model.Segments.Stale.Merged
public import ProverAsm.Model.Segments.MergeStep
public import ProverAsm.Model.Segments.OwnHeld
public import ProverAsm.Model.Segments.Indep
import ProverAsm.Heavy

/-!
# The segments of a dispatch, from a memory without its stale links

A segment reads no link of memory, so the segments run from `cut v` as from `v` (`runSegs_par`), and `cut v` is ready for the dispatch where `v` is (`ready_cut`). `mrg_start`: the
merges start from two memories related by `Mrg`. `merge_facts`: what `segMerge_mrg` needs of a segment.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState Plan Run WalkState GPowTable LawfulGPowTable ExecError maxIndex MemRel)

@[expose] public section

/-- Two states with the same cells, `used`, pages, counts, table, run and Keccak steps: their links may differ. -/
def Par {T : Type} (x y : WalkState T) : Prop := x.1.cells = y.1.cells ∧ RestEq x.1 y.1 ∧ x.2 = y.2

end

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan} {threads : Nat} {p : Prediction Arg} {n : Nat} {v : WalkState T}

omit [SharedGPowTable T] in
/-- **`cut v` is ready for a dispatch** where `v` is. -/
theorem ready_cut (hq : DispatchReady plan threads p n v) : DispatchReady plan threads p n (cut v.1, v.2) where
  qualifies := hq.qualifies
  start := hq.start
  argsHold := hq.argsHold
  unseen := by
    have h := hq.unseen
    change Segments.unseenIsEmpty _ _ _ = true at h
    show Segments.unseenIsEmpty _ _ _ = true
    unfold Segments.unseenIsEmpty at h ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨fun k hk ↦ ?_, h.2⟩
    have h1 := h.1 k hk
    rw [List.isEmpty_iff] at h1 ⊢
    show (if (v.1.cells k).state = .written then [] else (v.1.links k).map _) = []
    rw [h1]
    split <;> rfl
  args := hq.args
  nodup := hq.nodup
  cursors := hq.cursors
  pc := hq.pc

/-! ## The segments' runs -/

/-- **A segment runs from `Par` states alike**, with the same out and rows. -/
theorem seg_par (hsz : plan.prog.size ≤ maxIndex) {s s' s1 : WalkState T} {bs : List Nat} {c : Nat} {stop : Stop} {g : SegOut}
    {r : Except ExecError (Bool × (WalkState T × SegOut))} (h : Par s s') (hw : Walk (segInterp plan) stop (segInit s p bs c) r) (ho : segOut (segMachine plan) r = some (s1, g)) :
    ∃ s1', Walk (segInterp plan) stop (segInit s' p bs c) (.ok (true, (s1', g))) ∧ segOut (segMachine plan) (.ok (true, (s1', g))) = some (s1', g) ∧ Par s1 s1' ∧
      s1'.1.links = s'.1.links ∧ s1'.1.unwrittenReads = s'.1.unwrittenReads ∧ ∀ prog rs, SegRows plan prog stop (segInit s p bs c) rs → SegRows plan prog stop (segInit s' p bs c) rs := by
  obtain ⟨rfl, hab⟩ := segOut_some ho
  obtain ⟨hf, hf2⟩ := segInit_frame s p bs c
  obtain ⟨hf', hf2'⟩ := segInit_frame s' p bs c
  have hs : Same (fun _ ↦ True) (toSegMem (segInit s' p bs c)) (toSegMem (segInit s p bs c)) :=
    ⟨rfl, (RestEq.of_cells hf'.2).trans (h.2.1.symm.trans (RestEq.of_cells hf.2).symm), fun k _ ↦ segInit_cells_congr (congrFun h.1.symm k), fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have hrun : (segInit s' p bs c).2.1 = (segInit s p bs c).2.1 := segInit_run h.2.2.symm p bs c
  obtain ⟨⟨s1', g'⟩, hw', hs', he⟩ := segWalk_same hsz hw hab hs hrun rfl
  obtain rfl : g' = g := he
  have hk := segWalk_frame hw
  have hk' := segWalk_frame hw'
  have hl : ∀ {x y : WalkState T}, { y.1 with cells := x.1.cells } = x.1 → y.1.links = x.1.links ∧ y.1.unwrittenReads = x.1.unwrittenReads := fun h ↦
    ⟨by have := congrArg Mem.links h; exact this, by have := congrArg Mem.unwrittenReads h; exact this⟩
  have l1 := hl (x := s') (y := (segInit s' p bs c).1) hf'.2
  have l2 := hl (x := (segInit s' p bs c).1) (y := s1') hk'.2.1.2
  refine ⟨s1', hw', ?_, ⟨(funext fun k ↦ hs'.cells k trivial).symm, hs'.rest.symm, ?_⟩, l2.1.trans l1.1, l2.2.trans l1.2, fun prog rs hrs ↦ segRows_same hsz hw hab hrs hs hrun rfl⟩
  · show (if g'.2.1.abandoned then none else some (s1', g')) = _
    rw [hab]; rfl
  · exact ((hk.2.2.trans hf2).trans h.2.2).trans (hk'.2.2.trans hf2').symm

/-- **The segments run from `Par` states alike.** -/
theorem runSegs_par (hsz : plan.prog.size ≤ maxIndex) {bs : List Nat} {c : Nat} {s s1 : WalkState T} {gs : List SegOut} (h : RunSegs (segMachine plan) p bs c s (some (s1, gs))) :
    ∀ {s' : WalkState T}, Par s s' → ∃ s1', RunSegs (segMachine plan) p bs c s' (some (s1', gs)) ∧ Par s1 s1' ∧ s1'.1.links = s'.1.links ∧ s1'.1.unwrittenReads = s'.1.unwrittenReads := by
  generalize hx : (some (s1, gs) : Option (WalkState T × List SegOut)) = x at h
  induction h generalizing s1 gs with
  | done hle => cases hx; exact fun {s'} hp ↦ ⟨s', .done hle, hp, rfl, rfl⟩
  | failed => cases hx
  | @ran c s s2 g r rest hlt hw ho _ ih =>
    rcases rest with _ | ⟨s3, gs3⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    intro s' hp
    obtain ⟨s2', h1, h2, h3, h4, h5, -⟩ := seg_par hsz hp hw ho
    obtain ⟨s3', k1, k2, k3, k4⟩ := ih rfl h3
    exact ⟨s3', .ran hlt h1 h2 k1, k2, k3.trans h4, k4.trans h5⟩

/-! ## The merges' start -/

section Start

variable [LawfulGPowTable T]

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A segment's cell has no link at the dispatch's start. -/
theorem segCell_no_links (hq : DispatchReady plan threads p n v) {j k : Nat} (hj : j < segmentCount n threads) (hkj : SegCells p (bounds n (segmentCount n threads)) j k) :
    v.1.links k = [] := by
  have h := segCells_owns hq hj hkj
  have hun : unseenIsEmpty v p (bounds n (segmentCount n threads)) = true := hq.unseen
  unfold unseenIsEmpty at hun
  simp only [Bool.and_eq_true, List.all_eq_true] at hun
  have ha : (bounds n (segmentCount n threads)).headD 0 = bound n (segmentCount n threads) 0 := by
    rw [List.headD_eq_getD, bounds_getD (Nat.zero_le _)]
  have hb : (bounds n (segmentCount n threads)).getLastD 0 = bound n (segmentCount n threads) (segmentCount n threads) := by
    simp [bounds, List.getLastD_eq_getLast?, List.getLast?_range]
  have f0 := p.start_fp_mono (bound_mono n (segmentCount n threads) (Nat.zero_le j))
  have f1 := p.start_fp_mono (bound_mono n (segmentCount n threads) (c := j + 1) (d := segmentCount n threads) hj)
  have n0 := p.start_nextFree_mono (bound_mono n (segmentCount n threads) (Nat.zero_le j))
  have n1 := p.start_nextFree_mono (bound_mono n (segmentCount n threads) (c := j + 1) (d := segmentCount n threads) hj)
  have hown : k ∈ cellRange (max (p.start ((bounds n (segmentCount n threads)).headD 0)).fp low) (max (p.start ((bounds n (segmentCount n threads)).getLastD 0)).fp low) ++
      cellRange (max (p.start ((bounds n (segmentCount n threads)).headD 0)).nextFree low) (max (p.start ((bounds n (segmentCount n threads)).getLastD 0)).nextFree low) := by
    rw [ha, hb]
    unfold Prediction.Owns at h
    simp only [cellRange, List.mem_append, List.mem_range'_1]
    omega
  simpa using hun.1 k hown

omit [LawfulGPowTable T] in
/-- **The segments keep each cell written at the dispatch's start.** -/
theorem runSegs_kept (hq : DispatchReady plan threads p n v) {s' : WalkState T} {gs : List SegOut}
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0 (dispatchStart plan v p n) (some (s', gs))) : v.1.KeepsWritten s'.1 := by
  have hlen : gs.length = segmentCount n threads := by
    have := RunSegs.length hr
    rw [bounds_length] at this
    omega
  obtain ⟨-, hoff, hget⟩ := runSegs_get hr
  intro k hk
  have hk' : ((dispatchStart plan v p n).1.cells k).state = .written := hk
  by_cases hL : ∃ j, 0 ≤ j ∧ j + 1 < (bounds n (segmentCount n threads)).length ∧ SegCells p (bounds n (segmentCount n threads)) j k
  · obtain ⟨j, -, hjl, hkj⟩ := hL
    have hj : j < segmentCount n threads := by rw [bounds_length] at hjl; omega
    have huniq : ∀ j', j' < segmentCount n threads → SegCells p (bounds n (segmentCount n threads)) j' k → j' = j := fun j' hj' h' ↦
      owns_unique hq hj' hj (segCells_owns hq hj' h') (segCells_owns hq hj hkj)
    obtain ⟨si, si', hw, -, -, hsi, -, hso, -⟩ := hget j gs[j] (List.getElem?_eq_getElem (by omega))
    simp only [Nat.zero_add] at hw hsi hso
    have h1 : si.1.cells k = (dispatchStart plan v p n).1.cells k := hsi.1 k fun ⟨j', _, h2, h3⟩ ↦ by
      have := huniq j' (by omega) h3; omega
    have h2 : s'.1.cells k = si'.1.cells k := hso.1 k fun ⟨j', h2, h2', h3⟩ ↦ by
      have := huniq j' (by rw [bounds_length] at h2'; omega) h3; omega
    -- the start of segment `j` stores no argument there: a later segment's first frame is unseen
    have h3 : (segInit si p (bounds n (segmentCount n threads)) j).1.1.cells k = si.1.cells k := by
      by_cases hj0 : j = 0
      · subst hj0; rfl
      · rcases segInit_cells_cases si p (bounds n (segmentCount n threads)) j k with h | ⟨x, hx, -⟩
        · exact h
        · by_cases hin : k ∈ (predArgs p ((bounds n (segmentCount n threads)).getD j 0)).map (·.1) ∧ low ≤ k
          · exfalso
            obtain ⟨hin, hlow⟩ := hin
            obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
            rw [bounds_getD (by omega)] at hin
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hin
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
            have hu := unseen_next hq hj (k := (p.start (bound n (segmentCount n threads) (c + 1))).fp + a.1) (by
              have := (hq.args a ha).1
              unfold Prediction.InNext
              dsimp only at hlow ⊢
              omega)
            rw [show _ = CellState.written from hk] at hu
            cases hu
          · unfold segInit
            dsimp only
            rw [ite_eq_right hj0]
            have : ∀ (l : List (Nat × Cell)) (m : Mem T), (∀ x ∈ l, x ∈ predArgs p ((bounds n (segmentCount n threads)).getD j 0)) →
                (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k = m.cells k := by
              intro l
              induction l with
              | nil => intro m _; rfl
              | cons x l ih =>
                intro m hl
                rw [List.foldl_cons, ih _ fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)]
                split
                · rename_i hlow
                  rw [Execute.Mem.cells_setCell, ite_eq_right]
                  rintro rfl
                  exact hin ⟨List.mem_map.2 ⟨x, hl x List.mem_cons_self, rfl⟩, hlow⟩
                · rfl
            exact this _ _ fun _ h ↦ h
    have hK := segWalk_keep hw (segInit_LB si _ j)
    have hown := segCells_ownIn hq hj k hkj
    have hv0 : (toSegMem (segInit si p (bounds n (segmentCount n threads)) j)).view k = si.1.cells k := by
      have ho : (toSegMem (segInit si p (bounds n (segmentCount n threads)) j)).own k = true := hown
      simp only [SegMem.view, ho, ↓reduceIte]
      exact h3
    have hv1 : (toSegMem (si', gs[j])).view k = si'.1.cells k := by
      have ho : (toSegMem (si', gs[j])).own k = true := by
        rw [show (toSegMem (si', gs[j])).own k = ownIn gs[j].2.1.own k from rfl, (segWalk_frame hw).1]
        exact hown
      simp only [SegMem.view, ho, ↓reduceIte]
      rfl
    have := hK.written k (by rw [hv0, h1]; exact hk')
    rw [hv0, hv1, h1] at this
    rw [h2]
    exact this
  · have h1 : s'.1.cells k = (dispatchStart plan v p n).1.cells k := hoff.1 k hL
    rw [h1]
    exact ⟨hk, rfl⟩

omit [LawfulGPowTable T] in
/-- **The merges start from two memories related by `Mrg`**: the segments' memories from `v` and from `cut v`. -/
theorem mrg_start (hq : DispatchReady plan threads p n v) (hv : Good v.1) (hcov : (dispatchStart plan v p n).1.used ≤ (dispatchStart plan v p n).1.pages * Execute.page) {s' t' : WalkState T}
    {gs : List SegOut} (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0 (dispatchStart plan v p n) (some (s', gs))) (hp : Par s' t')
    (hl : t'.1.links = (cut v.1).links) : Mrg (fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) 0 k) v.1 s'.1 t'.1 := by
  obtain ⟨-, hoff, -⟩ := runSegs_get hr
  have hkept := runSegs_kept hq hr
  have hls : s'.1.links = v.1.links := by have := congrArg Mem.links hoff.2; exact this
  have hus : s'.1.used = v.1.used := by have := congrArg Mem.used hoff.2; exact this
  have hps : s'.1.pages = (dispatchStart plan v p n).1.pages := by have := congrArg Mem.pages hoff.2; exact this
  have hnl : ∀ {k}, v.1.links k ≠ [] → ¬ Later p (bounds n (segmentCount n threads)) 0 k := fun {k} h ⟨j, _, hj, hkj⟩ ↦
    h (segCell_no_links hq (by rw [bounds_length] at hj; omega) hkj)
  have hcells : ∀ k, ¬ Later p (bounds n (segmentCount n threads)) 0 k → s'.1.cells k = v.1.cells k := fun k hk ↦ hoff.1 k hk
  have hw : ∀ k, Wr s'.1 k ↔ Wr t'.1 k := fun k ↦ wr_congr hp.1 k
  have hdom : ∀ x y, y ∈ v.1.links x → ¬ Later p (bounds n (segmentCount n threads)) 0 x ∧ (¬ Later p (bounds n (segmentCount n threads)) 0 y ∨ Wr s'.1 y) := fun x y hy ↦ by
    refine ⟨hnl (List.ne_nil_of_mem hy), ?_⟩
    by_cases h1 : Wr v.1 y
    · exact .inr (hkept y h1).1
    · exact .inl (hnl (List.ne_nil_of_mem (hv.sym x y h1 hy)))
  -- `cut v`'s links are `v`'s, or a cell's to itself
  have hcut : ∀ x y, y ∈ (cut v.1).links x → ¬ Wr v.1 x ∧ (y ∈ v.1.links x ∨ y = x) ∧ v.1.links x ≠ [] := fun x y hy ↦ by
    obtain ⟨h1, h2⟩ := mem_cut.1 hy
    rcases h2 with ⟨-, h2⟩ | ⟨rfl, z, h2, -⟩
    · exact ⟨h1, .inl h2, List.ne_nil_of_mem h2⟩
    · exact ⟨h1, .inr rfl, List.ne_nil_of_mem h2⟩
  have hst : ∀ x, v.1.links x ≠ [] → (s'.1.cells x).state ≠ .unwritten := fun x hx ↦ by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hx
    rw [hcells x (hnl hx)]
    exact hv.linked x y hy
  have habove : ∀ k, s'.1.used ≤ k → ¬ Later p (bounds n (segmentCount n threads)) 0 k → (s'.1.cells k).state = .unwritten := fun k hk hL ↦ by
    rw [hcells k hL, hv.ok.1 k (hus ▸ hk)]; rfl
  have hback : ∀ {k}, ¬ Wr s'.1 k → ¬ Wr v.1 k := fun h h1 ↦ h (hkept _ h1).1
  have hself : ∀ x, v.1.links x ≠ [] → x < v.1.used := fun x hx ↦ by
    by_contra hn
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hx
    exact hv.linked x y hy (by rw [hv.ok.1 x (Nat.le_of_not_lt hn)]; rfl)
  refine ⟨⟨hp.1, hp.2.1.used, hp.2.1.counts, fun x y ↦ ?_⟩, ⟨habove, fun x y hy ↦ hdom x y (hls ▸ hy), fun x y hy ↦ hst x (List.ne_nil_of_mem (hls ▸ hy))⟩,
    ⟨fun k hk hL ↦ by rw [← hp.1]; exact habove k (by rw [hp.2.1.used]; exact hk) hL, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩, fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y _ hy ↦ .inl (hls ▸ hy),
    fun x y _ hy ↦ hls ▸ hy, fun x y _ hy ↦ .inl (hls ▸ hy), fun x hx hne ↦ ?_, fun x w hx ↦ ?_, fun x w hx ↦ ?_, by rw [hus, hps]; exact hcov, hp.2.1.g⟩
  · unfold Live
    rw [← hw, ← hw, hls, hl]
    refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ and_congr_right fun hxy ↦ ⟨fun h ↦ mem_cut.2 ⟨hback hx, .inl ⟨hback hy, h⟩⟩, fun h ↦ ?_⟩
    exact ((hcut x y h).2.1).resolve_right fun e ↦ hxy e.symm
  · rw [hl] at hy
    rw [← hw]
    obtain ⟨-, h1 | rfl, h3⟩ := hcut x y hy
    · exact hdom x y h1
    · exact ⟨hnl h3, .inl (hnl h3)⟩
  · rw [hl] at hy
    rw [← hp.1]
    exact hst x (hcut x y hy).2.2
  · rw [hls] at hy; rw [hus]; exact hv.below x y hy
  · rw [hl] at hy
    rw [← hp.2.1.used, hus]
    obtain ⟨-, h1 | rfl, h3⟩ := hcut x y hy
    · exact hv.below x y h1
    · exact hself _ h3
  · rw [hl] at hne
    rw [hls]
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    exact (hcut x y hy).2.2
  · obtain ⟨hx1, y, hy, hyw, he⟩ := hx
    rw [hl] at hy
    rw [← hw] at hx1 hyw
    obtain ⟨-, h1 | rfl, -⟩ := hcut x y hy
    · exact ⟨hx1, y, hls ▸ h1, hyw, by rw [hp.1]; exact he⟩
    · exact absurd hyw hx1
  · obtain ⟨hx1, y, hy, hyw, he⟩ := hx
    refine .inl ⟨fun h ↦ hx1 ?_, y, hls ▸ hy, (hkept y hyw).1, (hkept y hyw).2.trans he⟩
    unfold Wr at h ⊢
    rwa [hcells x (hnl (List.ne_nil_of_mem hy))] at h

end Start

/-! ## What a merge needs of its segment -/

/-- A store of a segment's event is on a cell that it owns or entered. -/
private theorem put_entered {si si' : WalkState T} {bs : List Nat} {c : Nat} {stop : Stop} {b : Bool} {g : SegOut} (hw : Walk (segInterp plan) stop (segInit si p bs c) (.ok (b, (si', g)))) {k : Nat}
    {e : E} (h : Event.put k e ∈ g.2.1.events.toList) : g.2.1.ownIn k = true ∨ (g.2.1.overlay k).isSome := by
  obtain ⟨Xe, hXe, hP⟩ := (segWalk_keep hw (segInit_LB si bs c)).events
  have h0 : (toSegMem (segInit si p bs c)).seg.events.toList = [] := rfl
  rw [h0, List.nil_append] at hXe
  cases ho : g.2.1.ownIn k
  · exact .inr ((hP.1 k e (hXe ▸ h)).2 ho).1
  · exact .inl rfl

/-- **The facts of `segMerge_mrg`**, from the merges' invariant for `m`, and the merge's success on any memory (`k`). -/
theorem merge_facts [LawfulGPowTable T] {gs : List SegOut} {c : Nat} {m t k k' : WalkState T} {g : SegOut} (hvok : v.1.SerialOk) (hinv : MergeInvG plan threads v p n gs c m t)
    (hgc : gs[c]? = some g) (hm : segMerge k g p (bound n (segmentCount n threads) (c + 1)) (Nat.beq (c + 1) (segmentCount n threads)) = some k') :
    let X' := fun k ↦ ¬ Later p (bounds n (segmentCount n threads)) (c + 1) k
    let skip := mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads))
    (∀ k, max m.1.used g.2.1.used ≤ k → X' k → (m.1.cells k).state = .unwritten) ∧
      (∀ x y, g.2.1.ownIn x = true → y ∈ g.2.1.links x → X' x ∧ (X' y ∨ Wr m.1 y) ∧ (m.1.cells x).state = .linked ∧ y < g.2.1.used) ∧
      (∀ c e, Event.put c e ∈ g.2.1.events.toList → skip c = false → X' c) ∧
      ∀ a b, Event.link a b ∈ g.2.1.events.toList → skip a = false → skip b = false → X' a ∧ X' b := by
  intro X' skip
  obtain ⟨⟨s', hq, hr, hrel⟩, -, -, -, htc, -, -, -, -, -⟩ := hinv
  have hlen : gs.length = segmentCount n threads := by
    have := RunSegs.length hr
    rw [bounds_length] at this
    omega
  have hc : c < segmentCount n threads := by
    have := (List.getElem?_eq_some_iff.1 hgc).1
    omega
  obtain ⟨si, si', hw, hab, -, hsi, -, hoff', hkeep, -⟩ := runSegs_getAt hr c g hgc
  simp only [Nat.zero_add] at hw hkeep
  have hoff : MemOff (Later p (bounds n (segmentCount n threads)) (c + 1)) si'.1 s'.1 := hoff'.mono fun k ⟨j, hj, hj', hk⟩ ↦ ⟨j, by omega, hj', hk⟩
  have hm' : segMerge k g p ((bounds n (segmentCount n threads)).getD (c + 1) 0) (Nat.beq (c + 1) (segmentCount n threads)) = some k' := by rw [bounds_getD (by omega)]; exact hm
  have hclean := segInit_cleanY hq hvok.1 hc hsi
  have hsym := segWalk_linkSym hw (segInit_linkSym hclean)
  have hown : g.2.1.own = segOwn p (bounds n (segmentCount n threads)) c := hkeep.1.trans (segInit_own si p _ c)
  have hgown : ∀ k, g.2.1.ownIn k = true → ownIn (segOwn p (bounds n (segmentCount n threads)) c) k = true := fun k h ↦ by rw [← hown]; exact h
  have hentX : ∀ k, (g.2.1.ownIn k = true ∨ (g.2.1.overlay k).isSome) → skip k = false → X' k := fun k hk hs ↦ by
    rcases hk with hk | hk
    · exact ownIn_not_later hq hc k (hgown k hk)
    · exact (overlay_not_later hq hw hab hk).resolve_right fun h ↦ absurd (hs.symm.trans h) Bool.false_ne_true
  refine ⟨merged_clean_off hq hrel htc hc hsi hw hoff, fun x y hx hy ↦ ⟨ownIn_not_later hq hc x (hgown x hx), ?_, ?_, hsym.1.links x y hy⟩, fun c e hce hs ↦ ?_, fun a b hab' ha hb ↦ ?_⟩
  · by_cases hL : Later p (bounds n (segmentCount n threads)) (c + 1) y
    · have hyo : g.2.1.ownIn y = false := by
        cases ho : g.2.1.ownIn y
        · rfl
        · exact absurd hL (ownIn_not_later hq hc y (hgown y ho))
      have hend : skip y = true ∧ (predCell p ((bounds n (segmentCount n threads)).getD (c + 1) 0) y).state = .written := by
        refine Or.resolve_left ?_ (not_not.2 hL)
        rcases segWalk_comp hw x y hx hy hyo with he | he
        · exact linkEnd_not_later hq hw hab hc hm' he y (by simp)
        · exact linkEnd_not_later hq hw hab hc hm' he y (by simp)
      exact .inr (held_merged hq hr hrel hc hw hend.1 hend.2).1
    · exact .inl hL
  · have h1 := hsym.2.1 x (List.ne_nil_of_mem hy)
    have hxo : (toSegMem (si', g)).own x = true := hx
    simp only [SegMem.view, hxo, ↓reduceIte] at h1
    rw [own_m_cells hq hrel hc hoff' (hgown x hx)]
    exact h1
  · exact hentX c (put_entered hw hce) hs
  · obtain ⟨h1, h2⟩ := hlinkG_of hq hw hab hc hm' a b hab'
    exact ⟨h1.resolve_right fun h ↦ absurd (ha.symm.trans h.1) Bool.false_ne_true, h2.resolve_right fun h ↦ absurd (hb.symm.trans h.1) Bool.false_ne_true⟩

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.merge_facts
#guard_axioms ProverAsm.Model.Segments.Stale.mrg_start
