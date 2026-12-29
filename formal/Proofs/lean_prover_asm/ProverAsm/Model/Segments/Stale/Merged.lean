module

public import ProverAsm.Model.Segments.Stale.Twin
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.MergeMem
import all ProverAsm.Model.Segments.E2b
import ProverAsm.Heavy

/-!
# A merge with stale links

`Mrg X v m n`: the memory `m` that the merges of a dispatch from `v` reach, and the memory `n` that they reach from `v` without its stale links (`cut v`). They have the same cells
and live links, and the stale links of `m` are `v`'s. `segMerge_mrg`: a merge that succeeds on `m` succeeds on `n`, and keeps `Mrg`.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState WalkState page)

@[expose] public section

/-- **The merged memory `m`, from `v`, against `n`, from `v` without its stale links**, on the cells `X` that no later segment holds. -/
structure Mrg {T : Type} (X : Nat → Prop) (v m n : Mem T) : Prop extends Twin m n where
  wm : Within X m
  wn : Within X n
  belowM : ∀ x y, y ∈ m.links x → y < m.used
  belowN : ∀ x y, y ∈ n.links x → y < n.used
  /-- A link of an unwritten cell is `v`'s or `n`'s. -/
  new : ∀ x y, ¬ Wr m x → y ∈ m.links x → y ∈ v.links x ∨ y ∈ n.links x
  /-- A cell left unwritten keeps `v`'s links. -/
  pers : ∀ x y, ¬ Wr m x → y ∈ v.links x → y ∈ m.links x
  /-- A written cell's link to an unwritten one is `v`'s. -/
  dead : ∀ x y, Wr m x → y ∈ m.links x → y ∈ v.links x ∨ Wr m y
  ne : ∀ x, ¬ Wr m x → n.links x ≠ [] → m.links x ≠ []
  obN : ∀ x w, Ob n x w → Ob m x w
  /-- `v`'s stale links stay, or were met by a store of their word. -/
  keep : ∀ x w, Ob v x w → Ob m x w ∨ (Wr m x ∧ (m.cells x).word = w)
  cover : m.used ≤ m.pages * page
  g : m.g = n.g

end

public section

variable {T : Type} {X X' : Nat → Prop} {v m n m' : Mem T} {c : Nat} {e : E} {skip : Nat → Bool}

/-- The stale links after a store: those before, and those of the live links to a cell that it wrote. -/
private theorem ob_put_gen (hm : Within X m) (hc : X c) (h : m.put c e = .ok m') {x : Nat} {w : E} :
    Ob m' x w ↔ ¬ Wr m' x ∧ (Ob m x w ∨ ∃ y, Live m x y ∧ Wr m' y ∧ (m'.cells y).word = w) := by
  have hback : ∀ {x}, ¬ Wr m' x → ¬ Wr m x := fun hx h1 ↦ hx (put_wr hm hc h h1).1
  constructor
  · rintro ⟨hx, y, hy, hw, he⟩
    rw [(put_spec hm hc h).2.2.1 x hx] at hy
    refine ⟨hx, ?_⟩
    by_cases h1 : Wr m y
    · exact .inl ⟨hback hx, y, hy, h1, by rw [← (put_wr hm hc h h1).2]; exact he⟩
    · exact .inr ⟨y, ⟨hback hx, h1, fun e ↦ hx (e ▸ hw), hy⟩, hw, he⟩
  · rintro ⟨hx, ⟨-, y, hy, hw, he⟩ | ⟨y, ⟨-, -, -, hy⟩, hw, he⟩⟩
    · exact ⟨hx, y, by rw [(put_spec hm hc h).2.2.1 x hx]; exact hy, (put_wr hm hc h hw).1, by rw [(put_wr hm hc h hw).2]; exact he⟩
    · exact ⟨hx, y, by rw [(put_spec hm hc h).2.2.1 x hx]; exact hy, hw, he⟩

/-- **A store.** -/
theorem Mrg.put (h : Mrg X v m n) (hc : X c) (hp : m.put c e = .ok m') : ∃ n', n.put c e = .ok n' ∧ Mrg X v m' n' := by
  obtain ⟨n', hn, hcells, hlive⟩ := put_twin h.wm h.wn hc h.cells.symm h.live hp fun x w hx hw ↦ ob_put h.wm hc hp (h.obN x w hx) hw
  have hw : ∀ x, Wr n' x ↔ Wr m' x := fun x ↦ wr_congr hcells x
  have hback : ∀ {x}, ¬ Wr m' x → ¬ Wr m x := fun hx h1 ↦ hx (put_wr h.wm hc hp h1).1
  have um := put_used_eq h.wm hc h.belowM hp
  have un := put_used_eq h.wn hc h.belowN hn
  have sm := put_spec h.wm hc hp
  have sn := put_spec h.wn hc hn
  refine ⟨n', hn, ⟨hcells.symm, by rw [um, un, h.used], ?_, hlive⟩, put_within h.wm hc hp, put_within h.wn hc hn,
    fun x y hy ↦ (h.belowM x y (sm.2.2.2.2 x hy)).trans_le (put_used_le hp), fun x y hy ↦ (h.belowN x y (sn.2.2.2.2 x hy)).trans_le (put_used_le hn),
    fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x hx hne ↦ ?_, fun x w hx ↦ ?_, fun x w hx ↦ ?_, put_cover hp h.cover, by rw [put_g hp, put_g hn, h.g]⟩
  · have e1 := (Mem.sameCounts_put hp).2
    have e2 := (Mem.sameCounts_put hn).2
    exact e1.trans (h.counts.trans e2.symm)
  · rw [sm.2.2.1 x hx] at hy
    rw [sn.2.2.1 x fun h ↦ hx ((hw x).1 h)]
    exact h.new x y (hback hx) hy
  · rw [sm.2.2.1 x hx]
    exact h.pers x y (hback hx) hy
  · have hy' := sm.2.2.2.2 x hy
    by_cases h1 : Wr m x
    · exact (h.dead x y h1 hy').imp_right fun h2 ↦ (put_wr h.wm hc hp h2).1
    · exact .inr (sm.2.2.2.1 x (linked_of h.wm hy' h1) hx y hy').1
  · rw [sn.2.2.1 x fun h ↦ hx ((hw x).1 h)] at hne
    rw [sm.2.2.1 x hx]
    exact h.ne x (hback hx) hne
  · obtain ⟨h1, h2⟩ := (ob_put_gen h.wn hc hn).1 hx
    refine (ob_put_gen h.wm hc hp).2 ⟨fun h ↦ h1 ((hw x).2 h), h2.imp (h.obN x w) ?_⟩
    rintro ⟨y, hl, hy, he⟩
    exact ⟨y, (h.live x y).2 hl, (hw y).1 hy, by rw [← hcells]; exact he⟩
  · rcases h.keep x w hx with h1 | ⟨h1, h2⟩
    · by_cases hx' : Wr m' x
      · exact .inr ⟨hx', ob_put h.wm hc hp h1 hx'⟩
      · exact .inl ((ob_put_gen h.wm hc hp).2 ⟨hx', .inl h1⟩)
    · obtain ⟨h3, h4⟩ := put_wr h.wm hc hp h1
      exact .inr ⟨h3, by rw [h4]; exact h2⟩

theorem Within.link (h : Within X m) {a b : Nat} (hXa : X a) (hXb : X b) (ha : ¬ Wr m a) (hb : ¬ Wr m b) : Within X (m.link a b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := link_spec m a b
  refine ⟨fun k hk hX ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · rw [h7] at hk
    rw [h6 k (by omega) (by omega)]
    exact h.above k (by omega) hX
  · rcases (h4 x y).1 hy with hy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h.links x y hy).imp_right (·.imp_right (h1 y).2)
    · exact ⟨hXa, .inl hXb⟩
    · exact ⟨hXb, .inl hXa⟩
  · rcases (h4 x y).1 hy with hy | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h5 x (.inl (h.linked x y hy))
    · exact h5 _ (.inr (.inl rfl))
    · exact h5 _ (.inr (.inr rfl))

/-- **A link of two unwritten cells.** -/
theorem Mrg.link (h : Mrg X v m n) {a b : Nat} (hXa : X a) (hXb : X b) (ha : ¬ Wr m a) (hb : ¬ Wr m b) : Mrg X v (m.link a b) (n.link a b) := by
  have ha' : ¬ Wr n a := fun hw ↦ ha ((h.wr a).2 hw)
  have hb' : ¬ Wr n b := fun hw ↦ hb ((h.wr b).2 hw)
  obtain ⟨h1, h2, -, h4, h5, -, h7⟩ := link_spec m a b
  obtain ⟨k1, k2, -, k4, k5, -, k7⟩ := link_spec n a b
  refine ⟨h.toTwin.link ha' hb', h.wm.link hXa hXb ha hb, h.wn.link hXa hXb ha' hb', fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_,
    fun x y hx hy ↦ ?_, fun x hx hne ↦ ?_, fun x w hx ↦ (ob_link m ha hb).2 (h.obN x w ((ob_link n ha' hb').1 hx)), fun x w hx ↦ ?_,
    linkTo_cover (linkTo_cover h.cover a b) b a, by unfold Mem.link; rw [linkTo_g, linkTo_g, linkTo_g, linkTo_g, h.g]⟩
  · rw [h7]
    rcases (h4 x y).1 hy with hy | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := h.belowM x y hy; omega
    · omega
    · omega
  · rw [k7]
    rcases (k4 x y).1 hy with hy | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := h.belowN x y hy; omega
    · omega
    · omega
  · rw [k4]
    rcases (h4 x y).1 hy with hy | hy
    · exact (h.new x y (fun hw ↦ hx ((h1 x).2 hw)) hy).imp_right .inl
    · exact .inr (.inr hy)
  · exact (h4 x y).2 (.inl (h.pers x y (fun hw ↦ hx ((h1 x).2 hw)) hy))
  · rw [h1] at hx ⊢
    rcases (h4 x y).1 hy with hy | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h.dead x y hx hy
    · exact absurd hx ha
    · exact absurd hx hb
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rcases (k4 x y).1 hy with hy | hy
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (h.ne x (fun hw ↦ hx ((h1 x).2 hw)) (List.ne_nil_of_mem hy))
      exact List.ne_nil_of_mem ((h4 x z).2 (.inl hz))
    · exact List.ne_nil_of_mem ((h4 x y).2 (.inr hy))
  · rcases h.keep x w hx with hk | ⟨hk, hv⟩
    · exact .inl ((ob_link m ha hb).2 hk)
    · exact .inr ⟨(h1 x).2 hk, by rw [h2]; exact hv⟩

/-- **An event's replay.** -/
private theorem Mrg.replay (h : Mrg X v m n) {ev : Event} (hE : E2b.EvX X skip ev) (hr : Segments.replay skip m ev = some m') :
    ∃ n', Segments.replay skip n ev = some n' ∧ Mrg X v m' n' := by
  have hmc : ∀ x, memCell n x = memCell m x := fun x ↦ by unfold memCell Mem.covered; rw [h.cells, h.used]
  cases ev with
  | put c e =>
    simp only [Segments.replay] at hr ⊢
    split at hr
    · rename_i hs; cases hr; exact ⟨n, ite_eq_left hs, h⟩
    · rename_i hs
      obtain ⟨n', hn, h'⟩ := h.put (hE.1 c e rfl (by simpa using hs)) (E2b.toOption_eq_some hr)
      exact ⟨n', by rw [ite_eq_right hs, hn]; rfl, h'⟩
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [Segments.replay, ha, hb] at hr ⊢
    · obtain ⟨hXa, hXb⟩ := hE.2 a b rfl ha hb
      unfold Mem.derefCell
      rw [← h.toTwin.isWritten a, ← h.toTwin.isWritten b, ← h.toTwin.word a, ← h.toTwin.word b]
      rcases derefCell_cases (E2b.toOption_eq_some hr) with ⟨h1, hp⟩ | ⟨h1, h2, hp⟩ | ⟨h1, h2, rfl⟩
      · obtain ⟨n', hn, h'⟩ := h.put hXb hp
        exact ⟨n', by rw [h1]; simp only [↓reduceIte]; rw [hn]; rfl, h'⟩
      · obtain ⟨n', hn, h'⟩ := h.put hXa hp
        exact ⟨n', by rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hn]; rfl, h'⟩
      · exact ⟨_, by rw [h1, h2]; rfl, h.link hXa hXb (not_wr_of h.wm hXa h1) (not_wr_of h.wm hXb h2)⟩
    all_goals first
      | (simp only [← h.toTwin.isWritten, hmc]
         split at hr
         · rename_i hw; cases hr; exact ⟨n, ite_eq_left hw, h⟩
         · cases hr)
      | cases hr
  | unwritten c =>
    simp only [Segments.replay, ← h.toTwin.isWritten] at hr ⊢
    split at hr
    · rename_i hw; cases hr; exact ⟨n, ite_eq_left hw, h⟩
    · cases hr

private theorem Mrg.fold : ∀ {evs : List Event} {m n : Mem T}, Mrg X v m n → (∀ ev ∈ evs, E2b.EvX X skip ev) → evs.foldlM (Segments.replay skip) m = some m' →
    ∃ n', evs.foldlM (Segments.replay skip) n = some n' ∧ Mrg X v m' n'
  | [], m, n, h, _, hr => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hr
    subst hr
    exact ⟨n, rfl, h⟩
  | ev :: evs, m, n, h, hE, hr => by
    rw [List.foldlM_cons] at hr
    cases h1 : Segments.replay skip m ev with
    | none => rw [h1] at hr; cases hr
    | some m1 =>
      rw [h1] at hr
      obtain ⟨he, hE'⟩ := E2b.evX_cons hE
      obtain ⟨n1, hn1, h2⟩ := h.replay he h1
      obtain ⟨n', hn', h3⟩ := h2.fold hE' hr
      exact ⟨n', by rw [List.foldlM_cons, hn1]; exact hn', h3⟩

private theorem mergeUsed_eq (m : Mem T) (seg : Segment) :
    (mergeUsed m seg).cells = m.cells ∧ (mergeUsed m seg).used = max m.used seg.used ∧ (mergeUsed m seg).counts = m.counts ∧ (mergeUsed m seg).links = m.links ∧
      (mergeUsed m seg).g = m.g ∧ (m.used ≤ m.pages * page → (mergeUsed m seg).used ≤ (mergeUsed m seg).pages * page) := by
  unfold mergeUsed
  split
  · refine ⟨Execute.Mem.cells_ensure _, by rw [Execute.Mem.used_ensure]; omega, (Mem.sameCounts_ensure m _).2, Execute.Mem.links_ensure _, Execute.Mem.g_ensure _, fun h ↦ Execute.Mem.pages_ensure h _⟩
  · exact ⟨rfl, by omega, rfl, rfl, rfl, id⟩

/-- **A segment's links, added to the memory** before the events. -/
theorem Mrg.mem0 {seg : Segment} (h : Mrg X v m n) (hX : ∀ k, X k → X' k) (ha : ∀ k, max m.used seg.used ≤ k → X' k → (m.cells k).state = .unwritten)
    (hL : ∀ x y, seg.ownIn x = true → y ∈ seg.links x → X' x ∧ (X' y ∨ Wr m y) ∧ (m.cells x).state = .linked ∧ y < seg.used) :
    Mrg X' v (mergeMem0 m seg) (mergeMem0 n seg) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mergeUsed_eq m seg
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := mergeUsed_eq n seg
  have hin : ∀ (k : Mem T), (mergeUsed k seg).links = k.links → ∀ x y, y ∈ (mergeMem0 k seg).links x ↔ y ∈ k.links x ∨ (seg.ownIn x = true ∧ y ∈ seg.links x) := fun k hk x y ↦ by
    show y ∈ (if seg.ownIn x then (mergeUsed k seg).links x ++ seg.links x else (mergeUsed k seg).links x) ↔ _
    rw [hk]
    cases seg.ownIn x <;> simp
  have lm := hin m m4
  have ln := hin n n4
  have cm : (mergeMem0 m seg).cells = m.cells := m1
  have cn : (mergeMem0 n seg).cells = n.cells := n1
  have um : (mergeMem0 m seg).used = max m.used seg.used := m2
  have un : (mergeMem0 n seg).used = max n.used seg.used := n2
  have wm : ∀ x, Wr (mergeMem0 m seg) x ↔ Wr m x := fun x ↦ wr_congr cm x
  have wn : ∀ x, Wr (mergeMem0 n seg) x ↔ Wr n x := fun x ↦ wr_congr cn x
  replace m3 : (mergeMem0 m seg).counts = m.counts := m3
  replace n3 : (mergeMem0 n seg).counts = n.counts := n3
  replace m5 : (mergeMem0 m seg).g = m.g := m5
  replace n5 : (mergeMem0 n seg).g = n.g := n5
  replace m6 : m.used ≤ m.pages * page → (mergeMem0 m seg).used ≤ (mergeMem0 m seg).pages * page := m6
  clear m1 m2 m4 n1 n2 n4 n6 hin
  generalize mergeMem0 m seg = M at lm cm um wm m3 m5 m6 ⊢
  generalize mergeMem0 n seg = N at ln cn un wn n3 n5 ⊢
  have hnw : ∀ x y, seg.ownIn x = true → y ∈ seg.links x → ¬ Wr m x := fun x y hx hy hw ↦ by
    have := (hL x y hx hy).2.2.1
    unfold Wr at hw
    rw [hw] at this
    cases this
  refine ⟨⟨by rw [cm, cn, h.cells], by rw [um, un, h.used], m3.trans (h.counts.trans n3.symm), fun x y ↦ ?_⟩, ⟨fun k hk hk' ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩,
    ⟨fun k hk hk' ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩, fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x hx hne ↦ ?_, fun x w ↦ ?_,
    fun x w hx ↦ ?_, m6 h.cover, m5.trans (h.g.trans n5.symm)⟩
  · have := h.live x y
    unfold Live at this ⊢
    rw [wm, wm, wn, wn, lm, ln]
    exact ⟨fun ⟨a, b, d, e⟩ ↦ ⟨fun hw ↦ a ((h.wr x).2 hw), fun hw ↦ b ((h.wr y).2 hw), d, e.imp_left fun e ↦ (this.1 ⟨a, b, d, e⟩).2.2.2⟩,
      fun ⟨a, b, d, e⟩ ↦ ⟨fun hw ↦ a ((h.wr x).1 hw), fun hw ↦ b ((h.wr y).1 hw), d, e.imp_left fun e ↦ (this.2 ⟨a, b, d, e⟩).2.2.2⟩⟩
  · rw [cm]; rw [um] at hk; exact ha k hk hk'
  · rw [wm]
    rcases (lm x y).1 hy with hy | ⟨hx, hy⟩
    · obtain ⟨a, b⟩ := h.wm.links x y hy
      exact ⟨hX x a, b.imp_left (hX y)⟩
    · exact ⟨(hL x y hx hy).1, (hL x y hx hy).2.1⟩
  · rw [cm]
    rcases (lm x y).1 hy with hy | ⟨hx, hy⟩
    · exact h.wm.linked x y hy
    · rw [(hL x y hx hy).2.2.1]; nofun
  · rw [cn, ← h.cells]; rw [un, ← h.used] at hk; exact ha k hk hk'
  · rw [wn, ← h.wr]
    rcases (ln x y).1 hy with hy | ⟨hx, hy⟩
    · obtain ⟨a, b⟩ := h.wn.links x y hy
      exact ⟨hX x a, b.imp (hX y) (h.wr y).2⟩
    · exact ⟨(hL x y hx hy).1, (hL x y hx hy).2.1⟩
  · rw [cn]
    rcases (ln x y).1 hy with hy | ⟨hx, hy⟩
    · exact h.wn.linked x y hy
    · rw [← h.cells, (hL x y hx hy).2.2.1]; nofun
  · rw [um]
    rcases (lm x y).1 hy with hy | ⟨hx, hy⟩
    · exact (h.belowM x y hy).trans_le (le_max_left _ _)
    · exact (hL x y hx hy).2.2.2.trans_le (le_max_right _ _)
  · rw [un]
    rcases (ln x y).1 hy with hy | ⟨hx, hy⟩
    · exact (h.belowN x y hy).trans_le (le_max_left _ _)
    · exact (hL x y hx hy).2.2.2.trans_le (le_max_right _ _)
  · rw [wm] at hx
    rw [ln]
    rcases (lm x y).1 hy with hy | hy
    · exact (h.new x y hx hy).imp_right .inl
    · exact .inr (.inr hy)
  · exact (lm x y).2 (.inl (h.pers x y (fun hw ↦ hx ((wm x).2 hw)) hy))
  · rw [wm] at hx ⊢
    rcases (lm x y).1 hy with hy | ⟨ho, hy⟩
    · exact h.dead x y hx hy
    · exact absurd hx (hnw x y ho hy)
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rcases (ln x y).1 hy with hy | hy
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (h.ne x (fun hw ↦ hx ((wm x).2 hw)) (List.ne_nil_of_mem hy))
      exact List.ne_nil_of_mem ((lm x z).2 (.inl hz))
    · exact List.ne_nil_of_mem ((lm x y).2 (.inr hy))
  · rintro ⟨hx, y, hy, hw, he⟩
    rw [wn] at hx hw
    rw [cn] at he
    rcases (ln x y).1 hy with hy | hy
    · obtain ⟨hx', z, hz, hzw, hze⟩ := h.obN x w ⟨hx, y, hy, hw, he⟩
      exact ⟨fun h ↦ hx' ((wm x).1 h), z, (lm x z).2 (.inl hz), (wm z).2 hzw, by rw [cm]; exact hze⟩
    · exact ⟨fun h' ↦ hx ((h.wr x).1 ((wm x).1 h')), y, (lm x y).2 (.inr hy), (wm y).2 ((h.wr y).2 hw), by rw [cm, h.cells]; exact he⟩
  · rcases h.keep x w hx with ⟨hx', z, hz, hzw, hze⟩ | ⟨h1, h2⟩
    · exact .inl ⟨fun h ↦ hx' ((wm x).1 h), z, (lm x z).2 (.inl hz), (wm z).2 hzw, by rw [cm]; exact hze⟩
    · exact .inr ⟨(wm x).2 h1, by rw [cm]; exact h2⟩

/-- The counts made serial cover the same cells on memories that cover the same. -/
private theorem foldl_covers (ov : Nat → Option Segments.Over) : ∀ (l : List Nat) {a b : Mem T}, a.used = b.used →
    (l.foldl (putCount skip ov) a).used = (l.foldl (putCount skip ov) b).used ∧ a.used ≤ (l.foldl (putCount skip ov) a).used ∧
      (a.used ≤ a.pages * page → (l.foldl (putCount skip ov) a).used ≤ (l.foldl (putCount skip ov) a).pages * page)
  | [], _, _, h => ⟨h, le_rfl, id⟩
  | c :: l, a, b, h => by
    rw [List.foldl_cons, List.foldl_cons]
    rcases hc : putCountN skip ov c with _ | k
    · rw [putCount_of_none skip ov hc, putCount_of_none skip ov hc]
      exact foldl_covers ov l h
    · have hu : ∀ (d : Mem T), (putCount skip ov d c).used = max d.used (c + 1) := fun d ↦ by
        rw [putCount_of_some skip ov hc]
        show ((d.ensure c).setCell c { (d.ensure c).cells c with count := k }).used = _
        rw [Execute.Mem.used_setCell, Execute.Mem.used_ensure]
      obtain ⟨h1, h2, h3⟩ := foldl_covers ov l (a := putCount skip ov a c) (b := putCount skip ov b c) (by rw [hu, hu, h])
      refine ⟨h1, le_trans (by rw [hu]; exact le_max_left _ _) h2, fun h4 ↦ h3 ?_⟩
      rw [putCount_of_some skip ov hc]
      exact Execute.Mem.pages_ensure h4 c

/-- **The counts made serial.** -/
theorem Mrg.out {seg : Segment} {m0 n0 : Mem T} (h : Mrg X v m n) (h0 : Twin m0 n0) :
    Mrg X v (mergeMemOut m0 m seg skip) (mergeMemOut n0 n seg skip) := by
  have hov : mergeOverlay n0 seg skip = mergeOverlay m0 seg skip := by
    unfold mergeOverlay
    have : ∀ c, memCell n0 c = memCell m0 c := fun x ↦ by unfold memCell Mem.covered; rw [h0.cells, h0.used]
    simp only [this]
  have hc : ∀ (a b : Mem T) x, (mergeMemOut a b seg skip).cells x = ((seg.overlayKeys.foldl (putCount skip (mergeOverlay a seg skip)) b).cells x) := fun _ _ _ ↦ rfl
  have hst : ∀ (a b : Mem T) x, ((mergeMemOut a b seg skip).cells x).state = (b.cells x).state ∧ ((mergeMemOut a b seg skip).cells x).word = (b.cells x).word := fun a b x ↦ by
    rw [hc, foldl_putCount_cells]
    unfold pcCell
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have hl : ∀ (a b : Mem T), (mergeMemOut a b seg skip).links = b.links := fun _ _ ↦ foldl_putCount_links _ _ _ _
  have hcov := foldl_covers (skip := skip) (mergeOverlay m0 seg skip) seg.overlayKeys h.used
  have huse : (mergeMemOut m0 m seg skip).used = (mergeMemOut n0 n seg skip).used := by
    show _ = (seg.overlayKeys.foldl (putCount skip (mergeOverlay n0 seg skip)) n).used
    rw [hov]; exact hcov.1
  have um : m.used ≤ (mergeMemOut m0 m seg skip).used := hcov.2.1
  have wm : ∀ x, Wr (mergeMemOut m0 m seg skip) x ↔ Wr m x := fun x ↦ by unfold Wr; rw [(hst m0 m x).1]
  have wn : ∀ x, Wr (mergeMemOut n0 n seg skip) x ↔ Wr n x := fun x ↦ by unfold Wr; rw [(hst n0 n x).1]
  have om : ∀ x w, Ob (mergeMemOut m0 m seg skip) x w ↔ Ob m x w := fun x w ↦ by unfold Ob; simp only [wm, hl, (hst m0 m _).2]
  have on : ∀ x w, Ob (mergeMemOut n0 n seg skip) x w ↔ Ob n x w := fun x w ↦ by unfold Ob; simp only [wn, hl, (hst n0 n _).2]
  refine ⟨⟨funext fun x ↦ ?_, huse, ?_, fun x y ↦ ?_⟩, ⟨fun k hk hX ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩, ⟨fun k hk hX ↦ ?_, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩,
    fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_, fun x hx hne ↦ ?_, fun x w hx ↦ (om x w).2 (h.obN x w ((on x w).1 hx)), fun x w hx ↦ ?_,
    hcov.2.2 h.cover, ?_⟩
  · rw [hc, hc, hov, foldl_putCount_cells, foldl_putCount_cells, h.cells]
  · show max _ _ = max _ _
    rw [foldl_putCount_counts, foldl_putCount_counts, h.counts, hov]
  · unfold Live
    rw [wm, wm, wn, wn, hl, hl]
    exact h.live x y
  · rw [(hst m0 m k).1]; exact h.wm.above k (um.trans hk) hX
  · rw [hl] at hy; rw [wm]; exact h.wm.links x y hy
  · rw [hl] at hy; rw [(hst m0 m x).1]; exact h.wm.linked x y hy
  · rw [(hst n0 n k).1]; rw [← huse] at hk; exact h.wn.above k (h.used ▸ um.trans hk) hX
  · rw [hl] at hy; rw [wn]; exact h.wn.links x y hy
  · rw [hl] at hy; rw [(hst n0 n x).1]; exact h.wn.linked x y hy
  · rw [hl] at hy; exact (h.belowM x y hy).trans_le um
  · rw [hl] at hy; rw [← huse]; exact (h.belowN x y hy).trans_le (h.used ▸ um)
  · rw [wm] at hx; rw [hl] at hy ⊢; exact h.new x y hx hy
  · rw [wm] at hx; rw [hl]; exact h.pers x y hx hy
  · rw [wm] at hx ⊢; rw [hl] at hy; exact h.dead x y hx hy
  · rw [wm] at hx; rw [hl] at hne ⊢; exact h.ne x hx hne
  · rw [om, wm, (hst m0 m x).2]; exact h.keep x w hx
  · show (seg.overlayKeys.foldl _ m).g = (seg.overlayKeys.foldl _ n).g
    rw [foldl_putCount_g, foldl_putCount_g, h.g]

/-- **A merge that succeeds on `m` succeeds on `n`**, with the same run, and keeps `Mrg`. -/
theorem segMerge_mrg {s s' t : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat} {last : Bool} (h : Mrg X v s.1 t.1) (he : t.2 = s.2) (hm : segMerge s g p b last = some s')
    (hX : ∀ k, X k → X' k) (ha : ∀ k, max s.1.used g.2.1.used ≤ k → X' k → (s.1.cells k).state = .unwritten)
    (hL : ∀ x y, g.2.1.ownIn x = true → y ∈ g.2.1.links x → X' x ∧ (X' y ∨ Wr s.1 y) ∧ (s.1.cells x).state = .linked ∧ y < g.2.1.used)
    (hput : ∀ c e, Event.put c e ∈ g.2.1.events.toList → mergeSkip g.2.1 last c = false → X' c)
    (hlink : ∀ a b, Event.link a b ∈ g.2.1.events.toList → mergeSkip g.2.1 last a = false → mergeSkip g.2.1 last b = false → X' a ∧ X' b) :
    ∃ t', segMerge t g p b last = some t' ∧ Mrg X' v s'.1 t'.1 ∧ t'.2 = s'.2 := by
  obtain ⟨m1, hrep, -, -, -, -, -, hs'⟩ := segMerge_some hm
  obtain ⟨n1, hn1, h1⟩ := (h.mem0 hX ha hL).fold (fun ev he ↦ ⟨fun c e hc hs ↦ hput c e (hc ▸ he) hs, fun a b hab h1 h2 ↦ hlink a b (hab ▸ he) h1 h2⟩) hrep
  have hmc : ∀ x, memCell t.1 x = memCell s.1 x := fun x ↦ by unfold memCell Mem.covered; rw [h.cells, h.used]
  have hout := h1.out (skip := mergeSkip g.2.1 last) (seg := g.2.1) h.toTwin
  refine ⟨(mergeMemOut t.1 n1 g.2.1 (mergeSkip g.2.1 last), mergeRun t.2.1 g.1 (p.start b), t.2.2), ?_, by rw [hs']; exact hout, by rw [hs', he]⟩
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨n, run', ks'⟩ := t
  cases he
  obtain ⟨r, seg, lanes⟩ := g
  unfold segMerge at hm ⊢
  dsimp only at hm hmc hn1 ⊢
  simp only [hmc]
  have hskip : mergeSkip seg last = inRange (if last = true then (0, 0) else seg.next) := rfl
  rw [hskip] at hn1 ⊢
  generalize (if last = true then (0, 0) else seg.next) = held at hm hn1 ⊢
  split at hm
  · cases hm
  rename_i c1
  split at hm
  · cases hm
  rename_i c2
  split at hm
  · cases hm
  rename_i c3
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ← Array.foldlM_toList]
  split
  · rename_i hno
    cases hn1.symm.trans hno
  · rename_i n2 hn2
    obtain rfl : n1 = n2 := Option.some.inj (hn1.symm.trans hn2)
    unfold mergeMemOut mergeOverlay mergeRun
    simp only [hmc]
    rfl

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.segMerge_mrg
