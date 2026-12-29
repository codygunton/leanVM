module

public import ProverAsm.Model.Segments.Stale.Table
public import ProverAsm.Model.Segments.EmitSim
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegRowsSim
public import ProverAsm.Model.Segments.SegCounts
import ProverAsm.Heavy

/-!
# The serial walk from two memories with the same live links

`Sim Z pre m n`: `m` and `n` have the same cells, `used`, counts and live links; each stale link of `m` is one of `n` with the same word, or in `Z`; `m`'s unwritten reads are
`pre` and then `n`'s. Each operation that succeeds on `n` succeeds on `m` and keeps it, an unwritten read too, unless `n` then holds a cell of `Z` with another word than `Z`'s, or
its table passes `MAX_INDEX` (`Esc`): `twin_simulates`. So a serial piece from `n` is one from `m`, with the same rows (`reachRows_twin`).

With `Z` empty this compares two runs' memories; with `Z` the stale links of `m` it adds them to a run that has none.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Cell CellState Plan Run WalkState Machine Preserves Simulates walkStep walkStep_eq_M walkStepM walkStepM_pres walkStepM_sim walkStep_steps maxIndex maxSteps
  LawfulGPowTable ExecError interpStep interpHead)

@[expose] public section

/-- The same cells, `used`, highest count and live links. -/
structure Twin {T : Type} (m n : Mem T) : Prop where
  cells : m.cells = n.cells
  used : m.used = n.used
  counts : m.counts = n.counts
  live : ∀ x y, Live m x y ↔ Live n x y

/-- **`m` against `n`**, but for the stale links `Z` of `m` and its first unwritten reads `pre`. -/
structure Sim (Z : Nat → E → Prop) (pre : Array Nat) (m n : Mem GPow) : Prop extends Twin m n where
  goodM : Good m
  goodN : Good n
  obN : ∀ x w, Ob m x w → Ob n x w ∨ Z x w
  obM : ∀ x w, Ob n x w → Ob m x w
  reads : m.unwrittenReads = pre ++ n.unwrittenReads
  tableM : m.g.Inv
  tableN : n.g.Inv

/-- `n` holds a cell of `Z` with another word, or its table passes `MAX_INDEX`. -/
def Esc (Z : Nat → E → Prop) (n : Mem GPow) : Prop := (∃ x w, Z x w ∧ Wr n x ∧ (n.cells x).word ≠ w) ∨ Over n.g

end

public section

variable {T : Type} {Z : Nat → E → Prop} {pre : Array Nat} {m n m' n' : Mem GPow} {v : E} {c : Nat}

theorem wr_congr {a b : Mem T} (h : a.cells = b.cells) (x : Nat) : Wr a x ↔ Wr b x := by unfold Wr; rw [h]

theorem Twin.wr {a b : Mem T} (h : Twin a b) (x : Nat) : Wr a x ↔ Wr b x := wr_congr h.cells x

theorem Twin.symm {a b : Mem T} (h : Twin a b) : Twin b a := ⟨h.cells.symm, h.used.symm, h.counts.symm, fun x y ↦ (h.live x y).symm⟩

theorem Twin.trans {a b d : Mem T} (h : Twin a b) (h' : Twin b d) : Twin a d :=
  ⟨h.cells.trans h'.cells, h.used.trans h'.used, h.counts.trans h'.counts, fun x y ↦ (h.live x y).trans (h'.live x y)⟩

theorem Twin.isWritten {a b : Mem T} (h : Twin a b) (x : Nat) : a.isWritten x = b.isWritten x := by
  unfold Mem.isWritten Mem.covered; rw [h.cells, h.used]

theorem Twin.word {a b : Mem T} (h : Twin a b) (x : Nat) : a.word x = b.word x := by
  unfold Mem.word Mem.covered; rw [h.cells, h.used]

/-! ## A link -/

theorem ob_link (m : Mem T) {a b : Nat} (ha : ¬ Wr m a) (hb : ¬ Wr m b) {x : Nat} {w : E} : Ob (m.link a b) x w ↔ Ob m x w := by
  obtain ⟨h1, h2, -, h4, -⟩ := link_spec m a b
  unfold Ob
  simp only [h1, h2, h4]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy, hw, he⟩ ↦ ?_, fun ⟨y, hy, hw, he⟩ ↦ ⟨y, .inl hy, hw, he⟩⟩
  rcases hy with hy | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨y, hy, hw, he⟩
  · exact absurd hw hb
  · exact absurd hw ha

theorem Twin.link {a b : Mem T} (h : Twin a b) {x y : Nat} (hx : ¬ Wr b x) (hy : ¬ Wr b y) : Twin (a.link x y) (b.link x y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := link_spec a x y
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := link_spec b x y
  refine ⟨funext fun z ↦ ?_, by rw [h7, k7, h.used], ?_, fun p q ↦ ?_⟩
  · by_cases hz : z = x ∨ z = y
    · have e1 : ((a.link x y).cells z).state = .linked := by
        have hn : ¬ Wr (a.link x y) z := fun hw ↦ by
          have := (h.wr z).1 ((h1 z).1 hw)
          rcases hz with rfl | rfl
          · exact hx this
          · exact hy this
        have hu := h5 z (.inr hz)
        unfold Wr at hn
        cases hs : ((a.link x y).cells z).state
        · exact absurd hs hu
        · rfl
        · exact absurd hs hn
      have e2 : ((b.link x y).cells z).state = .linked := by
        have hn : ¬ Wr (b.link x y) z := fun hw ↦ by
          have := (k1 z).1 hw
          rcases hz with rfl | rfl
          · exact hx this
          · exact hy this
        have hu := k5 z (.inr hz)
        unfold Wr at hn
        cases hs : ((b.link x y).cells z).state
        · exact absurd hs hu
        · rfl
        · exact absurd hs hn
      have e3 : ((a.link x y).cells z).word = ((b.link x y).cells z).word := by rw [h2, k2, h.cells]
      have e4 : ((a.link x y).cells z).count = ((b.link x y).cells z).count := by rw [h3, k3, h.cells]
      generalize (a.link x y).cells z = p at e1 e3 e4 ⊢
      generalize (b.link x y).cells z = q at e2 e3 e4 ⊢
      cases p
      cases q
      cases e1
      cases e2
      cases e3
      cases e4
      rfl
    · have hz' := not_or.1 hz
      rw [h6 z hz'.1 hz'.2, k6 z hz'.1 hz'.2, h.cells]
  · have e1 := ((Mem.sameCounts_linkTo a x y).trans (Mem.sameCounts_linkTo _ y x)).2
    have e2 := ((Mem.sameCounts_linkTo b x y).trans (Mem.sameCounts_linkTo _ y x)).2
    exact e1.trans (h.counts.trans e2.symm)
  · have hl := h.live p q
    unfold Live at hl ⊢
    rw [h1, h1, h4, k1, k1, k4, h.wr p, h.wr q]
    rw [h.wr p, h.wr q] at hl
    constructor
    · rintro ⟨r1, r2, r3, r4 | r4⟩
      · exact ⟨r1, r2, r3, .inl (hl.1 ⟨r1, r2, r3, r4⟩).2.2.2⟩
      · exact ⟨r1, r2, r3, .inr r4⟩
    · rintro ⟨r1, r2, r3, r4 | r4⟩
      · exact ⟨r1, r2, r3, .inl (hl.2 ⟨r1, r2, r3, r4⟩).2.2.2⟩
      · exact ⟨r1, r2, r3, .inr r4⟩

/-! ## The operations keep `Sim` -/

namespace Sim

/-- An operation that keeps the links, and which cells are written, with their words. -/
private theorem access (h : Sim Z pre m n) (gm : Good m') (gn : Good n') (hc : m'.cells = n'.cells) (hu : m'.used = n'.used) (hk : m'.counts = n'.counts) (hlm : m'.links = m.links)
    (hln : n'.links = n.links) (hw : ∀ x, (Wr n' x ↔ Wr n x) ∧ (n'.cells x).word = (n.cells x).word) (hr : m'.unwrittenReads = pre ++ n'.unwrittenReads) (tm : m'.g.Inv) (tn : n'.g.Inv) :
    Sim Z pre m' n' := by
  have hwm : ∀ x, (Wr m' x ↔ Wr m x) ∧ (m'.cells x).word = (m.cells x).word := fun x ↦ by
    rw [wr_congr hc x, h.wr x, hc, h.cells]; exact hw x
  have o1 : ∀ x w, Ob m' x w ↔ Ob m x w := fun x w ↦ by unfold Ob; simp only [hwm, hlm]
  have o2 : ∀ x w, Ob n' x w ↔ Ob n x w := fun x w ↦ by unfold Ob; simp only [hw, hln]
  refine ⟨⟨hc, hu, hk, fun x y ↦ ?_⟩, gm, gn, fun x w hx ↦ ?_, fun x w hx ↦ ?_, hr, tm, tn⟩
  · have := h.live x y
    unfold Live at this ⊢
    simp only [hwm, hw, hlm, hln]
    exact this
  · rw [o2]; exact h.obN x w ((o1 x w).1 hx)
  · rw [o1]; exact h.obM x w ((o2 x w).1 hx)

theorem ensure (h : Sim Z pre m n) (c : Nat) : Sim Z pre (m.ensure c) (n.ensure c) :=
  h.access (h.goodM.ensure c) (h.goodN.ensure c) (by rw [Execute.Mem.cells_ensure, Execute.Mem.cells_ensure, h.cells]) (by rw [Execute.Mem.used_ensure, Execute.Mem.used_ensure, h.used])
    (by rw [Mem.counts_ensure, Mem.counts_ensure, h.counts]) (Execute.Mem.links_ensure c) (Execute.Mem.links_ensure c) (fun x ↦ by unfold Wr; rw [Execute.Mem.cells_ensure]; exact ⟨Iff.rfl, rfl⟩)
    (by rw [Execute.Mem.reads_ensure, Execute.Mem.reads_ensure]; exact h.reads) (by rw [Execute.Mem.g_ensure]; exact h.tableM) (by rw [Execute.Mem.g_ensure]; exact h.tableN)

theorem bump (h : Sim Z pre m n) (c : Nat) : Sim Z pre (m.bump c).2 (n.bump c).2 := by
  refine h.access (h.goodM.bump c) (h.goodN.bump c) (funext fun x ↦ ?_) ?_ ?_ Execute.bump_links Execute.bump_links (fun x ↦ ?_) ?_ ?_ ?_
  · rw [Execute.bump_cells, Execute.bump_cells, h.cells]
  · rw [Execute.bump_used, Execute.bump_used, Execute.Mem.used_ensure, Execute.Mem.used_ensure, h.used]
  · rw [Mem.bump_counts, Mem.bump_counts, h.counts, h.cells]
  · unfold Wr; rw [Execute.bump_cells]
    split
    · rename_i hx; subst hx; exact ⟨Iff.rfl, rfl⟩
    · exact ⟨Iff.rfl, rfl⟩
  · rw [Execute.bump_reads, Execute.bump_reads]; exact h.reads
  · rw [Execute.bump_g]; exact h.tableM
  · rw [Execute.bump_g]; exact h.tableN

theorem setG (h : Sim Z pre m n) {g g' : GPow} (h1 : g.Inv) (h2 : g'.Inv) : Sim Z pre { m with g := g } { n with g := g' } :=
  h.access (h.goodM.setG g) (h.goodN.setG g') h.cells h.used h.counts rfl rfl (fun _ ↦ ⟨Iff.rfl, rfl⟩) h.reads h1 h2

/-- The stale links after a read of the unwritten cell `c`: the old ones of the other cells, and the live links to `c`. -/
private theorem ob_read {k : Mem GPow} {c : Nat} (hc : ¬ Wr k c) (x : Nat) (w : E) :
    Ob (k.read c).2.2 x w ↔ (x ≠ c ∧ Ob k x w) ∨ (Live k x c ∧ (k.cells c).word = w) := by
  have hw : ∀ y, Wr (k.read c).2.2 y ↔ y = c ∨ Wr k y := fun y ↦ by
    unfold Wr; rw [Execute.read_cells]
    split
    · rename_i hy; exact ⟨fun _ ↦ .inl hy, fun _ ↦ rfl⟩
    · rename_i hy; exact ⟨.inr, fun h ↦ h.resolve_left hy⟩
  have hv : ∀ y, ((k.read c).2.2.cells y).word = (k.cells y).word := fun y ↦ by
    rw [Execute.read_cells]
    split
    · rename_i hy; subst hy; rfl
    · rfl
  unfold Ob Live
  simp only [hw, hv, Execute.read_links]
  constructor
  · rintro ⟨h1, y, hy, rfl | hyw, he⟩
    · exact .inr ⟨⟨fun h ↦ h1 (.inr h), hc, fun h ↦ h1 (.inl h), hy⟩, he⟩
    · exact .inl ⟨fun h ↦ h1 (.inl h), fun h ↦ h1 (.inr h), y, hy, hyw, he⟩
  · rintro (⟨h1, h2, y, hy, hyw, he⟩ | ⟨⟨h1, -, h2, hy⟩, he⟩)
    · exact ⟨fun h ↦ h.elim h1 h2, y, hy, .inr hyw, he⟩
    · exact ⟨fun h ↦ h.elim h2 h1, c, hy, .inl rfl, he⟩

/-- **A read keeps `Sim`**, of an unwritten cell too. -/
theorem read (h : Sim Z pre m n) (c : Nat) : (m.read c).1 = (n.read c).1 ∧ Sim Z pre (m.read c).2.2 (n.read c).2.2 := by
  have hcells : (m.read c).2.2.cells = (n.read c).2.2.cells := funext fun x ↦ by rw [Execute.read_cells, Execute.read_cells, h.cells]
  have hused : (m.read c).2.2.used = (n.read c).2.2.used := by
    rw [Execute.read_used, Execute.read_used, Execute.Mem.used_ensure, Execute.Mem.used_ensure, h.used]
  have hcounts : (m.read c).2.2.counts = (n.read c).2.2.counts := by rw [Mem.read_counts, Mem.read_counts, h.counts, h.cells]
  have hreads : (m.read c).2.2.unwrittenReads = pre ++ (n.read c).2.2.unwrittenReads := by
    rw [Execute.read_reads, Execute.read_reads, h.cells, h.reads]
    split
    · rfl
    · rw [Array.append_push]
  have tm : (m.read c).2.2.g.Inv := by rw [Execute.read_g]; exact h.tableM
  have tn : (n.read c).2.2.g.Inv := by rw [Execute.read_g]; exact h.tableN
  refine ⟨by rw [Execute.read_fst, Execute.read_fst, h.cells], ?_⟩
  by_cases hc : Wr n c
  · refine h.access (h.goodM.read c) (h.goodN.read c) hcells hused hcounts Execute.read_links Execute.read_links (fun x ↦ ?_) hreads tm tn
    unfold Wr; rw [Execute.read_cells]
    split
    · rename_i hx; subst hx; exact ⟨iff_of_true rfl hc, rfl⟩
    · exact ⟨Iff.rfl, rfl⟩
  · have hcm : ¬ Wr m c := fun hw ↦ hc ((h.wr c).1 hw)
    refine ⟨⟨hcells, hused, hcounts, fun x y ↦ ?_⟩, h.goodM.read c, h.goodN.read c, fun x w hx ↦ ?_, fun x w hx ↦ ?_, hreads, tm, tn⟩
    · have hl := h.live x y
      have hw : ∀ z, (¬ Wr (m.read c).2.2 z ↔ z ≠ c ∧ ¬ Wr m z) ∧ (¬ Wr (n.read c).2.2 z ↔ z ≠ c ∧ ¬ Wr n z) := fun z ↦ by
        unfold Wr; rw [Execute.read_cells, Execute.read_cells]
        by_cases hz : z = c <;> simp [hz]
      unfold Live at hl ⊢
      rw [(hw x).1, (hw y).1, (hw x).2, (hw y).2, Execute.read_links, Execute.read_links]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, d, e⟩
        obtain ⟨p, q, -, r⟩ := hl.1 ⟨a2, b2, d, e⟩
        exact ⟨⟨a1, p⟩, ⟨b1, q⟩, d, r⟩
      · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, d, e⟩
        obtain ⟨p, q, -, r⟩ := hl.2 ⟨a2, b2, d, e⟩
        exact ⟨⟨a1, p⟩, ⟨b1, q⟩, d, r⟩
    · rw [ob_read hc]
      rcases (ob_read hcm x w).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (h.obN x w h2).imp_left fun h3 ↦ .inl ⟨h1, h3⟩
      · exact .inl (.inr ⟨(h.live x c).1 h1, by rw [← h.cells]; exact h2⟩)
    · rw [ob_read hcm]
      rcases (ob_read hc x w).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, h.obM x w h2⟩
      · exact .inr ⟨(h.live x c).2 h1, by rw [h.cells]; exact h2⟩

/-- **A store keeps `Sim`**, or leaves a cell of `Z` with another word. -/
theorem put (h : Sim Z pre m n) (hp : n.put c v = .ok n') : Esc Z n' ∨ ∃ m', m.put c v = .ok m' ∧ Sim Z pre m' n' := by
  by_cases hE : Esc Z n'
  · exact .inl hE
  have wm := h.goodM.within
  have wn := h.goodN.within
  obtain ⟨m', hm', hc, hl⟩ := put_twin wn wm trivial h.cells (fun x y ↦ (h.live x y).symm) hp fun x w hx hw ↦ by
    rcases h.obN x w hx with ho | hz
    · exact ob_put wn trivial hp ho hw
    · by_contra hne
      exact hE (.inl ⟨x, w, hz, hw, hne⟩)
  have o1 : ∀ {x : Nat} {w : E}, ¬ Wr m' x → (Ob m' x w ↔ Ob m x w) := fun hx ↦ ob_put_iff wm trivial h.goodM.live hm' hx
  have o2 : ∀ {x : Nat} {w : E}, ¬ Wr n' x → (Ob n' x w ↔ Ob n x w) := fun hx ↦ ob_put_iff wn trivial h.goodN.live hp hx
  refine .inr ⟨m', hm', ⟨hc, ?_, ?_, fun x y ↦ (hl x y).symm⟩, h.goodM.put hm', h.goodN.put hp, fun x w hx ↦ ?_, fun x w hx ↦ ?_, ?_, by rw [put_g hm']; exact h.tableM,
    by rw [put_g hp]; exact h.tableN⟩
  · rw [put_used_eq wm trivial h.goodM.below hm', put_used_eq wn trivial h.goodN.below hp, h.used]
  · rw [(Mem.sameCounts_put hm').2, (Mem.sameCounts_put hp).2, h.counts]
  · exact (h.obN x w ((o1 hx.1).1 hx)).imp_left fun h1 ↦ (o2 fun hw ↦ hx.1 ((wr_congr hc x).2 hw)).2 h1
  · exact (o1 fun hw ↦ hx.1 ((wr_congr hc x).1 hw)).2 (h.obM x w ((o2 hx.1).1 hx))
  · rw [Execute.Mem.reads_put hm', Execute.Mem.reads_put hp]; exact h.reads

theorem link (h : Sim Z pre m n) {a b : Nat} (ha : ¬ Wr n a) (hb : ¬ Wr n b) : Sim Z pre (m.link a b) (n.link a b) := by
  have ha' : ¬ Wr m a := fun hw ↦ ha ((h.wr a).1 hw)
  have hb' : ¬ Wr m b := fun hw ↦ hb ((h.wr b).1 hw)
  refine ⟨h.toTwin.link ha hb, h.goodM.link ha' hb', h.goodN.link ha hb, fun x w hx ↦ ?_, fun x w hx ↦ ?_, ?_, ?_, ?_⟩
  · rw [ob_link n ha hb]; exact h.obN x w ((ob_link m ha' hb').1 hx)
  · rw [ob_link m ha' hb']; exact h.obM x w ((ob_link n ha hb).1 hx)
  · show ((m.linkTo a b).linkTo b a).unwrittenReads = pre ++ ((n.linkTo a b).linkTo b a).unwrittenReads
    rw [Execute.Mem.linkTo_reads, Execute.Mem.linkTo_reads, Execute.Mem.linkTo_reads, Execute.Mem.linkTo_reads]; exact h.reads
  · show ((m.linkTo a b).linkTo b a).g.Inv
    rw [linkTo_g, linkTo_g]; exact h.tableM
  · show ((n.linkTo a b).linkTo b a).g.Inv
    rw [linkTo_g, linkTo_g]; exact h.tableN

theorem derefCell (h : Sim Z pre m n) {a b : Nat} (hp : n.derefCell a b = .ok n') : Esc Z n' ∨ ∃ m', m.derefCell a b = .ok m' ∧ Sim Z pre m' n' := by
  unfold Mem.derefCell
  rw [h.isWritten a, h.isWritten b, h.word a, h.word b]
  rcases derefCell_cases hp with ⟨ha, hp⟩ | ⟨ha, hb, hp⟩ | ⟨ha, hb, rfl⟩
  · simp only [ha, ↓reduceIte]
    exact h.put hp
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    exact h.put hp
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    exact .inr ⟨_, rfl, h.link (not_wr_of h.goodN.within trivial ha) (not_wr_of h.goodN.within trivial hb)⟩

end Sim

/-! ## The machine -/

private theorem esc_keeps (hE : Esc Z n) (hw : Mem.KeepsWritten n n') (hg : Over n.g → Over n'.g) : Esc Z n' := by
  rcases hE with ⟨x, w, hz, hx, hne⟩ | hE
  · obtain ⟨h1, h2⟩ := hw x hx
    exact .inl ⟨x, w, hz, h1, by rw [h2]; exact hne⟩
  · exact .inr (hg hE)

/-- Another table, past `MAX_INDEX` where the old one is, keeps the escape. -/
private theorem esc_table (h : Esc Z n) (g : GPow) (hg : Over n.g → Over g) : Esc Z { n with g := g } := h.imp id hg

/-- Each operation keeps the escape. -/
theorem esc_preserves : Preserves (M := Mem GPow) (Esc Z) where
  ensure n c h := esc_keeps h (Mem.keeps_ensure n c) fun h ↦ by show Over (n.ensure c).g; rw [Execute.Mem.g_ensure]; exact h
  written _ _ h := h
  get _ _ h := h
  read n c h := esc_keeps h (Mem.keeps_read n c) fun h ↦ by show Over (n.read c).2.2.g; rw [Execute.read_g]; exact h
  put _ _ _ _ h hs := esc_keeps h (Mem.keeps_put hs) fun h ↦ by rw [put_g hs]; exact h
  bump n c h := esc_keeps h (Mem.keeps_bump n c) fun h ↦ by show Over (n.bump c).2.g; rw [Execute.bump_g]; exact h
  derefCell n a b n' h hs := esc_keeps h (Mem.keeps_derefCell hs) fun h ↦ by
    rcases derefCell_cases hs with ⟨-, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, rfl⟩
    · rw [put_g h1]; exact h
    · rw [put_g h1]; exact h
    · show Over ((n.linkTo a b).linkTo b a).g
      rw [linkTo_g, linkTo_g]; exact h
  row _ _ h := h
  gNote n k h := gNote_ind (P := Esc Z) (Q := fun g ↦ Over n.g → Over g) (fun h ↦ h.table_note k) (esc_table h)
  gGrow n k h := gGrow_ind (P := Esc Z) (Q := fun g ↦ Over n.g → Over g) (fun h ↦ h.table_growTo k) (esc_table h)
  gPow _ _ h := h
  gLogBelow n x b h := gLogBelow_ind (P := Esc Z) (Q := fun g ↦ Over n.g → Over g) (fun h ↦ h.table_logBelow x b) (esc_table h)

/-- **The walk on `m` simulates the walk on `n`.** -/
theorem twin_simulates : Simulates (M := Mem GPow) (N := Mem GPow) (Esc Z) (Sim Z pre) where
  esc := esc_preserves
  ensure _ _ c h := .inr (h.ensure c)
  written _ _ c h := .inr ⟨h.isWritten c, h⟩
  get _ _ c h := .inr ⟨h.word c, h⟩
  read _ _ c h := .inr (h.read c)
  put _ _ _ _ _ h hp := h.put hp
  bump _ _ c h := .inr (h.bump c)
  derefCell _ _ _ _ _ h hp := h.derefCell hp
  row _ _ _ h := .inr h
  gNote m n k h := by
    by_cases hk : k < maxIndex
    · exact .inr (h.setG (h.tableM.note hk).1 (h.tableN.note hk).1)
    · exact .inl (.inr (over_note n.g (Nat.le_of_not_lt hk)))
  gGrow m n k h := by
    by_cases hk : k < maxIndex
    · exact .inr (h.setG (h.tableM.growTo hk).1 (h.tableN.growTo hk).1)
    · exact .inl (.inr (over_growTo n.g (Nat.le_of_not_lt hk)))
  gNotePow m n k h := by
    by_cases hk : k < maxIndex
    · refine .inr ⟨?_, h.setG (h.tableM.note hk).1 (h.tableN.note hk).1⟩
      exact (LawfulGPowTable.pow_note (T := GPow) h.tableM hk).trans (LawfulGPowTable.pow_note (T := GPow) h.tableN hk).symm
    · exact .inl (.inr (over_note n.g (Nat.le_of_not_lt hk)))
  gGrowPow m n k h := by
    by_cases hk : k < maxIndex
    · refine .inr ⟨?_, h.setG (h.tableM.growTo hk).1 (h.tableN.growTo hk).1⟩
      exact (LawfulGPowTable.pow_growTo (T := GPow) h.tableM hk).trans (LawfulGPowTable.pow_growTo (T := GPow) h.tableN hk).symm
    · exact .inl (.inr (over_growTo n.g (Nat.le_of_not_lt hk)))
  gLogBelow m n x b hb h := by
    refine .inr ⟨gLogBelow_fst (T := GPow) h.tableM h.tableN hb, ?_⟩
    refine gLogBelow_ind (P := fun k ↦ Sim Z pre k (Machine.gLogBelow n x b).2) (Q := LawfulGPowTable.Inv) (LawfulGPowTable.inv_logBelow h.tableM hb) fun g hg ↦ ?_
    exact gLogBelow_ind (P := fun k ↦ Sim Z pre { m with g := g } k) (Q := LawfulGPowTable.Inv) (LawfulGPowTable.inv_logBelow h.tableN hb) fun g' hg' ↦ h.setG hg hg'
  abandoned _ _ _ := rfl

/-! ## Serial pieces -/

variable {plan : Plan} {prog : LeanIsaProgram} {s s' t : WalkState GPow}

/-- The serial walk keeps the escape. -/
theorem reaches_esc (h : Reaches (execInterp plan) s s') (hE : Esc Z s.1) : Esc Z s'.1 := by
  induction h with
  | refl => exact hE
  | step _ hst _ ih => exact ih (walkStepM_pres esc_preserves hE ((walkStep_eq_M _ _ _ _).trans hst))

private theorem shift_zero (r : Run) : r.shift 0 (fun _ ↦ 0) = r := by
  cases r
  simp only [Run.shift, Nat.zero_add]

/-- **A pass from `s` is one from `t`**, with the same row. -/
theorem step_twin (hsz : plan.prog.size ≤ maxIndex) (h : Sim Z pre t.1 s.1) (he : t.2 = s.2) (hst : (execInterp plan).step s = .ok s') (hE : ¬ Esc Z s'.1) :
    ∃ t', (execInterp plan).step t = .ok t' ∧ Sim Z pre t'.1 s'.1 ∧ t'.2 = s'.2 ∧ serialRow plan prog t = serialRow plan prog s := by
  obtain ⟨m, r, ks⟩ := t
  obtain ⟨n, r', ks'⟩ := s
  obtain ⟨n1, r1, ks1⟩ := s'
  cases he
  have hs : walkStepM plan ks n r = .ok (n1, r1, ks1) := (walkStep_eq_M _ _ _ _).trans hst
  have hlim : 0 + r.steps < maxSteps := by have := (Execute.walkStepM_steps hs).2; omega
  have hE1 := Execute.walkStepE_of_M (prog := prog) hs
  rcases Execute.walkStepE_sim (twin_simulates (Z := Z) (pre := pre)) (d := 0) (bc := fun _ ↦ 0) (pre := #[]) hsz h hE1 hlim with h1 | ⟨m1, hm1, h1⟩
  · exact absurd h1 hE
  · rw [shift_zero, shift_zero, Array.empty_append, Array.empty_append] at hm1
    have hm2 : walkStepM plan ks m r = .ok (m1, r1, ks1) := by rw [← Execute.walkStepE_fst plan prog, hm1]; rfl
    refine ⟨(m1, r1, ks1), (walkStep_eq_M _ _ _ _).symm.trans hm2, h1, rfl, ?_⟩
    have hem : memEmit plan prog (m, r, ks) = memEmit plan prog (n, r, ks) := by
      show Execute.passEmit plan prog ks m r = Execute.passEmit plan prog ks n r
      unfold Execute.passEmit
      rw [hm1, hE1]
    unfold serialRow
    rw [hem]
    show (⟨_, Trace.readCountsN _ m.cnt, _⟩ : Trace.CountRow) = ⟨_, Trace.readCountsN _ n.cnt, _⟩
    have : m.cnt = n.cnt := funext fun c ↦ congrArg Cell.count (congrFun h.cells c)
    rw [this]

/-- **A serial piece from `s` is one from `t`**, with the same rows. -/
theorem reachRows_twin (hsz : plan.prog.size ≤ maxIndex) {rs : List Trace.CountRow} (hr : ReachRows (execInterp plan) (serialRow plan prog) s s' rs) :
    ∀ {t : WalkState GPow}, Sim Z pre t.1 s.1 → t.2 = s.2 → ¬ Esc Z s'.1 →
      ∃ t', ReachRows (execInterp plan) (serialRow plan prog) t t' rs ∧ Sim Z pre t'.1 s'.1 ∧ t'.2 = s'.2 := by
  induction hr with
  | refl => exact fun h he _ ↦ ⟨_, .refl _, h, he⟩
  | @step s s1 s' rs hh hst hr ih =>
    intro t h he hE
    obtain ⟨t1, h1, h2, h3, h4⟩ := step_twin (prog := prog) hsz h he hst fun h ↦ hE (reaches_esc hr.reaches h)
    obtain ⟨t', g1, g2, g3⟩ := ih h2 h3 hE
    refine ⟨t', ?_, g2, g3⟩
    rw [← h4]
    refine .step ?_ h1 g1
    show Execute.walkHead plan t.2.1 = _
    rw [he]
    exact hh

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.twin_simulates
#guard_axioms ProverAsm.Model.Segments.Stale.reachRows_twin
