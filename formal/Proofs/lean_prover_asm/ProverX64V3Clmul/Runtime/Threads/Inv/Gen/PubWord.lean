import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.PubQuiet

/-!
# After the publication: the locked steps on the pool's words

Each a locked step on memory (`sd_word`) setting one word, every other tracked byte kept: a worker's join (the
entry word one more: a ghost join), a ticket drawn (the counter `b` more: the claim of that ticket goes from not
drawn to held), a worker's exit (`exited` one more), thread 0's bump of the generation and its close (the entry
word's closed bit, the joins frozen in its hand).
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

/-- Two multiples of `b`, the one below the other, are `b` apart at least. -/
theorem mul_step {b c c' : Nat} (h : c % b = 0) (h' : c' % b = 0) (hlt : c < c') : c + b ≤ c' := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero h'
  have : q < q' := Nat.lt_of_mul_lt_mul_left hlt
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this

section
variable (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) {S S' : Sys L M B G} {ps : Nat → Ph}
  {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
  {l : L} {g : G} {es : List B} (hsd : SD A S S' i (ls i) g es) (hpv : PvK A R C P Hb S S' i)
  (hd : A.direct (ls i))
include hL hC hok hP hi hsd hpv hd

omit hi in
/-- The common part of a locked step on the word at `a`: thread `i`'s view was memory, every buffer stays, every
tracked byte off the word keeps its value, the claims' bytes in every view. -/
private theorem word_common {a : BitVec 64} (ha : ∀ x, In8 a x → P.Wd x) {v : Nat}
    (hs : Sets A R P (S.view A i) es a v) :
    S.view A i = S.mem ∧ (∀ j, S'.buf j = S.buf j) ∧
    (∀ b, (∀ x, In8 b x → P.Trk x ∧ ¬ In8 a x) → W R S' b = W R S b) ∧ W R S' a = v ∧
    Agree R P.rd S'.mem V ∧ Agree R P.X S'.mem S.mem ∧ ∀ (p' : Ph) c, ¬ p'.holds c → ¬ (ps i).holds c →
      (P.Cl c → (W R S P.ctr ≤ c → W R S' P.ctr ≤ c) → (c < W R S P.ctr → c < W R S' P.ctr) →
        ClaimSt A R P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) c) := by
  obtain ⟨hb, hbuf, hmem, hview, hW⟩ := sd_word hL hsd hd hs
  have hxa : ∀ x, P.X x → ¬ In8 a x := fun x hx ha' ↦ hok.wX x (ha x ha') hx
  refine ⟨by simp [Sys.view, hb, Arch.view], hbuf, fun b hb' ↦ W_congr fun x hx ↦ hmem x (hb' x hx).1 (hb' x hx).2,
    hW, fun x hx ↦ (hmem x (Site.trk_rd hx) (hxa x (.inl hx))).trans (hP.rd x hx),
    fun x hx ↦ hmem x (.inl hx) (hxa x hx),
    fun p' c hp' hpi hc hu hd' ↦ claimSt_next hC (hP.claims c hc) hpv (fun j hj ↦ upd_ne ps p' hj)
      (fun j hj ↦ upd_ne ls l hj) (fun h ↦ absurd h (by rw [upd_same]; exact fun h ↦ h.elim hpi hp'))
      (fun x hx ↦ hmem x (Site.trk_wr hc hx) (hxa x (.inr ⟨c, hc, hx⟩)))
      (fun j _ x hx ↦ hview j x (Site.trk_xc hc hx) (hxa x (hx.elim .inl fun h ↦ .inr ⟨c, hc, h⟩)))
      (fun j _ hn ↦ by unfold NoW; rw [hbuf j]; exact hn) hu hd' (fun _ _ ↦ rfl) id⟩

/-- **A worker's join**: the entry word one more, the worker joined, one more ghost join. -/
theorem pub_join (hp : ps i = .gated) (hk : Keep C (ls i) l) (hnc : ¬ Closed (wd (R.byte (S.view A i)) P.ent))
    (hs : Sets A R P (S.view A i) es P.ent (wd (R.byte (S.view A i)) P.ent + 1)) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i .take) (upd ls i l) (upd jc i (jc i + 1)) := by
  obtain ⟨hv, hbuf, hw, hW, hrd, -, hcl⟩ := word_common (l := l) hL hC hok hP hsd hpv hd (fun x ↦ Site.wd_ent) hs
  rw [hv] at hnc hW
  change ¬ Closed (W R S P.ent) at hnc
  change W R S' P.ent = W R S P.ent + 1 at hW
  have h0 : i ≠ 0 := fun h ↦ by have := hP.p0; rw [← h, hp] at this; cases this
  have hps : ∀ j, j ≠ i → upd ps i .take j = ps j := fun j hj ↦ upd_ne ps _ hj
  have hJ := nJ_next hi hps
  have hX := nX_next hi hps
  simp only [upd_same, h0, ↓reduceIte, hp, Ph.jn, Ph.xs, Bool.toNat_false, Bool.toNat_true] at hJ hX
  have hcl0 : (ps 0).cl0 = false := by
    have := hP.ent
    cases h : (ps 0).cl0
    · rfl
    · simp only [h, ↓reduceIte] at this; exact absurd (by unfold Closed; omega) hnc
  have hs1 := sumTo_upd (f := jc) (g := upd jc i (jc i + 1)) hi (fun j _ hj ↦ (upd_ne jc _ hj).symm)
  simp only [upd_same] at hs1
  have hs2 : sumTo (fun j ↦ upd jc i (jc i + 1) j) P.T = sumTo (upd jc i (jc i + 1)) P.T := rfl
  have eg := hw P.gen fun x hx ↦ ⟨Site.trk_gen hx, fun h ↦ hok.eg x h hx⟩
  have ex := hw P.exi fun x hx ↦ ⟨Site.trk_exi hx, (hok.ee x hx).1⟩
  have ec := hw P.ctr fun x hx ↦ ⟨Site.trk_ctr hx, (hok.ce x hx).2.1⟩
  have h0' : upd ps i .take 0 = ps 0 := hps 0 (Ne.symm h0)
  refine pub_next hP hps (fun j hj ↦ upd_ne ls l hj) (fun j hj ↦ upd_ne jc _ hj) (fun j _ ↦ hbuf j)
    (fun h ↦ absurd h h0) (fun _ ↦ by rw [upd_same]; rfl) (by rw [eg, hP.gen, h0']) (Nat.le_of_eq eg.symm)
    (fun _ _ ↦ by rw [upd_same, eg, hk.1]; exact hP.rem i (by omega) hi (by rw [hp]; decide))
    (fun h1 ↦ by
      have := (hP.cap i h1 hi).2.2 hp
      simp [upd_same, hk.1]; omega)
    (by rw [upd_ne jc _ (Ne.symm h0)]; exact hP.jc0)
    (by rw [hW, hP.ent, h0', hcl0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    (by rw [ex]; have := hP.bal; omega)
    (fun j hj ↦ by rw [h0'] at hj; have := hP.ent; rw [hj] at this hcl0; cases hcl0)
    (fun ho ↦ by rw [h0'] at ho; rw [ho] at hcl0; cases hcl0)
    (by rw [ec, ex, show nX P (upd ps i .take) = nX P ps by omega]; exact hP.ctr) (Nat.le_of_eq ec.symm)
    (fun c hc ↦ by rw [upd_same] at hc; cases hc) (fun c hc ↦ by rw [upd_same] at hc; cases hc)
    (fun c hc ↦ by rw [upd_same] at hc; cases hc) hrd
    (fun e he ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at he; cases he)
    (fun c hc ↦ hcl .take c (fun h ↦ h) (fun h ↦ by rw [hp] at h; exact h) hc (by rw [ec]; exact id)
      (by rw [ec]; exact id))
    (fun g hg ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at hg; cases hg)
    (fun h ↦ by rw [ec]; exact hP.drawn (by rwa [h0'] at h))

/-- **A ticket drawn**: the counter `b` more (no wrap: `Site.Ok.room`), the claim of the ticket held. -/
theorem pub_xadd (hp : ps i = .take) (hk : Keep C (ls i) l)
    (hs : Sets A R P (S.view A i) es P.ctr ((wd (R.byte (S.view A i)) P.ctr + P.b) % 2 ^ 64)) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i (.got (W R S P.ctr))) (upd ls i l) jc := by
  obtain ⟨hv, hbuf, hw, hW, hrd, hX, hcl⟩ := word_common (l := l) hL hC hok hP hsd hpv hd (fun x ↦ Site.wd_ctr) hs
  rw [hv] at hW
  change W R S' P.ctr = (W R S P.ctr + P.b) % 2 ^ 64 at hW
  have hroom := pub_room hP
  have hc := hP.ctr
  have hb1 := hok.b1
  have hr := hok.room
  rw [Nat.mul_succ] at hr
  rw [Nat.mod_eq_of_lt (by omega)] at hW
  have hps : ∀ j, j ≠ i → upd ps i (.got (W R S P.ctr)) j = ps j := fun j hj ↦ upd_ne ps _ hj
  have eg := hw P.gen fun x hx ↦ ⟨Site.trk_gen hx, fun h ↦ (hok.ce x h).2.2 hx⟩
  have ex := hw P.exi fun x hx ↦ ⟨Site.trk_exi hx, fun h ↦ (hok.ce x h).1 hx⟩
  have en := hw P.ent fun x hx ↦ ⟨Site.trk_ent hx, fun h ↦ (hok.ce x h).2.1 hx⟩
  have h0' : (upd ps i (.got (W R S P.ctr)) 0).cl0 = (ps 0).cl0 ∧
      (upd ps i (.got (W R S P.ctr)) 0 = .bump ↔ ps 0 = .bump) ∧
      ∀ p, upd ps i (.got (W R S P.ctr)) 0 = p → p = ps 0 ∨ p = .got (W R S P.ctr) := by
    rw [upd0]
    split
    · rename_i h0; rw [← h0, hp]; simp [Ph.cl0]
    · simp
  have hJ' : nJ P (upd ps i (.got (W R S P.ctr))) = nJ P ps := nJ_any hi (by rw [hp]; rfl)
  have hnX := nX_any (ps := ps) (p' := .got (W R S P.ctr)) hi (by rw [hp]; rfl) rfl
  simp only [hp, Ph.xs, Bool.toNat_false, Nat.add_zero] at hnX
  refine pub_next hP hps (fun j hj ↦ upd_ne ls l hj) (fun _ _ ↦ rfl) (fun j _ ↦ hbuf j)
    (fun h ↦ by subst h; rw [upd_same]; rfl) (fun _ ↦ by rw [upd_same]; rfl)
    (by rw [eg, hP.gen]; simp only [h0'.2.1]) (Nat.le_of_eq eg.symm)
    (fun h1 _ ↦ by rw [upd_same, eg, hk.1]; exact hP.rem i h1 hi (by rw [hp]; decide))
    (fun h1 ↦ by have := (hP.cap i h1 hi).2.1; simp [upd_same, hk.1]; omega) hP.jc0
    (by rw [en, hP.ent, h0'.1]) (by rw [ex, hJ']; exact hP.bal)
    (fun j hj ↦ by
      rcases h0'.2.2 _ hj with h | h
      · exact hP.wait j h.symm
      · cases h)
    (fun ho ↦ by
      rcases h0'.2.2 _ ho with h | h
      · rw [hJ']; exact hP.out h.symm
      · cases h)
    (by
      rw [hW, ex, hnX]
      refine ⟨by rw [Nat.add_mod_right]; exact hc.1, ?_⟩
      by_cases hn : P.n ≤ W R S P.ctr
      · simp only [hn, decide_true, Bool.toNat_true]
        rw [show W R S P.exi + (nX P ps + 1) + 1 = (W R S P.exi + nX P ps + 1) + 1 by omega, Nat.mul_succ]
        omega
      · have : P.b ≤ P.b * (W R S P.exi + (nX P ps + (decide (P.n ≤ W R S P.ctr)).toNat) + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega)
    (by omega)
    (fun c hc' ↦ by
      rw [upd_same] at hc'; cases hc'; rw [hW]; exact ⟨hP.ctr.1, by omega⟩)
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc')
    (fun c hc' j hj _ hjc ↦ by
      rw [upd_same] at hc'; cases hc'; exact absurd (hP.tick j _ hj hjc).2 (Nat.lt_irrefl _)) hrd
    (fun e he ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at he; cases he)
    (fun c hc' ↦ ?_)
    (fun g hg ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at hg; cases hg)
    (fun h ↦ by
      rw [hW]; rw [upd0] at h
      split at h
      · simp only [Ph.d0, decide_eq_true_eq] at h; omega
      · have := hP.drawn h; omega)
  by_cases hcc : c = W R S P.ctr
  · subst hcc
    rcases hP.claims _ hc' with ⟨-, h2, h3⟩ | ⟨j, hj, h1, -⟩ | ⟨j, hj, h1, -⟩ | ⟨h0, -⟩
    · refine .inr (.inl ⟨i, hi, by rw [upd_same], fun x hx ↦ (hX x (.inr ⟨_, hc', hx⟩)).trans (h2 x hx),
        fun j hj e he ↦ by rw [hbuf j] at he; exact h3 j hj e he⟩)
    · exact absurd (hP.tick j _ hj (by rw [h1]; rfl)).2 (Nat.lt_irrefl _)
    · exact absurd (hP.tick j _ hj (by rw [h1]; rfl)).2 (Nat.lt_irrefl _)
    · exact absurd h0 (Nat.lt_irrefl _)
  · refine hcl _ c (fun h ↦ hcc (Eq.symm h)) (fun h ↦ by rw [hp] at h; exact h) hc'
      (fun h ↦ by rw [hW]; exact mul_step hc.1 hc'.2 (Nat.lt_of_le_of_ne h (Ne.symm hcc)))
      (fun h ↦ by rw [hW]; omega)

/-- **A worker's exit**: `exited` one more, the worker no longer joined. -/
theorem pub_exit (hp : ps i = .exit) (hk : Keep C (ls i) l)
    (hs : Sets A R P (S.view A i) es P.exi ((wd (R.byte (S.view A i)) P.exi + 1) % 2 ^ 64)) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i .idle) (upd ls i l) jc := by
  obtain ⟨hv, hbuf, hw, hW, hrd, -, hcl⟩ := word_common (l := l) hL hC hok hP hsd hpv hd (fun x ↦ Site.wd_exi) hs
  rw [hv] at hW
  change W R S' P.exi = (W R S P.exi + 1) % 2 ^ 64 at hW
  have h0 : i ≠ 0 := fun h ↦ by have := hP.p0; rw [← h, hp] at this; cases this
  have h3 := pub_sum3 hP
  have hT := hok.T3
  have hbal := hP.bal
  unfold closedBit at hT
  rw [Nat.mod_eq_of_lt (by omega)] at hW
  have hps : ∀ j, j ≠ i → upd ps i .idle j = ps j := fun j hj ↦ upd_ne ps _ hj
  have hJ := nJ_next hi hps
  have hX' := nX_next hi hps
  simp only [upd_same, hp, h0, ↓reduceIte, Ph.jn, Ph.xs, Bool.toNat_false, Bool.toNat_true] at hJ hX'
  have eg := hw P.gen fun x hx ↦ ⟨Site.trk_gen hx, fun h ↦ (hok.ee x h).2 hx⟩
  have en := hw P.ent fun x hx ↦ ⟨Site.trk_ent hx, fun h ↦ (hok.ee x h).1 hx⟩
  have ec := hw P.ctr fun x hx ↦ ⟨Site.trk_ctr hx, (hok.ce x hx).1⟩
  have h0' : upd ps i .idle 0 = ps 0 := hps 0 (Ne.symm h0)
  refine pub_next hP hps (fun j hj ↦ upd_ne ls l hj) (fun _ _ ↦ rfl) (fun j _ ↦ hbuf j)
    (fun h ↦ absurd h h0) (fun _ ↦ by rw [upd_same]; rfl) (by rw [eg, hP.gen, h0']) (Nat.le_of_eq eg.symm)
    (fun h1 _ ↦ by rw [upd_same, eg, hk.1]; exact hP.rem i h1 hi (by rw [hp]; decide))
    (fun h1 ↦ by have := (hP.cap i h1 hi).2.1; simp [upd_same, hk.1]; omega) hP.jc0
    (by rw [en, hP.ent, h0']) (by rw [hW]; omega)
    (fun j hj ↦ hP.wait j (by rwa [h0'] at hj))
    (fun ho ↦ by rw [h0'] at ho; have := hP.out ho; omega)
    (by rw [ec, hW, show nX P (upd ps i .idle) = nX P ps - 1 by omega,
      show W R S P.exi + 1 + (nX P ps - 1) = W R S P.exi + nX P ps by omega]; exact hP.ctr)
    (Nat.le_of_eq ec.symm)
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc') (fun c hc' ↦ by rw [upd_same] at hc'; cases hc')
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc') hrd
    (fun e he ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at he; cases he)
    (fun c hc' ↦ hcl .idle c (fun h ↦ h) (fun h ↦ by rw [hp] at h; exact h) hc' (by rw [ec]; exact id)
      (by rw [ec]; exact id))
    (fun g hg ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at hg; cases hg)
    (fun h ↦ by rw [ec]; exact hP.drawn (by rwa [h0'] at h))

/-- **Thread 0's bump of the generation**: `G0 + 1`. -/
theorem pub_bump (hp : ps i = .bump) (hk : Keep C (ls i) l)
    (hs : Sets A R P (S.view A i) es P.gen ((wd (R.byte (S.view A i)) P.gen + 1) % 2 ^ 64)) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i .wake) (upd ls i l) jc := by
  obtain ⟨hv, hbuf, hw, hW, hrd, -, hcl⟩ := word_common (l := l) hL hC hok hP hsd hpv hd (fun x ↦ Site.wd_gen) hs
  rw [hv] at hW
  change W R S' P.gen = (W R S P.gen + 1) % 2 ^ 64 at hW
  have h0 : i = 0 := Classical.byContradiction fun h ↦ by
    have := hP.pw i (by omega) hi; rw [hp] at this; cases this
  subst h0
  have hg := hP.gen
  simp only [hp, ↓reduceIte] at hg
  rw [hg, Nat.mod_eq_of_lt hok.g1] at hW
  have hps : ∀ j, j ≠ 0 → upd ps 0 .wake j = ps j := fun j hj ↦ upd_ne ps _ hj
  have hJ := nJ_next hi hps
  have hX' := nX_next hi hps
  simp only [upd_same, hp, ↓reduceIte, Ph.d0, Bool.toNat_false] at hJ hX'
  have ex := hw P.exi fun x hx ↦ ⟨Site.trk_exi hx, (hok.ee x hx).2⟩
  have en := hw P.ent fun x hx ↦ ⟨Site.trk_ent hx, hok.eg x hx⟩
  have ec := hw P.ctr fun x hx ↦ ⟨Site.trk_ctr hx, (hok.ce x hx).2.2⟩
  refine pub_next hP hps (fun j hj ↦ upd_ne ls l hj) (fun _ _ ↦ rfl) (fun j _ ↦ hbuf j)
    (fun _ ↦ by rw [upd_same]; rfl) (fun h ↦ absurd h (by omega)) (by rw [hW, upd_same]; rfl)
    (by rw [hW, hg]; omega) (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega)) hP.jc0
    (by rw [en, hP.ent, upd_same, hp]; rfl) (by rw [ex, show nJ P (upd ps 0 .wake) = nJ P ps by omega]; exact hP.bal)
    (fun j hj ↦ by rw [upd_same] at hj; cases hj) (fun ho ↦ by rw [upd_same] at ho; cases ho)
    (by rw [ec, ex, show nX P (upd ps 0 .wake) = nX P ps by omega]; exact hP.ctr) (Nat.le_of_eq ec.symm)
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc') (fun c hc' ↦ by rw [upd_same] at hc'; cases hc')
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc') hrd
    (fun e he ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at he; cases he)
    (fun c hc' ↦ hcl .wake c (fun h ↦ h) (fun h ↦ by rw [hp] at h; exact h) hc' (by rw [ec]; exact id)
      (by rw [ec]; exact id))
    (fun g hg ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at hg; cases hg)
    (fun h ↦ by rw [upd_same] at h; cases h)

/-- **Thread 0's close**: the entry word's closed bit set, the joins frozen in its hand. -/
theorem pub_close (hp : ps i = .close) (hk : Keep C (ls i) l)
    (hs : Sets A R P (S.view A i) es P.ent (wd (R.byte (S.view A i)) P.ent ||| closedBit)) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i (.wait (W R S P.ent))) (upd ls i l) jc := by
  obtain ⟨hv, hbuf, hw, hW, hrd, -, hcl⟩ := word_common (l := l) hL hC hok hP hsd hpv hd (fun x ↦ Site.wd_ent) hs
  rw [hv] at hW
  change W R S' P.ent = W R S P.ent ||| closedBit at hW
  have h0 : i = 0 := Classical.byContradiction fun h ↦ by
    have := hP.pw i (by omega) hi; rw [hp] at this; cases this
  subst h0
  have he := hP.ent
  simp only [hp, Ph.cl0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he
  have h3 := pub_sum3 hP
  have hT := hok.T3
  rw [he, closedBit, Nat.or_two_pow_eq_add_of_lt (by unfold closedBit at hT; omega)] at hW
  have hps : ∀ j, j ≠ 0 → upd ps 0 (.wait (W R S P.ent)) j = ps j := fun j hj ↦ upd_ne ps _ hj
  have hJ := nJ_next hi hps
  have hX' := nX_next hi hps
  simp only [upd_same, hp, ↓reduceIte, Ph.d0, Bool.toNat_true] at hJ hX'
  have ex := hw P.exi fun x hx ↦ ⟨Site.trk_exi hx, (hok.ee x hx).1⟩
  have eg := hw P.gen fun x hx ↦ ⟨Site.trk_gen hx, fun h ↦ hok.eg x h hx⟩
  have ec := hw P.ctr fun x hx ↦ ⟨Site.trk_ctr hx, (hok.ce x hx).2.1⟩
  refine pub_next hP hps (fun j hj ↦ upd_ne ls l hj) (fun _ _ ↦ rfl) (fun j _ ↦ hbuf j)
    (fun _ ↦ by rw [upd_same]; rfl) (fun h ↦ absurd h (by omega)) (by rw [eg, hP.gen, upd_same, hp]; rfl)
    (Nat.le_of_eq eg.symm) (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega)) hP.jc0
    (by rw [hW, upd_same]; rfl)
    (by rw [ex, show nJ P (upd ps 0 (.wait (W R S P.ent))) = nJ P ps by omega]; exact hP.bal)
    (fun j hj ↦ by rw [upd_same] at hj; cases hj; exact he)
    (fun ho ↦ by rw [upd_same] at ho; cases ho)
    (by rw [ec, ex, show nX P (upd ps 0 (.wait (W R S P.ent))) = nX P ps by omega]; exact hP.ctr)
    (Nat.le_of_eq ec.symm)
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc') (fun c hc' ↦ by rw [upd_same] at hc'; cases hc')
    (fun c hc' ↦ by rw [upd_same] at hc'; cases hc') hrd
    (fun e he ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at he; cases he)
    (fun c hc' ↦ hcl (.wait (W R S P.ent)) c (fun h ↦ h) (fun h ↦ by rw [hp] at h; exact h) hc' (by rw [ec]; exact id)
      (by rw [ec]; exact id))
    (fun g hg ↦ by rw [hbuf, (sd_word hL hsd hd hs).1] at hg; cases hg)
    (fun h ↦ by rw [ec]; exact hP.drawn (by rw [hp]; rfl))

end

end ProverAsm.Threads.Inv.Gen
