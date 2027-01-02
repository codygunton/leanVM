import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.PubWord

/-!
# After the publication: a claim's step

`pub_claim`: a step of claim `c` writes only `c`'s output among the tracked bytes, so every other claim's bytes,
the words and the input keep their values in memory and in every view; its claimer's view goes on as the claim's
sequential run does (`Claims.step`), and its new entries, on `c`'s output, are in its own buffer only. The
claimer's phase and protocol state (ghost) stay.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

theorem upd_self {α : Type} (f : Nat → α) (i : Nat) : upd f i (f i) = f := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [upd, h]

/-- The claim under way is thread `i`'s, in the ghost map. -/
theorem pub_claimR {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i c : Nat} (hi : i < P.T) (hp : ps i = .claim c) (hc : P.Cl c) :
    (∃ t, S.thr i = some t ∧ Prog c (tbOf S i) (ls i) t.st (S.view A i) (Hb i) fl) ∧ ∀ j < P.T, j ≠ i → NoW R P S j c := by
  have hh : (ps i).holds c := by rw [hp]; rfl
  rcases hP.claims c hc with ⟨h1, -⟩ | ⟨j, hj, h1, -⟩ | ⟨j, hj, h1, h2, h3⟩ | ⟨-, h1, -⟩
  · exact absurd h1 (Nat.not_le.mpr (hP.tick i c hi hh).2)
  · have := hP.uniq j i c hj hi (by rw [h1]; rfl) hh; subst this; rw [hp] at h1; cases h1
  · have := hP.uniq j i c hj hi (by rw [h1]; rfl) hh; subst this; exact ⟨h2, h3⟩
  · exact absurd hh (h1 i hi)

/-- **A claimer's state is its claim's** (`Prog` at its thread pointer and protocol state). -/
theorem claim_prog {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i c : Nat} (hi : i < P.T) (hp : ps i = .claim c) {t : Thr L}
    (ht : S.thr i = some t) : Prog c t.tb (ls i) t.st (S.view A i) (Hb i) fl := by
  have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
  obtain ⟨⟨t0, ht0, h⟩, -⟩ := pub_claimR hP hi hp hc
  rw [ht] at ht0; cases ht0
  have htb : tbOf S i = t.tb := by simp [tbOf, ht]
  rwa [htb] at h

/-- **A step of claim `c`** keeps `Pub`, the flag grown to `fl'` (`Claims.mono` for the other claims). -/
theorem pub_claim (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) {S S' : Sys L M B G}
    {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i c : Nat}
    (hi : i < P.T) {tb : BitVec 64} {s l : L} {g : G} {es : List B} (hsd : SD A S S' i s g es)
    (hpv : PvK A R C P Hb S S' i)
    (hown : tbOf S i = tb ∧ tbOf S' i = tb ∧ Agree R (C.pv tb) (S'.view A i) (A.view (S.view A i) es))
    (hroi : Agree R C.ro (S'.view A i) (A.view (S.view A i) es))
    (hnow : ∀ e ∈ es, A.now s g e = true → ∀ x, P.Trk x → ¬ R.Names e x) (hp : ps i = .claim c)
    (hl : ∃ t, S'.thr i = some t ∧ t.st = l) {H' : BitVec 64 → Prop} {fl' : Prop} (hfl : fl → fl')
    (hprog : Prog c tb (ls i) l (A.view (S.view A i) es) H' fl')
    (hnowH : ∀ e ∈ es, A.now s g e = true → ∀ x, R.Names e x → ¬ H' x)
    (htd : TD R P.Trk es) (hwr : ∀ e ∈ es, ∀ x, R.Names e x → P.Trk x → P.wr c x)
    (hshi : ShR R P (A.view (S.view A i) es) (S'.view A i)) :
    Pub A R C P V Prog Post (upd Hb i H') fl' S' ps ls jc := by
  have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
  have hoff : ∀ x, P.Trk x → ¬ P.wr c x → ∀ e ∈ es, ¬ R.Names e x := fun x hx hw e he hn ↦ hw (hwr e he x hn hx)
  -- memory and every view keep the tracked bytes off `c`'s output
  have hmv' : (∀ x, P.Trk x → ¬ P.wr c x → R.byte S'.mem x = R.byte S.mem x) ∧
      ∀ j x, P.Trk x → ¬ P.wr c x → R.byte (S'.view A j) x = R.byte (S.view A j) x := by
    have hvi : ∀ x, P.Trk x → ¬ P.wr c x → R.byte (S'.view A i) x = R.byte (S.view A i) x := fun x hx hw ↦ by
      rw [sd_view hL hnow hsd hx, lv_off (hoff x hx hw)]
    rcases hsd with ⟨hbj, ⟨-, hm, -⟩ | ⟨hb, hm, hb'⟩⟩
    · have hmm : ∀ x, P.Trk x → R.byte S'.mem x = R.byte S.mem x := fun x hx ↦ by
        rw [hm, byte_view hL, landed_lv (fun e he hnw ↦ hnow e he hnw x hx)]
      refine ⟨fun x hx _ ↦ hmm x hx, fun j x hx hw ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; exact hvi x hx hw
      · rw [byte_sview hL, byte_sview hL, hbj j hji, hmm x hx]
    · have hmm : ∀ x, P.Trk x → ¬ P.wr c x → R.byte S'.mem x = R.byte S.mem x := fun x hx hw ↦ by
        rw [hm, byte_view hL, lv_off (hoff x hx hw)]
      refine ⟨hmm, fun j x hx hw ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; exact hvi x hx hw
      · rw [byte_sview hL, byte_sview hL, hbj j hji, hmm x hx hw]
  obtain ⟨hm, hv⟩ := hmv'
  have hnw : ∀ x, P.Wd x → ¬ P.wr c x := fun x hx hw ↦ hok.wX x hx (.inr ⟨c, hc, hw⟩)
  have hw : ∀ a, (∀ x, In8 a x → P.Wd x) → W R S' a = W R S a :=
    fun a ha ↦ W_congr fun x hx ↦ hm x (.inr (ha x hx)) (hnw x (ha x hx))
  have hbi : ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ e ∈ es := fun e he ↦ by
    rcases hsd.2 with ⟨-, -, hb⟩ | ⟨hb, -, hb'⟩
    · rw [(held_flat hb).1] at he
      exact (List.mem_append.mp he).imp id held_mem
    · rw [hb'] at he; cases he
  have hR := pub_claimR hP hi hp hc
  refine pub_next hP (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsd.1
    (fun _ ↦ hP.p0) (fun h1 ↦ hP.pw i h1 hi) (by rw [hw _ fun x ↦ Site.wd_gen]; exact hP.gen)
    (Nat.le_of_eq (hw _ fun x ↦ Site.wd_gen).symm)
    (fun h1 hs ↦ by rw [hw _ fun x ↦ Site.wd_gen]; exact hP.rem i h1 hi hs)
    (fun h1 ↦ hP.cap i h1 hi) hP.jc0
    (by rw [hw _ fun x ↦ Site.wd_ent]; exact hP.ent) (by rw [hw _ fun x ↦ Site.wd_exi]; exact hP.bal)
    hP.wait hP.out (by rw [hw _ fun x ↦ Site.wd_ctr, hw _ fun x ↦ Site.wd_exi]; exact hP.ctr)
    (Nat.le_of_eq (hw _ fun x ↦ Site.wd_ctr).symm)
    (fun c' hh ↦ by rw [hw _ fun x ↦ Site.wd_ctr]; exact hP.tick i c' hi hh) (fun c' h ↦ hP.tcl i c' hi h)
    (fun c' hh j hj hji hjc ↦ hji (hP.uniq j i c' hj hi hjc hh))
    (fun x hx ↦ (hm x (Site.trk_rd hx) (hok.rw c x hc · hx)).trans (hP.rd x hx))
    (fun e he x hn hx ↦ by
      rcases hbi e he with he | he
      · exact hP.bufT i hi e he x hn hx
      · exact ⟨⟨c, hc, hwr e he x hn hx⟩, by rw [hp]; trivial⟩)
    (fun c' hc' ↦ ?_)
    (fun g' hg' ↦ by
      rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
      · rcases (held_flat hb).2 g' hg' with h | rfl
        · exact hP.td i hi g' h
        · exact htd.sublist List.filter_sublist
      · rw [hb'] at hg'; cases hg')
    (fun h ↦ by rw [hw _ fun x ↦ Site.wd_ctr]; exact hP.drawn h)
  have hNoW : ∀ c', P.Cl c' → (∀ x, P.wr c' x → ¬ P.wr c x) → ∀ j < P.T, NoW R P S j c' → NoW R P S' j c' :=
    fun c' hc' hd j _ hn e he x hne hx ↦ by
      by_cases hji : j = i
      · subst hji
        rcases hbi e he with he | he
        · exact hn e he x hne hx
        · exact hd x hx (hwr e he x hne (Site.trk_wr hc' hx))
      · rw [hsd.1 j hji] at he; exact hn e he x hne hx
  by_cases hcc : c' = c
  · subst hcc
    obtain ⟨t', ht', hst⟩ := hl
    refine .inr (.inr (.inl ⟨i, hi, hp, ⟨t', ht', ?_⟩, fun j hj hji e he ↦ by
      rw [hsd.1 j hji] at he; exact hR.2 j hj hji e he⟩))
    rw [hown.2.1, hst, upd_same]
    refine hC.frame c' tb _ l _ _ _ _ hprog (fun x hx ↦ ?_) (fun x hx ↦ (hown.2.2 x hx).symm)
      (fun x hx ↦ (hroi x hx).symm) (fun x hx ↦ ?_) hshi
    · rw [byte_view hL, sd_view hL hnow hsd (Site.trk_xc hc' hx)]
    · rw [byte_view hL, sd_viewX hL (fun e he hn hne ↦ hnowH e he hn x hne hx) hsd]
  · have hd : ∀ x, P.wr c' x → ¬ P.wr c x := fun x h1 h2 ↦ hcc (hok.ww c' c x hc' hc h1 h2)
    exact claimSt_next hC (hP.claims c' hc') hpv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun h ↦ by rw [hp] at h; rcases h with h | h <;> exact absurd h (Ne.symm hcc))
      (fun x hx ↦ hm x (Site.trk_wr hc' hx) (hd x hx))
      (fun j _ x hx ↦ hv j x (Site.trk_xc hc' hx)
        (hx.elim (fun h h' ↦ hok.rw c x hc h' h) (hd x)))
      (hNoW c' hc' hd) (fun h ↦ by rw [hw _ fun x ↦ Site.wd_ctr]; exact h)
      (fun h ↦ by rw [hw _ fun x ↦ Site.wd_ctr]; exact h) (fun j hj ↦ upd_ne Hb H' hj) hfl

/-- **A claimer back in `drain` is at `take`** (no move: the ghost phase and protocol state catch up with the
state): claim `c` is done, with its claimer's view `Post c`; the claimer's state, whose remembered generation and
kind are its call's (`Keep`), is its protocol state again. -/
theorem pub_settle (hC : Claims A R C P V Prog Post Lc Lo) {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i c : Nat} (hi : i < P.T) (hp : ps i = .claim c)
    {s : L} (hk : Keep C (ls i) s) (hpost : Post c (S.view A i)) :
    Pub A R C P V Prog Post Hb fl S (upd ps i .take) (upd ls i s) jc := by
  have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
  have hR := pub_claimR hP hi hp hc
  have hpv : PvK A R C P Hb S S i := fun _ _ _ ↦
    ⟨rfl, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨.refl _, fun _ _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hps : ∀ j, j ≠ i → upd ps i .take j = ps j := fun j hj ↦ upd_ne ps _ hj
  have hJ : nJ P (upd ps i .take) = nJ P ps := nJ_any hi (by rw [hp]; rfl)
  have hX : nX P (upd ps i .take) = nX P ps := by
    have := nX_any (ps := ps) (p' := .take) hi (by rw [hp]; rfl) rfl
    rw [hp] at this; simpa [Ph.xs] using this
  have h0 : ∀ {α : Type} (f : Ph → α), f .take = f (.claim c) → f (upd ps i .take 0) = f (ps 0) := fun f hf ↦ by
    by_cases h0 : i = 0
    · subst h0; rw [upd_same, hp]; exact hf
    · rw [hps 0 (Ne.symm h0)]
  have hb : (upd ps i .take 0 = .bump) ↔ (ps 0 = .bump) := by
    have := h0 (fun p ↦ decide (p = .bump)) rfl
    simpa using this
  refine pub_next hP hps (fun j hj ↦ upd_ne ls s hj) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun h0 ↦ by subst h0; rw [upd_same]; rfl) (fun _ ↦ by rw [upd_same]; rfl)
    (by rw [hP.gen]; simp only [hb]) (Nat.le_refl _)
    (fun h1 _ ↦ by rw [upd_same, hk.1]; exact hP.rem i h1 hi (by rw [hp]; simp))
    (fun h1 ↦ by
      refine ⟨fun h ↦ ?_, ?_, fun h ↦ ?_⟩
      · rw [upd_same] at h; cases h
      · rw [upd_same, hk.1]; exact (hP.cap i h1 hi).2.1
      · rw [upd_same] at h; cases h) hP.jc0
    (by rw [hP.ent, h0 Ph.cl0 rfl])
    (by rw [hP.bal, hJ])
    (fun j hj ↦ hP.wait j (by rw [← h0 (· = Ph.wait j) (by simp)]; exact hj))
    (fun ho ↦ by rw [hJ]; exact hP.out (by rw [← h0 (· = Ph.out) (by simp)]; exact ho))
    (by rw [hX]; exact hP.ctr) (Nat.le_refl _)
    (fun c' h ↦ by rw [upd_same] at h; exact h.elim) (fun c' h ↦ by rw [upd_same] at h; cases h)
    (fun c' h ↦ by rw [upd_same] at h; exact h.elim) hP.rd
    (fun e he x hn hx ↦ ⟨(hP.bufT i hi e he x hn hx).1, by rw [upd_same]; trivial⟩)
    (fun c' hc' ↦ ?_) (hP.td i hi)
    (fun h ↦ hP.drawn (by rw [← h0 (fun p ↦ p.d0 P.n) rfl]; exact h))
  by_cases hcc : c' = c
  · subst hcc
    refine .inr (.inr (.inr ⟨(hP.tick i c' hi (by rw [hp]; rfl)).2, fun k hk hh ↦ ?_, i, hi, hpost, hR.2⟩))
    by_cases hki : k = i
    · subst hki; rw [upd_same] at hh; exact hh
    · rw [hps k hki] at hh; exact hki (hP.uniq k i c' hk hi hh (by rw [hp]; rfl))
  · exact claimSt_next hC (hP.claims c' hc') hpv hps (fun j hj ↦ upd_ne ls s hj)
      (fun h ↦ by
        rw [upd_same, hp] at h
        rcases h with h | h
        · exact absurd h (Ne.symm hcc)
        · exact h.elim)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ h ↦ h) id id (fun _ _ ↦ rfl) id

end ProverAsm.Threads.Inv.Gen
