import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.PubClaim

/-!
# After the publication: every move of a thread at a phase keeps `Pub`

`pub_move`: by the thread's phase (outside a claim) and its `Ev` branch, one of the cases proved before: a move
leaving the tracked bytes (`pub_quiet`, `pub_stutter`, `pub_free` among a worker's free phases; the claim's call,
after which the claimer's phase and protocol state are ghost), a locked step on a word (`pub_join`, `pub_xadd`,
`pub_exit`, `pub_bump`, `pub_close`). A claim's step is `pub_claim`'s.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

theorem Ph.free_cls {n : Nat} : ∀ {p : Ph}, p.free → p.wrk ∧ p.jn = false ∧ p.xs n = false ∧ (∀ c, ¬ p.holds c) ∧
    ¬ p.bt
  | .start, _ | .idle, _ | .gated, _ => ⟨rfl, rfl, rfl, fun _ h ↦ h, by simp⟩

/-- **A worker among its free phases** (start, loop, gated), leaving the tracked bytes. -/
theorem pub_free (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
    (h0 : i ≠ 0) {s l : L} {g : G} {es : List B} (hsd : SD A S S' i s g es) (hpv : PvK A R C P Hb S S' i)
    (hq : Q A R P s (S.view A i) es)
    {p' : Ph} (hp : (ps i).free) (hp' : p'.free) (hrem : p' ≠ .start → C.rem l ≤ W R S P.gen)
    (hcap : (p' = .start → jc i = 0) ∧ jc i ≤ cap P.G0 (C.rem l) ∧ (p' = .gated → jc i < cap P.G0 (C.rem l))) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc :=
  have h1 := Ph.free_cls (n := P.n) hp
  have h2 := Ph.free_cls (n := P.n) hp'
  pub_quiet hL hC hP hi hsd hpv hq (fun h ↦ absurd h h0) (fun _ ↦ ⟨h2.1, by rw [h1.2.1, h2.2.1], by rw [h1.2.2.1, h2.2.2.1]⟩)
    (fun h ↦ absurd h h0) (fun h ↦ absurd h h0) (fun _ ↦ hrem) (fun _ ↦ hcap)
    (fun c h ↦ absurd h (h2.2.2.2.1 c)) (fun c h ↦ by subst h; exact absurd hp' (by simp [Ph.free]))
    (fun h ↦ absurd h h1.2.2.2.2) (fun c _ h ↦ absurd h (by rintro (h | h); exact h1.2.2.2.1 c h; exact h2.2.2.2.1 c h))

/-- **Every move of a thread at a phase keeps `Pub`** (thread 0 not at `out`), some phase and ghost joins
after it; or it is claim `c`'s call, to no phase, after which the thread is in claim `c` at the protocol state it
had. -/
theorem pub_move (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T) (hph : C.ph (ls i) = some (ps i))
    (hwk : C.wk (ls i) = decide (i ≠ 0)) {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hsd : SD A S S' i (ls i) g es) (hmv : Moves A tb g0 (ls i, S.view A i) g (l, es))
    (hsm : SmAg R C tb (S.view A i) (ls i)) (hro : RoAg R C C.roA (S.view A i)) (hlc : Lc g0)
    (hno : ps i ≠ .out) (hli : (S'.thr i).map Thr.st = some l)
    (hpv : PvK A R C P Hb S S' i) (hown : tbOf S i = tb ∧ tbOf S' i = tb ∧ Agree R (C.pv tb) (S'.view A i) (A.view (S.view A i) es))
    (hownH : Agree R (Hb i) (S'.view A i) (A.view (S.view A i) es))
    (hshi : ShR R P (A.view (S.view A i) es) (S'.view A i)) (hng : ∀ j < P.ns, ∀ x, (P.sh j).g x → ¬ Hb i x) :
    (∃ p' jc', C.ph l = some p' ∧ Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc') ∨
      ∃ c, ps i = .got c ∧ C.ph l = none ∧ Pub A R C P V Prog Post Hb fl S' (upd ps i (.claim c)) ls jc := by
  have hnow : ∀ e ∈ es, A.now (ls i) g e = true → ∀ x, P.Trk x → ¬ R.Names e x :=
    fun e _ hn x hx hne ↦ hcls.now (ls i) g e x (hC.keep _ _ _ _ _ _ _ _ hph hmv hlc) (by rw [hph]; simp) hn hne hx
  have hev := hcls.ev tb g0 (ls i) (S.view A i) g l es (ps i) hph hsm (hcls.roAg hro) hmv
  have hw0 : i ≠ 0 → (ps i).wrk := fun h ↦ hP.pw i (by omega) hi
  have hd0 : i = 0 → (ps i).disp := fun h ↦ by subst h; exact hP.p0
  have hst : C.ph l = some (ps i) → C.rem l = C.rem (ls i) → Q A R P (ls i) (S.view A i) es →
      (∀ c, ps i ≠ .claim c) → (∃ p' jc', C.ph l = some p' ∧ Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc') ∨
        ∃ c, ps i = .got c ∧ C.ph l = none ∧ Pub A R C P V Prog Post Hb fl S' (upd ps i (.claim c)) ls jc :=
    fun h1 h2 h3 h4 ↦ .inl ⟨ps i, jc, h1, pub_stutter hL hC hP hi hsd hpv h3 h2 h4⟩
  have hgen : P.G0 ≤ W R S P.gen ∧ W R S P.gen ≤ P.G0 + 1 := by rw [hP.gen]; split <;> omega
  have hvw : ¬ (ps i).bt → ∀ a, (∀ x, In8 a x → P.Trk x) →
      wd (R.byte (S.view A i)) a = W R S a := fun h a ha ↦ pub_wd hL hP hi h ha
  have hcapi : i ≠ 0 → _ := fun h0 ↦ hP.cap i (by omega) hi
  have hremi : i ≠ 0 → _ := fun h0 ↦ hP.rem i (by omega) hi
  generalize hp : ps i = p at hev hno hw0 hd0 hst hvw hcapi hremi
  cases p with
  | start =>
    have h0 : i ≠ 0 := fun h ↦ by have := hd0 h; cases this
    obtain ⟨-, hoff, h | ⟨h, hr⟩ | ⟨h, hr⟩⟩ := hev
    · exact .inl ⟨_, jc, h, pub_free (p' := .start) hL hC hP hi h0 hsd hpv (.inl hoff) (by rw [hp]; rfl) rfl (fun h ↦ absurd rfl h)
        ⟨fun _ ↦ (hcapi h0).1 rfl, by rw [(hcapi h0).1 rfl]; exact Nat.zero_le _, fun h ↦ by cases h⟩⟩
    · refine .inl ⟨_, jc, h, pub_free (p' := .idle) hL hC hP hi h0 hsd hpv (.inl hoff) (by rw [hp]; rfl) rfl
        (fun _ ↦ by rw [← hvw (by simp) _ fun x ↦ Site.trk_gen]; exact hr) ⟨(fun h ↦ by cases h), ?_, fun h ↦ by cases h⟩⟩
      rw [(hcapi h0).1 rfl]; exact Nat.zero_le _
    · -- the start's first load of the generation sees a new one: straight to the join
      have hpos : ∀ r, 0 < cap P.G0 r := fun r ↦ by unfold cap; split <;> omega
      refine .inl ⟨_, jc, h, pub_free (p' := .gated) hL hC hP hi h0 hsd hpv (.inl hoff) (by rw [hp]; rfl) rfl
        (fun _ ↦ by rw [← hvw (by simp) _ fun x ↦ Site.trk_gen]; exact Nat.le_of_eq hr)
        ⟨(fun h ↦ by cases h), ?_, fun _ ↦ ?_⟩⟩
      · rw [(hcapi h0).1 rfl]; exact Nat.zero_le _
      · rw [(hcapi h0).1 rfl]; exact hpos _
  | idle =>
    have h0 : i ≠ 0 := fun h ↦ by have := hd0 h; cases this
    obtain ⟨-, hoff, ⟨h, hr⟩ | ⟨h, hr, hne⟩⟩ := hev
    · exact .inl ⟨_, jc, h, pub_free (p' := .idle) hL hC hP hi h0 hsd hpv (.inl hoff) (by rw [hp]; rfl) rfl
        (fun _ ↦ by rw [hr]; exact hremi h0 (by simp)) (by rw [hr]; exact ⟨(fun h ↦ by cases h), (hcapi h0).2.1,
          fun h ↦ by cases h⟩)⟩
    · rw [hvw (by simp) _ fun x ↦ Site.trk_gen] at hr hne
      have hr0 := hremi h0 (by simp)
      refine .inl ⟨_, jc, h, pub_free (p' := .gated) hL hC hP hi h0 hsd hpv (.inl hoff) (by rw [hp]; rfl) rfl
        (fun _ ↦ Nat.le_of_eq hr)
        ⟨(fun h ↦ by cases h), ?_, fun _ ↦ ?_⟩⟩
      all_goals
        have hlt : cap P.G0 (C.rem (ls i)) < cap P.G0 (W R S P.gen) := cap_lt (by omega) hgen.1
        have := (hcapi h0).2.1
        rw [hr]; omega
  | gated =>
    have h0 : i ≠ 0 := fun h ↦ by have := hd0 h; cases this
    obtain ⟨hk, ⟨h | h, hq⟩ | ⟨h, hd, hnc, hs⟩⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · exact .inl ⟨_, jc, h, pub_free (p' := .idle) hL hC hP hi h0 hsd hpv hq (by rw [hp]; rfl) rfl
        (fun _ ↦ by rw [hk.1]; exact hremi h0 (by simp))
        ⟨(fun h ↦ by cases h), by rw [hk.1]; exact Nat.le_of_lt ((hcapi h0).2.2 rfl), fun h ↦ by cases h⟩⟩
    · exact .inl ⟨_, _, h, pub_join hL hC hok hP hi hsd hpv hd hp hk hnc hs⟩
  | st k =>
    by_cases h0 : i = 0
    · have := hd0 h0; cases this
    · have := hw0 h0; cases this
  | bump =>
    have h0 : i = 0 := Classical.byContradiction fun h ↦ by have := hw0 h; cases this
    obtain ⟨hk, ⟨h, rfl⟩ | ⟨h, hd, hs⟩⟩ := hev
    · exact hst h hk.1 (.inl fun e he ↦ by cases he) (by simp)
    · exact .inl ⟨_, jc, h, pub_bump hL hC hok hP hi hsd hpv hd hp hk hs⟩
  | wake =>
    have h0 : i = 0 := Classical.byContradiction fun h ↦ by have := hw0 h; cases this
    subst h0
    obtain ⟨hk, hq, h | h⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · exact .inl ⟨_, jc, h, pub_quiet (p' := .take) hL hC hP hi hsd hpv hq (fun _ ↦ by rw [hp]; exact ⟨rfl, rfl, rfl, by simp⟩)
        (fun h ↦ absurd rfl h) (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun h ↦ absurd rfl h)
        (fun h ↦ absurd rfl h) (fun _ h ↦ h.elim) (fun _ h ↦ by cases h) (fun _ ↦ trivial)
        (fun c _ h ↦ absurd h (by rw [hp]; simp [Ph.holds]))⟩
  | take =>
    obtain ⟨hk, ⟨h, hq⟩ | ⟨h, hd, hs⟩ | ⟨hq, hn, h⟩⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · have hv : S.view A i = S.mem := by simp [Sys.view, (sd_word hL hsd hd hs).1, Arch.view]
      rw [hv] at h
      exact .inl ⟨_, jc, h, pub_xadd hL hC hok hP hi hsd hpv hd hp hk hs⟩
    · -- a load of the counter at or past the tasks leaves `drain` with no ticket
      rw [pub_wdW hL hok hP hi fun x ↦ Site.wd_ctr] at hn
      by_cases h0 : i = 0
      · subst h0
        simp only [hwk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        exact .inl ⟨_, jc, h, pub_quietX (p' := .close) hL hC hP hi hsd hpv hq
          (fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ .inr hn, by rw [hp]; rfl, by rw [hp]; simp⟩) (fun h ↦ absurd rfl h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
          (fun _ h ↦ h.elim) (fun _ h ↦ by cases h) (fun _ ↦ trivial)
          (fun c _ h ↦ absurd h (by rw [hp]; simp [Ph.holds]))⟩
      · simp only [hwk, ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte] at h
        exact .inl ⟨_, jc, h, pub_quietX (p' := .exit) hL hC hP hi hsd hpv hq (fun h ↦ absurd h h0)
          (fun _ ↦ ⟨rfl, by rw [hp]; rfl, fun _ ↦ rfl⟩) (fun h ↦ absurd h h0) (fun h ↦ absurd h h0)
          (fun _ _ ↦ by rw [hk.1]; exact hremi h0 (by simp))
          (fun _ ↦ by rw [hk.1]; simpa using (hcapi h0).2.1) (fun _ h ↦ h.elim) (fun _ h ↦ by cases h)
          (fun _ ↦ trivial) (fun c _ h ↦ absurd h (by rw [hp]; simp [Ph.holds]))⟩
  | got c =>
    have hc0 : ¬ (ps i).bt := by rw [hp]; simp
    obtain ⟨hk, hq, h | ⟨hcn, h⟩ | ⟨hcn, h⟩⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · obtain ⟨hm, hv, hE, -⟩ := sd_quiet hL hsd hq
      have hQ := pub_quiet (p' := .claim c) (l := ls i) hL hC hP hi hsd hpv hq
        (fun h0 ↦ by subst h0; rw [hp]; simp [Ph.disp, Ph.d0, Ph.cl0]; omega)
        (fun _ ↦ by rw [hp]; simp [Ph.wrk, Ph.jn, Ph.xs]; omega) (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
        (fun h0 _ ↦ hremi h0 (by simp))
        (fun h0 ↦ by simpa using (hcapi h0).2.1) (fun c' h ↦ by rw [hp]; exact h)
        (fun c' h ↦ by cases h; exact hcn) (fun h ↦ absurd h hc0) (fun c' hc' hh ↦ .inr ?_)
      · rw [upd_self] at hQ
        exact .inr ⟨c, rfl, h, hQ⟩
      have hcc : c' = c := by rw [hp] at hh; rcases hh with h | h <;> exact h.symm
      subst hcc
      have hH : Agree R (P.wr c') S.mem V ∧ ∀ j < P.T, NoW R P S j c' := by
        have hh : (ps i).holds c' := by rw [hp]; rfl
        rcases hP.claims c' hc' with ⟨h1, -⟩ | ⟨j, hj, h1, h2, h3⟩ | ⟨j, hj, h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd h1 (Nat.not_le.mpr (hP.tick i c' hi hh).2)
        · exact ⟨h2, h3⟩
        · have := hP.uniq j i c' hj hi (by rw [h1]; rfl) hh; subst this; rw [hp] at h1; cases h1
        · exact absurd hh (h1 i hi)
      have hag : Agree R (P.Xc c') (S.view A i) V := fun x hx ↦ by
        rw [pub_view hL hP hi hc0 x (Site.trk_xc hc' hx)]
        exact hx.elim (hP.rd x) (hH.1 x)
      obtain ⟨t', ht'⟩ := thr_some hli
      refine .inr (.inr (.inl ⟨i, hi, by simp, ⟨t', ht', ?_⟩, fun j hj hji e he x hne hx ↦
        hH.2 j hj e (hE j e he x hne (Site.trk_wr hc' hx)) x hne hx⟩))
      have hst : t'.st = l := by rw [ht'] at hli; exact Option.some.inj hli
      rw [upd_same, hown.2.1, hst]
      exact hC.frame c' tb (ls i) l _ _ _ _ (hC.start c' tb g0 (ls i) _ g l es (Hb i) fl hc' (by rw [hph, hp]) hmv h hag hlc hng)
        (fun x hx ↦ (q_view hL hq x (Site.trk_xc hc' hx)).trans (hv i x (Site.trk_xc hc' hx)).symm)
        (fun x hx ↦ (hown.2.2 x hx).symm) (fun x hx ↦ (hownH x hx).symm) hshi
    · have hnh : ∀ c', P.Cl c' → ¬ (ps i).holds c' := fun c' hc' hh ↦ by
        rw [hp] at hh; cases hh; exact absurd hc'.1 (Nat.not_lt.mpr hcn)
      by_cases h0 : i = 0
      · subst h0
        simp only [hwk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        exact .inl ⟨_, jc, h, pub_quiet (p' := .close) hL hC hP hi hsd hpv hq
          (fun _ ↦ by rw [hp]; simp [Ph.disp, Ph.d0, Ph.cl0]; omega) (fun h ↦ absurd rfl h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
          (fun _ h ↦ h.elim) (fun _ h ↦ by cases h) (fun h ↦ absurd h hc0)
          (fun c' hc' hh ↦ absurd (hh.resolve_right id) (hnh c' hc'))⟩
      · simp only [hwk, ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte] at h
        exact .inl ⟨_, jc, h, pub_quiet (p' := .exit) hL hC hP hi hsd hpv hq (fun h ↦ absurd h h0)
          (fun _ ↦ by rw [hp]; simp [Ph.wrk, Ph.jn, Ph.xs]; omega) (fun h ↦ absurd h h0) (fun h ↦ absurd h h0)
          (fun _ _ ↦ by rw [hk.1]; exact hremi h0 (by simp))
          (fun _ ↦ by rw [hk.1]; simpa using (hcapi h0).2.1) (fun _ h ↦ h.elim) (fun _ h ↦ by cases h)
          (fun h ↦ absurd h hc0) (fun c' hc' hh ↦ absurd (hh.resolve_right id) (hnh c' hc'))⟩
  | claim c => exact hev.elim
  | exit =>
    have h0 : i ≠ 0 := fun h ↦ by have := hd0 h; cases this
    obtain ⟨hk, ⟨h, hq⟩ | ⟨h, hd, hs⟩⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · exact .inl ⟨_, jc, h, pub_exit hL hC hok hP hi hsd hpv hd hp hk hs⟩
  | close =>
    obtain ⟨hk, ⟨h, hq⟩ | ⟨h, hd, hs⟩⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · have hv : S.view A i = S.mem := by simp [Sys.view, (sd_word hL hsd hd hs).1, Arch.view]
      rw [hv] at h
      exact .inl ⟨_, jc, h, pub_close hL hC hok hP hi hsd hpv hd hp hk hs⟩
  | wait j =>
    have h0 : i = 0 := Classical.byContradiction fun h ↦ by have := hw0 h; cases this
    subst h0
    obtain ⟨hk, hq, h | ⟨h, hx⟩⟩ := hev
    · exact hst h hk.1 hq (by simp)
    · rw [hvw (by simp) _ fun x ↦ Site.trk_exi] at hx
      have hw := hP.wait j hp
      have hb := hP.bal
      exact .inl ⟨_, jc, h, pub_quiet (p' := .out) hL hC hP hi hsd hpv hq (fun _ ↦ by rw [hp]; exact ⟨rfl, rfl, rfl, by simp⟩)
        (fun h ↦ absurd rfl h) (fun _ _ h ↦ by cases h) (fun _ _ ↦ by omega) (fun h ↦ absurd rfl h)
        (fun h ↦ absurd rfl h) (fun _ h ↦ h.elim) (fun _ h ↦ by cases h) (fun h ↦ absurd h (by rw [hp]; simp))
        (fun c _ h ↦ absurd h (by rw [hp]; simp [Ph.holds]))⟩
  | out => exact absurd rfl hno

end ProverAsm.Threads.Inv.Gen
