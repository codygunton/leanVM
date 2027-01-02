import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Next

/-!
# After the publication: the moves that leave the tracked bytes

`pub_quiet`: a move of thread `i` whose entries leave the tracked bytes (`Q`) keeps `Pub`, when thread `i`'s new
phase keeps its class (joined, past the tasks, thread 0's close) and its facts (the remembered generation, the
joins it may still make, its ticket, the claim it holds). Then `pub_ev_quiet`: every such branch of `Ev`.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

theorem W_congr {S S' : Sys L M B G} {a : BitVec 64} (h : ∀ x, In8 a x → R.byte S'.mem x = R.byte S.mem x) :
    W R S' a = W R S a := wd_congr h

section
variable {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}

/-- A thread at no claim and not back from one holds no entry on a tracked byte: its view is memory there. -/
theorem pub_view (hL : Laws A R) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
    (h : ¬ (ps i).bt) : Agree R P.Trk (S.view A i) S.mem :=
  view_off hL fun e he x hn hx ↦ h (hP.bufT i hi e he x hn hx).2

theorem pub_wd (hL : Laws A R) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
    (h : ¬ (ps i).bt) {a : BitVec 64} (ha : ∀ x, In8 a x → P.Trk x) :
    wd (R.byte (S.view A i)) a = W R S a :=
  wd_congr fun x hx ↦ pub_view hL hP hi h x (ha x hx)

/-- At any phase a thread's view of the pool's words is memory's: a buffer holds entries on the claims' outputs only,
which are off the words. -/
theorem pub_wdW (hL : Laws A R) (hok : P.Ok) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hi : i < P.T) {a : BitVec 64} (ha : ∀ x, In8 a x → P.Wd x) : wd (R.byte (S.view A i)) a = W R S a :=
  wd_congr fun x hx ↦ view_off (X := P.Wd) hL (fun e he y hn hy ↦ hok.wX y hy
    (.inr (hP.bufT i hi e he y hn (.inr hy)).1)) x (ha x hx)

theorem Ph.xs_jn {n : Nat} : ∀ {p : Ph}, p.xs n = true → p.jn = true
  | .got _, _ => rfl
  | .exit, _ => rfl

/-- **At most `3 T` joins**: each worker's at most `cap ≤ 3`. -/
theorem pub_sum3 (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) : sumTo jc P.T ≤ 3 * P.T := by
  have hg : W R S P.gen ≤ P.G0 + 1 := by rw [hP.gen]; split <;> omega
  refine sumTo_const fun i hi ↦ ?_
  by_cases h0 : i = 0
  · rw [h0, hP.jc0]; omega
  · obtain ⟨h1, h2, -⟩ := hP.cap i (by omega) hi
    by_cases hs : ps i = .start
    · rw [h1 hs]; omega
    · have := hP.rem i (by omega) hi hs
      refine Nat.le_trans h2 ?_
      unfold cap; split <;> omega

theorem nX_le : ∀ {ps : Nat → Ph}, nX P ps ≤ nJ P ps + 1 := by
  intro ps
  unfold nX nJ
  have : sumTo (fun i ↦ if i = 0 then 0 else ((ps i).xs P.n).toNat) P.T ≤
      sumTo (fun i ↦ if i = 0 then 0 else (ps i).jn.toNat) P.T := sumTo_le fun i _ ↦ by
    split
    · exact Nat.le_refl _
    · cases h : (ps i).xs P.n
      · simp
      · simp [Ph.xs_jn h]
  have : ((ps 0).d0 P.n).toNat ≤ 1 := Bool.toNat_le _
  omega

/-- **The counter's room**: what the tickets drawn leave below `2 ^ 64`. -/
theorem pub_room (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) :
    P.b * (W R S P.exi + nX P ps + 1) ≤ P.b * (3 * P.T + 2) := by
  apply Nat.mul_le_mul_left
  have := pub_sum3 hP; have := hP.bal; have := nX_le (P := P) (ps := ps)
  omega

end

/-- **A move leaving the tracked bytes keeps `Pub`**, thread `i`'s new phase `p'` keeping its class and facts; it may
draw past the tasks (`xs`, `d0`) without a ticket, when the counter is past them (the load that leaves `drain`). -/
theorem pub_quietX (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
    {s l : L} {g : G} {es : List B} (hsd : SD A S S' i s g es) (hpv : PvK A R C P Hb S S' i) (hq : Q A R P s (S.view A i) es) {p' : Ph}
    (hk0 : i = 0 → p'.disp ∧ ((ps 0).d0 P.n = true → p'.d0 P.n = true) ∧
      (p'.d0 P.n = true → (ps 0).d0 P.n = true ∨ P.n ≤ W R S P.ctr) ∧ p'.cl0 = (ps 0).cl0 ∧ (p' = .bump ↔ ps 0 = .bump))
    (hkw : i ≠ 0 → p'.wrk ∧ p'.jn = (ps i).jn ∧ ((ps i).xs P.n = true → p'.xs P.n = true))
    (hwait : i = 0 → ∀ j, p' = .wait j → ps 0 = .wait j) (hout : i = 0 → p' = .out → nJ P ps = 0)
    (hrem : i ≠ 0 → p' ≠ .start → C.rem l ≤ W R S P.gen)
    (hcap : i ≠ 0 → (p' = .start → jc i = 0) ∧ jc i ≤ cap P.G0 (C.rem l) ∧
      (p' = .gated → jc i < cap P.G0 (C.rem l)))
    (hh : ∀ c, p'.holds c → (ps i).holds c) (htcl : ∀ c, p' = .claim c → c < P.n)
    (hbc : (ps i).bt → p'.bt)
    (hcl : ∀ c, P.Cl c → ((ps i).holds c ∨ p'.holds c) → (p' = ps i ∧ ∀ c', ps i ≠ .claim c') ∨
      ClaimSt A R P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) c) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc := by
  obtain ⟨hm, hv, hE, hg⟩ := sd_quiet hL hsd hq
  have hw : ∀ a, (∀ x, In8 a x → P.Trk x) → W R S' a = W R S a := fun a ha ↦ W_congr fun x hx ↦ hm x (ha x hx)
  have hps : ∀ j, j ≠ i → upd ps i p' j = ps j := fun j hj ↦ upd_ne ps p' hj
  have hJ := nJ_next hi hps
  have hX := nX_next hi hps
  simp only [upd_same] at hJ hX
  have hJ' : nJ P (upd ps i p') = nJ P ps := by
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte] at hJ; omega
    · simp only [h0, ↓reduceIte, (hkw h0).2.1] at hJ; omega
  have hX' : nX P ps ≤ nX P (upd ps i p') := by
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, upd_same] at hX
      have := (hk0 rfl).2.1
      cases h1 : (ps 0).d0 P.n <;> cases h2 : p'.d0 P.n <;> simp_all <;> omega
    · simp only [h0, ↓reduceIte] at hX
      have := (hkw h0).2.2
      cases h1 : (ps i).xs P.n <;> cases h2 : p'.xs P.n <;> simp_all <;> omega
  have h0' : ∀ f : Ph → Prop, (i = 0 → f p' = f (ps 0)) → f (upd ps i p' 0) = f (ps 0) := fun f hf ↦ by
    by_cases h0 : i = 0
    · subst h0; rw [upd_same]; exact hf rfl
    · rw [hps 0 (Ne.symm h0)]
  have hbump : (upd ps i p' 0 = .bump) ↔ (ps 0 = .bump) :=
    Iff.of_eq (h0' (· = .bump) fun h0 ↦ propext (hk0 h0).2.2.2.2)
  have hcl0 : (upd ps i p' 0).cl0 = (ps 0).cl0 := by
    have := h0' (fun p ↦ p.cl0 = true) fun h0 ↦ by rw [(hk0 h0).2.2.2.1]
    cases h1 : (upd ps i p' 0).cl0 <;> cases h2 : (ps 0).cl0 <;> simp_all
  refine pub_next hP hps (fun j hj ↦ upd_ne ls l hj) (fun _ _ ↦ rfl) hsd.1
    (fun h0 ↦ by subst h0; rw [upd_same]; exact (hk0 rfl).1)
    (fun h1 ↦ by rw [upd_same]; exact (hkw (by omega)).1)
    (by rw [hw _ fun x ↦ Site.trk_gen, hP.gen]; simp only [hbump])
    (Nat.le_of_eq (hw _ fun x ↦ Site.trk_gen).symm)
    (fun h1 hs ↦ by rw [upd_same] at hs ⊢; rw [hw _ fun x ↦ Site.trk_gen]; exact hrem (by omega) hs)
    (fun h1 ↦ by simp only [upd_same]; exact hcap (by omega)) hP.jc0
    (by rw [hw _ fun x ↦ Site.trk_ent, hP.ent, hcl0])
    (by rw [hw _ fun x ↦ Site.trk_exi, hP.bal, hJ'])
    (fun j hj ↦ hP.wait j (by
      by_cases h0 : i = 0
      · subst h0; rw [upd_same] at hj; exact hwait rfl j hj
      · rwa [hps 0 (Ne.symm h0)] at hj))
    (fun ho ↦ by
      rw [hJ']
      by_cases h0 : i = 0
      · subst h0; rw [upd_same] at ho; exact hout rfl ho
      · rw [hps 0 (Ne.symm h0)] at ho; exact hP.out ho)
    (by
      rw [hw _ fun x ↦ Site.trk_ctr, hw _ fun x ↦ Site.trk_exi]
      refine ⟨hP.ctr.1, Nat.le_trans hP.ctr.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
      omega)
    (Nat.le_of_eq (hw _ fun x ↦ Site.trk_ctr).symm)
    (fun c hc ↦ by rw [upd_same] at hc; rw [hw _ fun x ↦ Site.trk_ctr]; exact hP.tick i c hi (hh c hc))
    (fun c hc ↦ by rw [upd_same] at hc; exact htcl c hc)
    (fun c hc j hj hji hjc ↦ by
      rw [upd_same] at hc; exact hji (hP.uniq j i c hj hi hjc (hh c hc)))
    (fun x hx ↦ (hm x (Site.trk_rd hx)).trans (hP.rd x hx))
    (fun e he x hn hx ↦ by
      have := hP.bufT i hi e (hE i e he x hn hx) x hn hx
      rw [upd_same]; exact ⟨this.1, hbc this.2⟩)
    (fun c hc ↦ ?_)
    (fun g' hg' ↦ by
      rcases hg i g' hg' with h | h
      · exact hP.td i hi g' h
      · exact td_off h)
    (fun h ↦ by
      rw [hw _ fun x ↦ Site.trk_ctr]
      by_cases h0 : i = 0
      · subst h0
        rw [upd_same] at h
        exact ((hk0 rfl).2.2.1 h).elim hP.drawn id
      · rw [hps 0 (Ne.symm h0)] at h
        exact hP.drawn h)
  by_cases hin : (ps i).holds c ∨ p'.holds c
  · rcases hcl c hc hin with ⟨hp, hnc⟩ | h
    · exact claimSt_next hC (hP.claims c hc) hpv hps (fun j hj ↦ upd_ne ls l hj)
        (fun _ ↦ ⟨by rw [upd_same, hp], hnc⟩) (fun x hx ↦ hm x (Site.trk_wr hc hx))
        (fun j _ x hx ↦ hv j x (Site.trk_xc hc hx))
        (fun j _ hn e he' x hne hx ↦ hn e (hE j e he' x hne (Site.trk_wr hc hx)) x hne hx)
        (fun h ↦ by rw [hw _ fun x ↦ Site.trk_ctr]; exact h) (fun h ↦ by rw [hw _ fun x ↦ Site.trk_ctr]; exact h) (fun _ _ ↦ rfl) id
    · exact h
  · exact claimSt_next hC (hP.claims c hc) hpv hps (fun j hj ↦ upd_ne ls l hj)
      (fun h ↦ absurd (by rw [upd_same] at h; exact h) hin) (fun x hx ↦ hm x (Site.trk_wr hc hx))
      (fun j _ x hx ↦ hv j x (Site.trk_xc hc hx))
      (fun j _ hn e he' x hne hx ↦ hn e (hE j e he' x hne (Site.trk_wr hc hx)) x hne hx)
      (fun h ↦ by rw [hw _ fun x ↦ Site.trk_ctr]; exact h) (fun h ↦ by rw [hw _ fun x ↦ Site.trk_ctr]; exact h) (fun _ _ ↦ rfl) id

/-- **A move leaving the tracked bytes keeps `Pub`**, thread `i`'s new phase `p'` keeping its class and facts. -/
theorem pub_quiet (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
    {s l : L} {g : G} {es : List B} (hsd : SD A S S' i s g es) (hpv : PvK A R C P Hb S S' i) (hq : Q A R P s (S.view A i) es) {p' : Ph}
    (hk0 : i = 0 → p'.disp ∧ p'.d0 P.n = (ps 0).d0 P.n ∧ p'.cl0 = (ps 0).cl0 ∧ (p' = .bump ↔ ps 0 = .bump))
    (hkw : i ≠ 0 → p'.wrk ∧ p'.jn = (ps i).jn ∧ p'.xs P.n = (ps i).xs P.n)
    (hwait : i = 0 → ∀ j, p' = .wait j → ps 0 = .wait j) (hout : i = 0 → p' = .out → nJ P ps = 0)
    (hrem : i ≠ 0 → p' ≠ .start → C.rem l ≤ W R S P.gen)
    (hcap : i ≠ 0 → (p' = .start → jc i = 0) ∧ jc i ≤ cap P.G0 (C.rem l) ∧
      (p' = .gated → jc i < cap P.G0 (C.rem l)))
    (hh : ∀ c, p'.holds c → (ps i).holds c) (htcl : ∀ c, p' = .claim c → c < P.n)
    (hbc : (ps i).bt → p'.bt)
    (hcl : ∀ c, P.Cl c → ((ps i).holds c ∨ p'.holds c) → (p' = ps i ∧ ∀ c', ps i ≠ .claim c') ∨
      ClaimSt A R P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) c) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc :=
  pub_quietX hL hC hP hi hsd hpv hq
    (fun h0 ↦ have h := hk0 h0; ⟨h.1, fun h' ↦ h.2.1 ▸ h', fun h' ↦ .inl (h.2.1 ▸ h'), h.2.2⟩)
    (fun h0 ↦ have h := hkw h0; ⟨h.1, h.2.1, fun h' ↦ h.2.2 ▸ h'⟩) hwait hout hrem hcap hh htcl hbc hcl

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

/-- **A move staying at its phase** (outside a claim), keeping the remembered generation, leaving the tracked
bytes. -/
theorem pub_stutter (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T)
    {s l : L} {g : G} {es : List B} (hsd : SD A S S' i s g es) (hpv : PvK A R C P Hb S S' i)
    (hq : Q A R P s (S.view A i) es) (hk : C.rem l = C.rem (ls i)) (hnc : ∀ c, ps i ≠ .claim c) :
    Pub A R C P V Prog Post Hb fl S' (upd ps i (ps i)) (upd ls i l) jc :=
  pub_quiet hL hC hP hi hsd hpv hq (fun h ↦ by subst h; exact ⟨hP.p0, rfl, rfl, Iff.rfl⟩)
    (fun h ↦ ⟨hP.pw i (by omega) hi, rfl, rfl⟩) (fun h j hj ↦ by subst h; exact hj)
    (fun h ho ↦ by subst h; exact hP.out ho) (fun h hs ↦ by rw [hk]; exact hP.rem i (by omega) hi hs)
    (fun h ↦ by rw [hk]; exact hP.cap i (by omega) hi) (fun _ h ↦ h) (fun c h ↦ hP.tcl i c hi h) id
    (fun _ _ _ ↦ .inl ⟨rfl, hnc⟩)

theorem cap_lt {G0 r r' : Nat} (h : r < r') (h' : G0 ≤ r') : cap G0 r < cap G0 r' := by
  unfold cap; simp only [h', ↓reduceIte]; split <;> omega

end ProverAsm.Threads.Inv.Gen
