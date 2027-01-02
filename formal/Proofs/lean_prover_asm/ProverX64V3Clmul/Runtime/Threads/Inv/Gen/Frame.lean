import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.LiveSh

/-!
# The invariant's frame: what another thread's move leaves of a thread's view

At a state of the invariant (its witnesses given: the claims are ghost), a move of another thread (a step, but thread
0's from `out`), or any flush, leaves a thread's view of its private bytes (`Cls.pv` of its pointer, by `Priv`) and,
when it runs claim `c`, of the claim's bytes (`Site.Xc c`: the input no buffer holds, the output only its claimer's).
These are the facts a step that reads in several pieces needs of the moves between it and the thread's previous step
(`Atomic`):

- `Touch`, `ev_trk`: the tracked bytes a classified move may change, the words and its own claim's output;
- `step_keep`, `flush_keep`: the frame, of a step of another thread and of a flush.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop}

/-- **The tracked bytes a move at phase `p` may change**: the words, and the output of the claim it runs. -/
def Touch (P : Site) (p : Ph) (x : BitVec 64) : Prop := P.Wd x ∨ ∃ c, p = .claim c ∧ P.wr c x

/-- **A classified move changes no tracked byte off `Touch`**, applied to the view it read. -/
theorem ev_trk (hL : Laws A R) {p : Ph} {s l : L} {m : M} {es : List B} (h : Ev A R C P p s m l es)
    (hp : p ≠ .out) {x : BitVec 64} (hx : P.Trk x) (hn : ¬ Touch P p x) : R.byte (A.view m es) x = R.byte m x := by
  have hw : ¬ P.Wd x := fun h ↦ hn (.inl h)
  have hoff : ∀ {es : List B}, Off R P.Trk es → R.byte (A.view m es) x = R.byte m x := fun ho ↦ by
    rw [byte_view hL, lv_off fun e he hne ↦ ho e he x hne hx]
  cases p with
  | start => exact h.elim
  | idle => exact hoff h.2.1
  | gated =>
    rcases h.2 with ⟨-, hq⟩ | ⟨-, -, -, hs⟩
    · exact q_view hL hq x hx
    · exact hs.1 x hx fun h ↦ hw (Site.wd_ent h)
  | take =>
    rcases h.2 with ⟨-, hq⟩ | ⟨-, -, hs⟩ | ⟨hq, -⟩
    · exact q_view hL hq x hx
    · exact hs.1 x hx fun h ↦ hw (Site.wd_ctr h)
    · exact q_view hL hq x hx
  | got c => exact q_view hL h.2.1 x hx
  | claim c => exact h.elim
  | exit =>
    rcases h.2 with ⟨-, hq⟩ | ⟨-, -, hs⟩
    · exact q_view hL hq x hx
    · exact hs.1 x hx fun h ↦ hw (Site.wd_exi h)
  | st k =>
    rcases h.2 with ⟨-, rfl⟩ | ⟨-, -, e, rfl, hz⟩
    · rfl
    · rw [byte_view hL, lv_off fun e' he' hne ↦ by
        rw [List.mem_singleton] at he'; subst he'; exact hw (Site.stw_wd (hz.2.1 x hne))]
  | bump =>
    rcases h.2 with ⟨-, rfl⟩ | ⟨-, -, hs⟩
    · rfl
    · exact hs.1 x hx fun h ↦ hw (Site.wd_gen h)
  | wake => exact q_view hL h.2.1 x hx
  | close =>
    rcases h.2 with ⟨-, hq⟩ | ⟨-, -, hs⟩
    · exact q_view hL hq x hx
    · exact hs.1 x hx fun h ↦ hw (Site.wd_ent h)
  | wait j => exact q_view hL h.2.1 x hx
  | out => exact absurd rfl hp

/-- A step that changes only modes keeps every thread's pointer. -/
theorem tbOf_modes {S S' : Sys L M B G} {i : Nat} (hs : Step A i S S')
    (hth : ∀ j, (S'.thr j).map Thr.st = (S.thr j).map Thr.st) (j : Nat) : tbOf S' j = tbOf S j := by
  cases hj : S.thr j with
  | some tj => exact tbOf_eq (fun _ _ ↦ step_tb hs) hj
  | none =>
    have := hth j
    rw [hj] at this
    cases hj' : S'.thr j with
    | some _ => rw [hj'] at this; cases this
    | none => simp [tbOf, hj, hj']

/-- Thread `j` in claim `c` at a state of the invariant: it is after the publication and `c` is a claim. -/
theorem inv_claim {S : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {j c : Nat}
    (hj : j < P.T) (hp : ps j = .claim c) : Pub A R C P V Prog Post Hb fl S ps ls jc ∧ P.Cl c := by
  have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hj c hp
  exact ⟨hP, hP.tcl j c hj hp, (hP.tick j c hj (by rw [hp]; rfl)).1⟩

/-- **Another thread's step leaves thread `j`'s view of its private bytes, and of its claim's bytes when it runs
one**, at a state of the invariant with its witnesses (thread 0 not stepping from `out`): the mover at a phase
changes no tracked byte but the words (`ev_trk`: no phase is a claim's), in its claim only its claim's output
(`Claims.step`), which is another claim's. -/
theorem step_keep (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    (hHC : HeldCls A R C P Lo) {S S' : Sys L M B G} {i j : Nat} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hpr : Priv A R C P S)
    (hh : HeldOk A R C P Hb Lo S) (hlc : Lc S.lib) (hs : Step A i S S') (hno : ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)
    (hj : j < P.T) (hji : j ≠ i)
    (hstK : ps i = .start → ∀ t g l es, S.thr i = some t → SD A S S' i t.st g es →
      Moves A t.tb S.lib (t.st, S.view A i) g (l, es) → (S'.thr i).map Thr.st = some l →
      StMv A R C P Hb Lo St t.tb S S' i t.st g l es)
    (hsp0 : ps i = .start → ∀ t, S.thr i = some t → ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o) :
    tbOf S' j = tbOf S j ∧ Agree R (C.pv (tbOf S j)) (S'.view A j) (S.view A j) ∧
      (∀ c, ps j = .claim c → Agree R (P.Xc c) (S'.view A j) (S.view A j)) ∧
      Agree R (Hb j) (S'.view A j) (S.view A j) := by
  obtain ⟨t, ht⟩ := step_thr hs
  obtain ⟨hi, -⟩ := thr_ls hthr ht
  have hex : ∀ k < P.T, ∃ tk, S.thr k = some tk := fun k hk ↦ thr_some (s := ms k) (by rw [hthr k]; simp [hk])
  have htS : tbOf S i = t.tb := tbOf_some ht
  have hmvs := thr_moves hC hcls hthr hph hms hbody hlc hi ht fun h ↦ hsp0 h t ht
  -- a memory that keeps the claim's bytes keeps thread `j`'s view of them
  have hxc : ∀ c, (∀ x, P.Xc c x → R.byte S'.mem x = R.byte S.mem x) → S'.buf j = S.buf j →
      Agree R (P.Xc c) (S'.view A j) (S.view A j) := fun c hm hb x hx ↦ by
    rw [byte_sview hL, byte_sview hL, hb, hm x hx]
  -- the mover's entries on the tracked bytes: at a phase, only the words' (no phase is a claim's); in its claim, its
  -- claim's output; its facts on the private bytes
  have key : ∀ (m : M) g l es, Moves A t.tb S.lib (t.st, m) g (l, es) → m = S.view A i →
      SD A S S' i t.st g es → (S'.thr i).map Thr.st = some l →
      (∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ t.tb → ¬ C.pv tb' x) ∧ TD R (C.pv t.tb) es ∧
      (∀ e ∈ es, A.now t.st g e = true → ∀ x, R.Names e x → ¬ P.Trk x ∧ ∀ tb', ¬ C.pv tb' x) ∧
      (∀ c, ps j = .claim c → ∀ x, P.Xc c x → R.byte (A.view m es) x = R.byte m x) ∧
      (∀ e ∈ es, ∀ x, R.Names e x → ∀ k < P.T, k ≠ i → ¬ Hb k x) ∧ (C.ph l ≠ none → C.th t.tb l) := by
    intro m g l es hmv hm hsd hli
    have hsm : SmAg R C t.tb m t.st := hm ▸ hpr.sm i hi t ht
    have hro : RoAg R C C.roA m := hm ▸ hh.ro_view hL hcls hi
    rcases thr_cases hthr hph hms hbody hi ht with ⟨ci, hpi, hP, hprog⟩ | hsi | ⟨-, hp, -⟩
    rotate_left
    · -- a worker's move in its start (`StMv`): it names no tracked byte and no byte another thread holds
      subst hm
      have M := hstK hsi t g l es ht hsd hmv hli
      refine ⟨M.wr, M.td, fun e he hn x hne ↦ ⟨M.off e he x hne, M.now e he hn x hne⟩,
        fun c hpj x hx ↦ ?_, fun e he x hn k hk hki hb ↦ ?_, M.th⟩
      · rw [byte_view hL, lv_off fun e he hne ↦ M.off e he x hne (Site.trk_xc (inv_claim hbody hj hpj).2 hx)]
      · obtain ⟨h1, h2, h3, -⟩ := hh.off k hk x hb
        rcases M.nm e he x hn with h | h | h | h | h
        · exact h2 _ h
        · exact h3 _ h
        · exact hh.lib k hk x hb h
        · exact (M.lo x h).elim (hh.lib k hk x hb) fun h ↦ h.1.1 k hk hb
        · exact h.1 k hk hb
    rotate_right
    · by_cases htk : C.ph t.st = some .take
      · exact ⟨hcls.wr _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv,
          hcls.td _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv, fun e _ hn x hne ↦
          ⟨hcls.now _ _ _ _ (hC.keep _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv hlc) (by rw [htk]; simp) hn hne, fun tb' ↦
            hcls.nowPv _ _ _ _ tb' (hcls.lw _ (hC.keep _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv hlc)) (by rw [htk]; simp) hn hne⟩,
          fun c hpj x hx ↦ ev_trk hL (hcls.ev _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv) (by simp)
            (Site.trk_xc (inv_claim hbody hj hpj).2 hx) fun h ↦ h.elim
              (fun hw ↦ hok.wX x hw (hx.elim .inl fun h ↦ .inr ⟨c, (inv_claim hbody hj hpj).2, h⟩))
              fun ⟨c', h, _⟩ ↦ (by cases h),
          fun e he x hn k hk _ ↦ hh.phase_names hHC htk hsm (hcls.roAg hro) hmv e he x hn k hk,
          hcls.thv _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv⟩
      · subst hm
        obtain ⟨⟨-, hwr, hwp, htdp, hnow⟩, -, hln, hnext⟩ :=
          hC.step ci t.tb (ls i) S.lib t.st (S.view A i) g l es _ _ hprog htk hmv hlc
        obtain ⟨_, hprog', hhs⟩ := hnext (hh.hok hi)
        refine ⟨hwp, htdp, hnow, fun c hpj x hx ↦ ?_, hh.claim_names hL hC.sh hi hhs,
          fun hn ↦ hC.th _ _ _ _ _ _ _ hprog' (hln.resolve_left hn)⟩
        have hci : P.Cl ci := (inv_claim hbody hi hpi).2
        have hc : P.Cl c := (inv_claim hbody hj hpj).2
        rw [byte_view hL, lv_off fun e he hne ↦ ?_]
        have hw := hwr e he x hne (Site.trk_xc hc hx)
        rcases hx with hr | hw'
        · exact hok.rw ci x hci hw hr
        · obtain rfl := hok.ww c ci x hc hci hw' hw
          exact hji (hP.uniq j i c hj hi (by rw [hpj]; rfl) (by rw [hpi]; rfl))
    · have hno' : ps i ≠ .out := fun h ↦ hno t ht (by rw [hp, h])
      exact ⟨hcls.wr _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv,
        hcls.td _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv, fun e _ hn x hne ↦
        ⟨hcls.now _ _ _ _ (hC.keep _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv hlc) (by rw [hp]; simp) hn hne, fun tb' ↦
          hcls.nowPv _ _ _ _ tb' (hcls.lw _ (hC.keep _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv hlc)) (by rw [hp]; simp) hn hne⟩,
        fun c hpj x hx ↦ ev_trk hL (hcls.ev _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv) hno'
          (Site.trk_xc (inv_claim hbody hj hpj).2 hx) fun h ↦ h.elim
            (fun hw ↦ hok.wX x hw (hx.elim .inl fun h ↦ .inr ⟨c, (inv_claim hbody hj hpj).2, h⟩))
            fun ⟨c', h, _⟩ ↦ absurd (h ▸ hp) (hcls.noClaim _ c'),
        fun e he x hn k hk _ ↦ hh.phase_names hHC hp hsm (hcls.roAg hro) hmv e he x hn k hk,
        hcls.thv _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv⟩
  rcases step_shape hs ht with ⟨hm, hb, hth⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, hlj⟩ |
      ⟨g, l, es, hb0, hmv, hm, hb, hbj, hli, hlj⟩ | ⟨g, l, m, o, hsp⟩
  · have hv : ∀ k, S'.view A k = S.view A k := fun k ↦ by simp only [Sys.view, hm, hb]
    exact ⟨tbOf_modes hs hth j, fun x _ ↦ by rw [hv], fun _ _ x _ ↦ by rw [hv], fun x _ ↦ by rw [hv]⟩
  · have hsd : SD A S S' i t.st g es := ⟨hbj, .inl ⟨hd, hm, hb⟩⟩
    obtain ⟨hwp, htdp, hnow, hX, hnh, hthl⟩ := key _ _ _ _ hmv rfl hsd hli
    obtain ⟨-, hpv, -, -⟩ := priv_sd (Hb := Hb) hL hpr hi hex (fun _ _ ↦ step_tb hs) hsd hlj
      (fun e he x hn tb' hne ↦ hwp e he x hn tb' (htS ▸ hne)) (htS ▸ htdp)
      (fun e he hn x hne ↦ (hnow e he hn x hne).2 _) hnh hli (htS ▸ hcls.smAg (hpr.sm i hi t ht) hmv hthl)
    refine ⟨(hpv j hj hji).1, (hpv j hj hji).2.1, fun c hpj ↦ hxc c (fun x hx ↦ ?_) (hbj j hji),
      (hpv j hj hji).2.2.2⟩
    have hc : P.Cl c := (inv_claim hbody hj hpj).2
    rw [hm, byte_view hL, landed_lv fun e he hn hne ↦ (hnow e he hn x hne).1 (Site.trk_xc hc hx)]
  · have hsd : SD A S S' i t.st g es := ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩
    have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
    have hmv' : Moves A t.tb S.lib (t.st, S.view A i) g (l, es) := by rw [hv]; exact hmv
    obtain ⟨hwp, htdp, hnow, hX, hnh, hthl⟩ := key _ _ _ _ hmv' rfl hsd hli
    obtain ⟨-, hpv, -, -⟩ := priv_sd (Hb := Hb) hL hpr hi hex (fun _ _ ↦ step_tb hs) hsd hlj
      (fun e he x hn tb' hne ↦ hwp e he x hn tb' (htS ▸ hne)) (htS ▸ htdp)
      (fun e he hn x hne ↦ (hnow e he hn x hne).2 _) hnh hli (htS ▸ hcls.smAg (hpr.sm i hi t ht) hmv' hthl)
    refine ⟨(hpv j hj hji).1, (hpv j hj hji).2.1, fun c hpj ↦ hxc c (fun x hx ↦ ?_) (hbj j hji),
      (hpv j hj hji).2.2.2⟩
    have := hX c hpj x hx
    rw [hv] at this
    rw [hm, this]
  · exact absurd hsp (hmvs.2 _ _ _ _ _)

/-- **A flush leaves every thread's view of its private bytes, and a claimer's of its claim's bytes**, at a state
of the invariant with its witnesses. -/
theorem flush_keep (hL : Laws A R) (hok : P.Ok) (hso : ShOk R C P) (hcls : Classified A R C P Lc Lw)
    (hwd : ∀ k < P.ns, ∀ m, A.word m (P.sh k).fa = (P.sh k).v (R.byte m)) {S S' : Sys L M B G} {i j : Nat} {ls : Nat → L}
    {ps : Nat → Ph}
    {jc : Nat → Nat} (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hpr : Priv A R C P S)
    (hh : HeldOk A R C P Hb Lo S) (hf : Flush A i S S') (hj : j < P.T) :
    tbOf S' j = tbOf S j ∧ Agree R (C.pv (tbOf S j)) (S'.view A j) (S.view A j) ∧
      (∀ c, ps j = .claim c → Agree R (P.Xc c) (S'.view A j) (S.view A j)) ∧
      Agree R (Hb j) (S'.view A j) (S.view A j) := by
  have hi : i < P.T := Classical.byContradiction fun h ↦ by
    have hb := hbT i (by omega)
    cases hf with
    | head hne => exact hne hb
    | pass k _ hk => rw [hb] at hk; cases hk
  obtain ⟨-, hpv⟩ := priv_flush hL hpr hi hf
  refine ⟨(hpv j hj).1, (hpv j hj).2, fun c hpj x hx ↦ ?_, (held_flush hh hL hso hcls hwd hi hf).2.1 j hj⟩
  obtain ⟨hP, hc⟩ := inv_claim hbody hj hpj
  obtain ⟨N, hN, -, hv, -⟩ := flush_data hL hf (hP.td i hi)
  refine hv j x (Site.trk_xc hc hx) ?_
  by_cases hji : j = i
  · exact .inl hji
  · refine .inr fun hx' ↦ ?_
    obtain ⟨e, he, hn⟩ := hN x hx'
    obtain ⟨⟨c', hc', hw'⟩, -⟩ := hP.bufT i hi e he x hn (Site.trk_xc hc hx)
    rcases hx with hr | hw
    · exact hok.rw c' x hc' hw' hr
    · exact (pub_claimR hP hj hpj hc).2 i hi (Ne.symm hji) e he x hn hw

end ProverAsm.Threads.Inv.Gen
