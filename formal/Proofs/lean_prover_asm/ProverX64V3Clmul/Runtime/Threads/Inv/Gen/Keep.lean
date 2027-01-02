import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Held

/-!
# Every move keeps the pool's invariant

`inv_move`: on any `Arch` read faithfully (`Laws`) whose steps are classified (`Classified`), for a site meeting
its static premises (`Site.Ok`) with its claims' sequential facts (`Claims`): every flush, and every step but
thread 0's from `out`, keeps `Inv`. Steps that change only modes keep it as they are; a moving step is a buffered
one or one on memory (`SD`), kept before the publication by `pre_move`, after it by `pub_move`; flushes by
`pre_flush` and `pub_flush`. A spawn is no move of a thread at a phase.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

/-- Every move of a thread at a phase but `out` keeps its kind. -/
theorem ev_wk {p : Ph} {s : L} {m : M} {l : L} {es : List B} (h : Ev A R C P p s m l es) (hp : p ≠ .out) :
    C.wk l = C.wk s := by
  cases p with
  | start => exact h.1
  | idle => exact h.1
  | out => exact absurd rfl hp
  | claim c => exact h.elim
  | _ => exact h.1.2

/-- `Pre` and `Pub` read memory and the buffers only (and the threads through `ls`). -/
theorem body_same {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat} (hm : S'.mem = S.mem)
    (hb : S'.buf = S.buf) (ht : ∀ j, tbOf S' j = tbOf S j) (hs : ∀ j, (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (h : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) :
    (Pre A R C P V S' ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S' ps ls jc := by
  have hcl := fun c (h : ClaimSt A R P V Prog Post Hb fl S ps ls c) ↦ claimSt_congr hm hb ht hs h
  obtain ⟨m, t, b, g⟩ := S
  obtain ⟨m', t', b', g'⟩ := S'
  simp only at hm hb
  subst hm hb
  rcases h with ⟨hp, hz⟩ | hp
  · exact .inl ⟨{ hp with }, hz⟩
  · exact .inr { hp with claims := fun c hc ↦ hcl c (hp.claims c hc) }

/-- `Priv` reads memory, the buffers, the threads' pointers and their states only. -/
theorem priv_same {S S' : Sys L M B G} (hm : S'.mem = S.mem) (hb : S'.buf = S.buf) (ht : ∀ j, tbOf S' j = tbOf S j)
    (hst : ∀ j, (S'.thr j).map Thr.st = (S.thr j).map Thr.st) (h : Priv A R C P S) : Priv A R C P S' :=
  ⟨fun a b ha hb' hab ↦ by rw [ht, ht]; exact h.dtb a b ha hb' hab,
    fun k hk e he x hn j hj hjk ↦ by rw [ht]; rw [hb] at he; exact h.buf k hk e he x hn j hj hjk,
    fun k hk g hg ↦ by rw [ht]; rw [hb] at hg; exact h.td k hk g hg,
    fun k hk t' ht' ↦ by
      obtain ⟨t, h0, hs⟩ := thr_st (hst k).symm ht'
      have htb : t'.tb = t.tb := by have := ht k; simpa [tbOf, ht', h0] using this
      have hv : S'.view A k = S.view A k := by simp only [Sys.view, hm, hb]
      rw [hv, ← hs, htb]; exact h.sm k hk t h0⟩

/-- **A step keeps every thread that was there, with its thread pointer.** -/
theorem step_tb {S S' : Sys L M B G} {i : Nat} (h : Step A i S S') {j : Nat} {t : Thr L}
    (ht : S.thr j = some t) : ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb := by
  cases h with
  | exec hti => ?_
  | execD hti => ?_
  | sleep hti => ?_
  | spurious hti => ?_
  | resume hti => ?_
  | wake W R hti =>
    by_cases hji : j = i
    · subst hji; rw [hti] at ht; cases ht; exact ⟨_, ite_eq_left rfl, rfl⟩
    · simp only [hji, ↓reduceIte, ht, Option.map_some]
      split <;> (try split) <;> exact ⟨_, rfl, rfl⟩
  | spawn k hti _ _ hk =>
    by_cases hji : j = i
    · subst hji; rw [hti] at ht; cases ht; exact ⟨_, ite_eq_left rfl, rfl⟩
    · have hjk : j ≠ k := fun h ↦ by subst h; rw [hk] at ht; cases ht
      exact ⟨t, by simp [hji, hjk, ht], rfl⟩
  all_goals
    by_cases hji : j = i
    · subst hji; rw [hti] at ht; cases ht; exact ⟨_, ite_eq_left rfl, rfl⟩
    · exact ⟨t, by simp [Sys.set, hji, ht], rfl⟩

/-- A thread's pointer as it was, and it is still there: the form `OwnBuf`'s carrying needs. -/
theorem tb_eq {S S' : Sys L M B G} (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    {j : Nat} {t t' : Thr L} (ht : S.thr j = some t) (ht' : S'.thr j = some t') : t'.tb = t.tb := by
  obtain ⟨t'', h, he⟩ := htb j t ht
  rw [ht'] at h; cases h; exact he

/-- **Into a free phase only from a free one**, or by the exit's locked step on memory, whose thread's buffer is
empty. -/
theorem ev_free {p p' : Ph} {s : L} {m : M} {l : L} {es : List B} (h : Ev A R C P p s m l es)
    (hl : C.ph l = some p') (hf : p'.free) (hp : p ≠ .out) : p.free ∨ (p = .exit ∧ A.direct s) := by
  cases p with
  | start | idle | gated => exact .inl rfl
  | out => exact absurd rfl hp
  | exit =>
    obtain ⟨-, ⟨h, -⟩ | ⟨-, hd, -⟩⟩ := h
    · rw [hl, Option.some.injEq] at h; subst h; cases hf
    · exact .inr ⟨rfl, hd⟩
  | st k =>
    obtain ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h
    · cases hf
    · split at hf <;> cases hf
  | bump => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf
  | wake => obtain ⟨-, -, h | h⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf
  | take =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩⟩ := h
    · rw [hl, Option.some.injEq] at h; subst h; cases hf
    · rw [hl, Option.some.injEq] at h; subst h; cases hf
    · rw [hl, Option.some.injEq] at h; subst h; split at hf <;> cases hf
  | got c =>
    obtain ⟨-, -, h | ⟨-, h⟩ | ⟨-, h⟩⟩ := h
    · rw [hl, Option.some.injEq] at h; subst h; cases hf
    · rw [hl] at h; cases h
    · rw [hl, Option.some.injEq] at h; subst h; split at hf <;> cases hf
  | claim c => exact h.elim
  | close => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf
  | wait j => obtain ⟨-, -, h | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf

/-- **A moving step keeps each free worker's buffer on its own bytes**: the mover's new entries by `Classified.own`,
or none (a step on memory); a worker freed by its exit's locked step has an empty buffer. -/
theorem own_sd (hcls : Classified A R C P Lc Lw) {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph}
    (hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t) {i : Nat} (hph : C.ph (ls i) = some (ps i))
    (hown : OwnBuf R C P S ps) (hno : ps i ≠ .out)
    {t : Thr L} (ht : S.thr i = some t) {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb g0 (ls i, S.view A i) g (l, es)) (hsm : SmAg R C t.tb (S.view A i) (ls i))
    (hro : RoAg R C (C.roOf (ps i)) (S.view A i))
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) {p' : Ph}
    (hl : p'.free → C.ph l = some p') :
    OwnBuf R C P S' (upd ps i p') := by
  intro j t' h1 hj ht' hf e he x hn
  obtain ⟨tj, htj⟩ := hex j h1 hj
  rw [tb_eq htb htj ht']
  by_cases hji : j = i
  · subst hji
    rw [upd_same] at hf
    rw [ht] at htj; cases htj
    have hev := hcls.ev _ _ _ _ _ _ _ _ hph hsm hro hmv
    rcases hsd.2 with ⟨hd, -, hb⟩ | ⟨-, -, hb⟩
    · rw [(held_flat hb).1] at he
      have hpf : (ps j).free := (ev_free hev (hl hf) hf hno).resolve_right fun h ↦ hd h.2
      rcases List.mem_append.mp he with he | he
      · exact hown j t h1 hj ht hpf e he x hn
      · exact hcls.own _ _ _ _ _ _ _ _ hph hsm hro hpf hd hmv e he x hn
    · rw [hb] at he; cases he
  · rw [upd_ne ps p' hji] at hf
    rw [hsd.1 j hji] at he
    exact hown j tj h1 hj htj hf e he x hn

/-! ## The private bytes -/

theorem tbOf_eq {S S' : Sys L M B G} (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    {j : Nat} {t : Thr L} (ht : S.thr j = some t) : tbOf S' j = tbOf S j := by
  obtain ⟨t', ht', he⟩ := htb j t ht
  simp [tbOf, ht, ht', he]

theorem tbOf_some {S : Sys L M B G} {j : Nat} {t : Thr L} (ht : S.thr j = some t) : tbOf S j = t.tb := by
  simp [tbOf, ht]

/-- **A flush keeps the private bytes**, and every thread's view of its own. -/
theorem priv_flush (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} (hpr : Priv A R C P S) (hi : i < P.T)
    (hf : Flush A i S S') :
    Priv A R C P S' ∧ ∀ k < P.T, tbOf S' k = tbOf S k ∧ Agree R (C.pv (tbOf S k)) (S'.view A k) (S.view A k) := by
  obtain ⟨hthr, -, hbj, -⟩ := flush_shape hf
  have htb : ∀ k, tbOf S' k = tbOf S k := fun k ↦ by simp [tbOf, hthr]
  obtain ⟨hsub, hfl⟩ := flush_flat hL hf (hpr.td i hi)
  have hag : ∀ k < P.T, Agree R (C.pv (tbOf S k)) (S'.view A k) (S.view A k) := by
    intro k hk x hx
    rcases hfl with hc | ⟨Pe, e, Qe, hb, hb', hm, hd⟩
    · obtain ⟨hfl, hm, -⟩ := hc
      rw [byte_sview hL, byte_sview hL, hm]
      by_cases hki : k = i
      · subst hki; rw [hfl]
      · rw [hbj k hki]
    · rw [byte_sview hL, byte_sview hL]
      by_cases hki : k = i
      · subst hki; rw [hb, hb', hm, hL.apply]; exact lv_flush hd hx _
      · have he : e ∈ (S.buf i).flatten := by rw [hb]; simp
        rw [hbj k hki, hm, hL.apply, lastV_nn fun hn ↦ hpr.buf i hi e he x hn k hk hki hx]
  refine ⟨⟨fun a b ha hb hab ↦ by rw [htb, htb]; exact hpr.dtb a b ha hb hab,
    fun k hk e' he' x hn j hj hjk ↦ by rw [htb]; exact hpr.buf k hk e' (flush_sub hf k e' he') x hn j hj hjk,
    fun k hk g' hg' ↦ ?_, fun k hk t' ht' ↦ ?_⟩, fun k hk ↦ ⟨htb k, hag k hk⟩⟩
  · rw [htb]
    by_cases hki : k = i
    · subst hki; obtain ⟨g, hg, hs⟩ := hsub g' hg'; exact td_sub (hpr.td k hk g hg) hs
    · rw [hbj k hki] at hg'; exact hpr.td k hk g' hg'
  · rw [hthr] at ht'
    refine ⟨(hpr.sm k hk t' ht').1, fun x hx ↦ ?_⟩
    rw [hag k hk x (by rw [tbOf_some ht']; exact hx)]
    exact (hpr.sm k hk t' ht').2 x hx

/-- **A moving step of thread `i` keeps the private bytes**: every other thread's pointer and view of its own, and
thread `i`'s view of its own is the step's entries applied to the view it read. -/
theorem priv_sd (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B}
    (hpr : Priv A R C P S) (hi : i < P.T) (hex : ∀ j < P.T, ∃ tj, S.thr j = some tj)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) (hsd : SD A S S' i s g es)
    (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (hwr : ∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ tbOf S i → ¬ C.pv tb' x) (htd : TD R (C.pv (tbOf S i)) es)
    (hnow : ∀ e ∈ es, A.now s g e = true → ∀ x, R.Names e x → ¬ C.pv (tbOf S i) x)
    (hwh : ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, j ≠ i → ¬ Hb j x) {l : L}
    (hli : (S'.thr i).map Thr.st = some l) (hsmv : SmAg R C (tbOf S i) (A.view (S.view A i) es) l) :
    Priv A R C P S' ∧ PvK0 A R C P Hb S S' i ∧ tbOf S' i = tbOf S i ∧
      Agree R (C.pv (tbOf S i)) (S'.view A i) (A.view (S.view A i) es) := by
  have hT : ∀ j < P.T, tbOf S' j = tbOf S j := fun j hj ↦ let ⟨_, h⟩ := hex j hj; tbOf_eq htb h
  have hbi : ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ e ∈ es := fun e he ↦ by
    rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
    · rw [(held_flat hb).1] at he
      exact (List.mem_append.mp he).imp id held_mem
    · rw [hb'] at he; cases he
  have hagi : Agree R (C.pv (tbOf S i)) (S'.view A i) (A.view (S.view A i) es) := fun x hx ↦ by
    rw [sd_viewX hL (fun e he hn hne ↦ hnow e he hn x hne hx) hsd, byte_view hL]
  refine ⟨⟨fun a b ha hb hab ↦ by rw [hT a ha, hT b hb]; exact hpr.dtb a b ha hb hab,
    fun k hk e he x hn j hj hjk ↦ ?_, fun k hk g' hg' ↦ ?_, fun k hk t' ht' ↦ ?_⟩,
    fun j hj hji ↦ ⟨hT j hj, fun x hx ↦ sd_other hL (fun e he hn ↦ hwr e he x hn _
      (hpr.dtb j i hj hi hji) hx) hsd hji, hlj j hji,
      fun x hx ↦ sd_other hL (fun e he hn ↦ hwh e he x hn j hj hji hx) hsd hji⟩, hT i hi, fun x hx ↦ ?_⟩
  · rw [hT j hj]
    by_cases hki : k = i
    · subst hki
      rcases hbi e he with he | he
      · exact hpr.buf k hk e he x hn j hj hjk
      · exact hwr e he x hn _ (hpr.dtb j k hj hk hjk)
    · rw [hsd.1 k hki] at he; exact hpr.buf k hk e he x hn j hj hjk
  · rw [hT k hk]
    by_cases hki : k = i
    · subst hki
      rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
      · rcases (held_flat hb).2 g' hg' with h | rfl
        · exact hpr.td k hk g' h
        · exact htd.sublist List.filter_sublist
      · rw [hb'] at hg'; cases hg'
    · rw [hsd.1 k hki] at hg'; exact hpr.td k hk g' hg'
  · have htk : t'.tb = tbOf S k := by rw [← hT k hk, tbOf_some ht']
    rw [htk]
    by_cases hki : k = i
    · subst hki
      rw [ht'] at hli
      cases hli
      exact ⟨hsmv.1, fun x hx ↦ by rw [hagi x hx]; exact hsmv.2 x hx⟩
    · obtain ⟨t, ht, hst⟩ := thr_st (hlj k hki).symm ht'
      have hsm := hpr.sm k hk t ht
      rw [tbOf_some ht, ← hst]
      refine ⟨hsm.1, fun x hx ↦ ?_⟩
      rw [sd_other hL (fun e he hn ↦ hwr e he x hn _ (hpr.dtb k i hk hi hki) (by rw [tbOf_some ht]; exact hx)) hsd hki]
      exact hsm.2 x hx
  · exact hagi x hx

/-- No thread is in a claim before the publication. -/
theorem pre_nc {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} (h : Pre A R C P V S ps ls) {i : Nat}
    (hi : i < P.T) (c : Nat) : ps i ≠ .claim c := fun hc ↦ by
  by_cases h0 : i = 0
  · subst h0; rcases h.p0 with ⟨k, -, h'⟩ | h' <;> rw [hc] at h' <;> cases h'
  · have := h.pw i (by omega) hi; rw [hc] at this; cases this

/-- **A thread of the invariant is at its phase, or in its claim** (after the publication, its state the claim's). -/
theorem thr_cases {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t) :
    (∃ c, ps i = .claim c ∧ Pub A R C P V Prog Post Hb fl S ps ls jc ∧ Prog c t.tb (ls i) t.st (S.view A i) (Hb i) fl) ∨
      ((∀ c, ps i ≠ .claim c) ∧ C.ph t.st = some (ps i) ∧ t.st = ls i) := by
  have hti : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  by_cases hcl : ∃ c, ps i = .claim c
  · obtain ⟨c, hp⟩ := hcl
    have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
    exact .inl ⟨c, hp, hP, claim_prog hP hi hp ht⟩
  · have hnc : ∀ c, ps i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
    have hls : t.st = ls i := hti.trans (hms i hi hnc)
    exact .inr ⟨hnc, by rw [hls, (hph i hi).1, Ph.pre_of hnc], hls⟩

/-- **A thread's moves at a state of the invariant keep `Lc` and spawn nothing**: at a phase by `Claims.keep` and
`Classified.spawn`; in a claim, not back in `drain`, by `Claims.step` and `Claims.spawn`; back in `drain`, at `take`. -/
theorem thr_moves (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw) {S : Sys L M B G}
    {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hlc : Lc S.lib)
    {i : Nat} (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t) :
    (∀ g l es, Moves A t.tb S.lib (t.st, S.view A i) g (l, es) → Lc g) ∧
      ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o := by
  have hti : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  by_cases hcl : ∃ c, ps i = .claim c
  · obtain ⟨c, hp⟩ := hcl
    have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
    by_cases htk : C.ph t.st = some .take
    · exact ⟨fun g l es hmv ↦ hC.keep _ _ _ _ _ _ _ _ htk hmv hlc,
        fun d g l m o hsp ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [htk]; simp)⟩
    · have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
      obtain ⟨⟨t0, ht0, hprog⟩, -⟩ := pub_claimR hP hi hp hc
      rw [ht] at ht0; cases ht0
      rw [tbOf_some ht] at hprog
      exact ⟨fun g l es hmv ↦ (hC.step c t.tb (ls i) S.lib t.st _ g l es _ _ hprog htk hmv hlc).2.1,
        hC.spawn c t.tb (ls i) t.st _ _ _ hprog htk S.lib⟩
  · have hp : C.ph t.st = some (ps i) := by
      rw [hti, hms i hi fun c h ↦ hcl ⟨c, h⟩, (hph i hi).1, Ph.pre_of fun c h ↦ hcl ⟨c, h⟩]
    exact ⟨fun g l es hmv ↦ hC.keep _ _ _ _ _ _ _ _ hp hmv hlc,
      fun d g l m o hsp ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)⟩

variable (C) in
/-- **Thread `i`'s move from `S` to `S'` refused its request** (`Cls.nul` of its states before and after). -/
def NulMove (S S' : Sys L M B G) (i : Nat) : Prop :=
  ∃ t t', S.thr i = some t ∧ S'.thr i = some t' ∧ C.nul t.st t'.st

variable (A R C P V Prog Hb fl Lo Post) in
/-- **The invariant after a move of thread `i` from the memory `m`, the others' phases, protocol states and held bytes
kept**, the flag set only if `X` (the move refused a claimer's request), the shared words moved by their protocols. -/
abbrev InvK (m : M) (X : Prop) (S' : Sys L M B G) (i : Nat) (ls : Nat → L) (ps : Nat → Ph) : Prop :=
  ∃ (Hb' : Nat → BitVec 64 → Prop) (fl' : Prop) (ls' ms' : Nat → L) (ps' : Nat → Ph) (jc' : Nat → Nat),
    InvW A R C P V Prog Post Hb' fl' Lo S' ls' ms' ps' jc' ∧ (fl' → fl ∨ X) ∧
      (∀ j, j ≠ i → ps' j = ps j ∧ ls' j = ls j ∧ Hb' j = Hb j) ∧ ShR R P m S'.mem

theorem invK_mono {X Y : Prop} (hXY : X → Y) {m : M} {S' : Sys L M B G} {i : Nat} {ls : Nat → L} {ps : Nat → Ph}
    (h : InvK A R C P V Prog Hb fl Lo Post m X S' i ls ps) : InvK A R C P V Prog Hb fl Lo Post m Y S' i ls ps :=
  let ⟨hb, f, a, b, c, d, hw, hf, hk⟩ := h
  ⟨hb, f, a, b, c, d, hw, fun h ↦ (hf h).imp_right hXY, hk⟩

/-- A moving step of thread `i`, at a phase outside a claim but thread 0's `out`, keeps the invariant, the held
bytes as they were (`held_phase`). -/
theorem inv_sd (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hown : OwnBuf R C P S ps) (hpr : Priv A R C P S) (hh : HeldOk A R C P Hb Lo S) {i : Nat} (hi : i < P.T)
    (hnc : ∀ c, ps i ≠ .claim c) (hno : ps i ≠ .out) {t : Thr L}
    (ht : S.thr i = some t) {l : L} {es : List B} (hsd : SD A S S' i (ls i) S'.lib es)
    (hmv : Moves A t.tb S.lib (ls i, S.view A i) S'.lib (l, es)) (hlc : Lc S.lib)
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S'.buf j = [])
    (hs : Step A i S S')
    (hsp : ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) (hts : t.st = ls i) {X : Prop} :
    InvK A R C P V Prog Hb fl Lo Post S.mem X S' i ls ps := by
  have hphi : C.ph (ls i) = some (ps i) := by rw [(hph i hi).1, Ph.pre_of hnc]
  have hsm : SmAg R C t.tb (S.view A i) (ls i) := by rw [← hts]; exact hpr.sm i hi t ht
  have hro : RoAg R C C.roA (S.view A i) := hh.ro_view hL hcls hi
  -- the threads' modes: the mover owes no wake and names no shared word, so a sleeper and a winner keep theirs
  have hwv := hh.phase_wv hL hC.sh hHC hphi hsm (hcls.roAg hro) hmv hsd
  have hrn : RunOk A R C P Hb S' := by
    refine ⟨hrun, pend_step hh.run.sl hs (fun t' ht' ↦ by rw [ht] at ht'; cases ht'; exact hsp) ?_ ?_, ?_⟩
    · rintro j tj a v - - - - ⟨-, k, hk, rfl, -⟩ hv hv'
      rw [hC.word k hk, hwv k hk, ← hC.word k hk] at hv'; exact absurd hv hv'
    · intro t' a ht' hpw; rw [ht] at ht'; cases ht'; rw [hts] at hpw; exact absurd hpw (hC.pwPh _ _ _ hphi)
    · intro k hk hi' hd
      rw [hwv k hk] at hi' hd
      obtain ⟨j, hj, tj, htj, hn, hg⟩ := hh.run.rn k hk hi' hd
      have hji : j ≠ i := fun h ↦ by subst h; rw [ht] at htj; cases htj; rw [hts, hphi] at hn; cases hn
      obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs hji htj
      exact ⟨j, hj, t', ht', hst ▸ hn, hg⟩
  have hwk : C.wk l = decide (i ≠ 0) := by
    rw [ev_wk (hcls.ev _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv) hno]; exact (hph i hi).2
  have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])
  have htS : tbOf S i = t.tb := tbOf_some ht
  obtain ⟨hh', hnm, hshm, hshi⟩ := held_phase hh hL hC.sh hHC hcls hi hphi hsm (hcls.roAg hro) hmv hsd hrn
    (fun j hj ↦ let ⟨_, h⟩ := hex j hj; tbOf_eq htb h) htS fun j hj hji ↦ htS ▸ hpr.dtb j i hj hi hji
  obtain ⟨hpr', hpv, hti, hag⟩ := priv_sd (s := ls i) (Hb := Hb) hL hpr hi hex htb hsd hlj
    (fun e he x hn tb' hne ↦ hcls.wr _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv e he x hn tb' (htS ▸ hne))
    (htS ▸ hcls.td _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv)
    (fun e _ hn x hne ↦ hcls.nowPv (ls i) S'.lib e x _ (hcls.lw _ (hC.keep _ _ _ _ _ _ _ _ hphi hmv hlc))
      (by rw [hphi]; simp) hn hne)
    (fun e he x hn j hj _ ↦ hnm e he x hn j hj) hli (htS ▸ hcls.smAgP hphi hsm (hcls.roAg hro) hmv)
  replace hpv := hpv.withSh fun j hj _ ↦ hh.shr_view hL hC.sh hh' hshm hj
  have hownH : Agree R (Hb i) (S'.view A i) (A.view (S.view A i) es) := fun x hx ↦ by
    rw [sd_viewX hL (fun e he _ hne ↦ hnm e he x hne i hi hx) hsd, byte_view hL]
  have hthr' : ∀ j, (S'.thr j).map Thr.st = if j < P.T then some (upd ms i l j) else none := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [hli]; simp [hi]
    · rw [hlj j hji, hthr j, upd_ne ms l hji]
  have hbT' : ∀ j, P.T ≤ j → S'.buf j = [] := fun j hj ↦ by rw [hsd.1 j (by omega)]; exact hbT j hj
  have hown' : ∀ p' : Ph, (p'.free → C.ph l = some p') → OwnBuf R C P S' (upd ps i p') := fun p' hl ↦
    own_sd hcls (fun j _ hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])) hphi hown hno ht hsd hmv hsm
      (hcls.roAg hro) htb hl
  have hfin : ∀ p' jc', C.ph l = some p' →
      ((Pre A R C P V S' (upd ps i p') (upd ls i l) ∧ ∀ i, jc' i = 0) ∨
        Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc') →
        InvK A R C P V Prog Hb fl Lo Post S.mem X S' i ls ps :=
    fun p' jc' hl hb ↦ ⟨Hb, fl, upd ls i l, upd ms i l, upd ps i p', jc', ⟨hthr', hbT',
      fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp [hl, hwk, Ph.pre_of fun c h ↦ hcls.noClaim l c (h ▸ hl)]
        · rw [upd_ne ls l hji, upd_ne ps p' hji]; exact hph j hj,
      fun j hj hnc' ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · rw [upd_ne ms l hji, upd_ne ls l hji]; exact hms j hj (by rwa [upd_ne ps p' hji] at hnc'),
      hb, hown' p' fun _ ↦ hl, hpr', hh'⟩, .inl, fun j hj ↦ ⟨upd_ne ps p' hj, upd_ne ls l hj, rfl⟩, hshm⟩
  -- the mover, at a phase, holds no guarded byte: a word not begun or complete keeps it free, a running one's winner
  -- is at no phase
  have hng : ∀ j < P.ns, ∀ x, (P.sh j).g x → ¬ Hb i x := fun j hj x hg hx ↦ by
    by_cases hinc : (P.sh j).inc (wv R P S j)
    · exact (hh.inc j hj hinc x hg).2.1 i hi hx
    by_cases hd : (P.sh j).done (wv R P S j)
    · exact (hh.done j hj hd x (hC.sh.gp j hj _ x hg)).1.2.1 i hi hx
    obtain ⟨j', hj', tj, htj, hn, hgj⟩ := hh.run.rn j hj hinc hd
    by_cases hji : j' = i
    · subst hji; rw [ht] at htj; cases htj; rw [hts, hphi] at hn; cases hn
    · exact hh.apart j' i hj' hi hji x (hgj x hg) hx
  rcases hbody with ⟨hpre, hz⟩ | hP
  · obtain ⟨p', hl, h | h⟩ :=
      pre_move (Prog := Prog) (Post := Post) (Hb := Hb) (fl := fl) hL hok hcls hpre hi hphi hsd hmv hsm hro
        (hC.keep _ _ _ _ _ _ _ _ hphi hmv hlc)
    · exact hfin p' jc hl (.inl ⟨h, hz⟩)
    · exact hfin p' _ hl (.inr h)
  · rcases pub_move hL hC hok hcls hP hi hphi (hph i hi).2 hsd hmv hsm hro hlc hno hli hpv
      ⟨htS, hti.trans htS, by rw [← htS]; exact hag⟩ hownH hshi hng with ⟨p', jc', hl, h⟩ | ⟨c, hpc, -, h⟩
    · exact hfin p' jc' hl (.inr h)
    · refine ⟨Hb, fl, ls, upd ms i l, upd ps i (.claim c), jc, ⟨hthr', hbT', fun j hj ↦ ?_, fun j hj hnc' ↦ ?_,
        .inr h, hown' _ (fun hf ↦ by cases hf), hpr', hh'⟩, .inl, fun j hj ↦ ⟨upd_ne ps _ hj, rfl, rfl⟩, hshm⟩
      · by_cases hji : j = i
        · subst hji; rw [upd_same]; exact ⟨by rw [(hph j hj).1, hpc]; rfl, (hph j hj).2⟩
        · rw [upd_ne ps _ hji]; exact hph j hj
      · by_cases hji : j = i
        · subst hji; rw [upd_same] at hnc'; exact absurd rfl (hnc' c)
        · rw [upd_ne ms l hji]; exact hms j hj (by rwa [upd_ne ps _ hji] at hnc')

/-- **A claim's step keeps the invariant**: the claimer, in claim `c` and not back in `drain`, steps as the claim's
run does (`Claims.step`), holding the bytes `H'` after it (`held_claim`), the flag set if the move was refused; its
phase and protocol state stay. A claim waits only at a draining step (`Claims.wait`), so a woken claimer's return takes
nothing from the library. The threads' modes: a sleeper on a word the step moves off its value gets the mover's wake
owed (`Claims.pw`), a wake owed is kept or done with a count above every sleeper's number (`wake_all`), and a running
word's guarded bytes stay with a thread at no phase (`HStep`, `Claims.fin`). -/
theorem inv_cstep (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i)
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) (hown : OwnBuf R C P S ps) (hpr : Priv A R C P S)
    (hh : HeldOk A R C P Hb Lo S) {i c : Nat}
    (hi : i < P.T) (hp : ps i = .claim c) {t : Thr L} (ht : S.thr i = some t) (htk : C.ph t.st ≠ some .take)
    {l : L} {es : List B} (hsd : SD A S S' i t.st S'.lib es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A i) S'.lib (l, es)) (hlc : Lc S.lib)
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hgv : t.mode = .run → ¬ A.direct t.st → A.wake t.st = none →
      ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ A.gives S.lib S'.lib e)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S'.buf j = [])
    (hs : Step A i S S') :
    InvK A R C P V Prog Hb fl Lo Post S.mem (C.nul t.st l) S' i ls ps := by
  have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
  obtain ⟨⟨t0, ht0, hprog⟩, -⟩ := pub_claimR hP hi hp hc
  rw [ht] at ht0; cases ht0
  have htS : tbOf S i = t.tb := tbOf_some ht
  rw [htS] at hprog
  obtain ⟨⟨htd, hwr, hwp, htdp, hnow⟩, -, hln, hnext⟩ :=
    hC.step c t.tb (ls i) S.lib t.st (S.view A i) S'.lib l es (Hb i) fl hprog htk hmv hlc
  obtain ⟨H', hprog', hhs⟩ := hnext (hh.hok hi)
  have hgv' : ¬ A.direct t.st → A.wake t.st = none → ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten,
      ¬ A.gives S.lib S'.lib e := fun hd hw ↦ (Classical.em (t.mode = .run)).elim (fun hr ↦ hgv hr hd hw) fun hr ↦ by
    obtain ⟨⟨a, v⟩, hw'⟩ := Option.ne_none_iff_exists'.mp (hh.run.wt i hi t ht hr).1
    exact absurd (hC.wait _ _ _ _ _ _ _ hprog htk a v hw').1 hd
  have hsp : ∀ t', S.thr i = some t' → ∀ g l m o, ¬ A.spawn t'.tb S.lib (t'.st, S.mem) g (l, m) o :=
    fun t' ht' ↦ by rw [ht] at ht'; cases ht'; exact hC.spawn _ _ _ _ _ _ _ hprog htk _ _
  have hwv := hh.claim_wv hL hC.sh hi hsd hhs
  obtain ⟨hpw1, hpw2⟩ := hC.pw _ _ _ _ _ _ _ _ _ _ _ hprog htk hmv
  obtain ⟨t', ht'⟩ := thr_some hli
  have hst : t'.st = l := by rw [ht'] at hli; exact Option.some.inj hli
  have hnone : ∀ k < P.ns, ∀ x, (P.sh k).g x → H' x → C.ph l = none := fun k hk x hg hx ↦
    hln.resolve_right fun htk' ↦ (hC.fin _ _ _ _ _ _ _ hprog' htk').2 k hk x hg hx
  have hrn : RunOk A R C P (upd Hb i H') S' := by
    refine ⟨hrun, pend_step hh.run.sl hs hsp ?_ ?_, ?_⟩
    · rintro j tj a v - - - - ⟨-, k, hk, rfl, hq⟩ hv hv'
      have e1 : (P.sh k).v (R.byte (S.view A i)) = A.word S.mem (P.sh k).fa :=
        (hh.wv_view hL hC.sh hi hk).trans (hC.word k hk S.mem).symm
      have e2 : (P.sh k).v (R.byte (A.view (S.view A i) es)) = A.word S'.mem (P.sh k).fa :=
        (hwv k hk).symm.trans (hC.word k hk _).symm
      exact ⟨t', ht', hst ▸ hpw1 k hk (by rw [e1, hv]; exact hq) (by rw [e1, e2, hv]; exact hv')⟩
    · intro t0 a ht0 hpw
      rw [ht] at ht0; cases ht0
      rcases hpw2 a hpw with h | ⟨n, hwk, hn⟩
      · exact .inl ⟨t', ht', hst ▸ h⟩
      · have hwt : A.wait t.st = none := by
          cases hw : A.wait t.st with
          | none => rfl
          | some av => exact absurd hpw ((hC.wait _ _ _ _ _ _ _ hprog htk av.1 av.2 hw).2.2.2 a)
        have hr : t.mode = .run := Classical.byContradiction fun hr ↦ (hh.run.wt i hi t ht hr).1 hwt
        refine .inr (wake_all hs ht hr hwk hwt (hsp t ht) fun j hj ↦ ?_)
        obtain ⟨tj, htj, -⟩ := hj
        have := hthr j
        rw [htj] at this
        exact Nat.lt_of_lt_of_le (Classical.byContradiction fun h ↦ by simp [h] at this) hn
    · intro k hk hi' hd
      rw [hwv k hk] at hi' hd
      by_cases hinc : (P.sh k).inc ((P.sh k).v (R.byte (S.view A i)))
      · have hg := hhs.2.2.2.2.2.2.2.2.2.2 k hk hinc hi' hd
        obtain ⟨x, hx⟩ := hC.sh.gne k hk
        exact ⟨i, hi, t', ht', hst ▸ hnone k hk x hx (hg x hx), fun x hx ↦ by rw [upd_same]; exact hg x hx⟩
      · have hnd : ¬ (P.sh k).done ((P.sh k).v (R.byte (S.view A i))) := fun h ↦
          hd ((hhs.2.2.2.2.2.2.2.1 k hk).keep (hC.sh.done k hk) h)
        rw [hh.wv_view hL hC.sh hi hk] at hinc hnd
        obtain ⟨j, hj, tj, htj, hn, hg⟩ := hh.run.rn k hk hinc hnd
        by_cases hji : j = i
        · subst hji
          have hg' : ∀ x, (P.sh k).g x → H' x := fun x hx ↦ Classical.byContradiction fun h ↦
            hd (hhs.2.2.2.2.2.2.2.2.2.1 k hk x hx (hg x hx) h)
          obtain ⟨x, hx⟩ := hC.sh.gne k hk
          exact ⟨j, hj, t', ht', hst ▸ hnone k hk x hx (hg' x hx), fun x hx ↦ by rw [upd_same]; exact hg' x hx⟩
        · obtain ⟨⟨t'', h1, h2, -⟩, -⟩ := step_other hs hji htj
          exact ⟨j, hj, t'', h1, h2 ▸ hn, fun x hx ↦ by rw [upd_ne Hb H' hji]; exact hg x hx⟩
  obtain ⟨hh', hnm, hshm, hshi⟩ := held_claim hh hL hC.sh hcls hi hsd hhs hgv' hrn
    fun j hj ↦ let ⟨_, h⟩ := thr_some (s := ms j) (by rw [hthr j]; simp [hj]); tbOf_eq htb h
  have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])
  obtain ⟨hpr', hpv, hti, hag⟩ := priv_sd (Hb := Hb) hL hpr hi hex htb hsd hlj
    (fun e he x hn tb' hne ↦ hwp e he x hn tb' (htS ▸ hne)) (htS ▸ htdp)
    (fun e he hn x hne ↦ (hnow e he hn x hne).2 _) hnm hli
    (htS ▸ hcls.smAg (hpr.sm i hi t ht) hmv fun hn ↦ hC.th _ _ _ _ _ _ _ hprog' (hln.resolve_left hn))
  replace hpv := hpv.withSh fun j hj _ ↦ hh.shr_view hL hC.sh hh' hshm hj
  refine ⟨upd Hb i H', fl ∨ C.nul t.st l, ls, upd ms i l, ps, jc, ⟨fun j ↦ ?_,
    fun j hj ↦ by rw [hsd.1 j (by omega)]; exact hbT j hj, hph, fun j hj hnc ↦ ?_,
    .inr (pub_claim hL hC hok hP hi hsd hpv ⟨htS, hti.trans htS, by rw [← htS]; exact hag⟩
      (fun e he hn x hx hne ↦ (hnow e he hn x hne).1 hx) hp ⟨t', ht', hst⟩ .inl hprog' hhs.2.2.2.2.2.1 htd hwr
      hshi), ?_,
    hpr', hh'⟩, id, fun j hj ↦ ⟨rfl, rfl, upd_ne Hb H' hj⟩, hshm⟩
  · by_cases hji : j = i
    · subst hji; rw [hli]; simp [hi]
    · rw [hlj j hji, hthr j, upd_ne ms l hji]
  · by_cases hji : j = i
    · subst hji; exact absurd hp (hnc c)
    · rw [upd_ne ms l hji]; exact hms j hj hnc
  · intro j t'' h1 hj ht'' hf e he
    by_cases hji : j = i
    · subst hji; rw [hp] at hf; cases hf
    · obtain ⟨tj, htj⟩ := hex j hj
      rw [tb_eq htb htj ht'']
      rw [hsd.1 j hji] at he
      exact hown j tj h1 hj htj hf e he

/-- **A claimer back in `drain` settles** (`pub_settle`): the invariant's witnesses with its phase `take` and its
state as its protocol state. -/
theorem inv_settle (hC : Claims A R C P V Prog Post Lc Lo) {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i)
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) (hown : OwnBuf R C P S ps) {i c : Nat} (hi : i < P.T)
    (hp : ps i = .claim c) (htk : C.ph (ms i) = some .take) :
    (∀ j < P.T, C.ph (upd ls i (ms i) j) = some (upd ps i .take j).pre ∧
      C.wk (upd ls i (ms i) j) = decide (j ≠ 0)) ∧
    (∀ j < P.T, (∀ c, upd ps i .take j ≠ .claim c) → ms j = upd ls i (ms i) j) ∧
    Pub A R C P V Prog Post Hb fl S (upd ps i .take) (upd ls i (ms i)) jc ∧ OwnBuf R C P S (upd ps i .take) := by
  have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
  obtain ⟨⟨t, ht, hprog⟩, -⟩ := pub_claimR hP hi hp hc
  have hst : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  rw [hst] at hprog
  obtain ⟨hk, hpost⟩ := hC.done c _ _ _ _ _ _ hprog htk
  refine ⟨fun j hj ↦ ?_, fun j hj hnc ↦ ?_, pub_settle hC hP hi hp hk hpost, ?_⟩
  · by_cases hji : j = i
    · subst hji; rw [upd_same, upd_same]; exact ⟨htk, by rw [hk.2]; exact (hph j hj).2⟩
    · rw [upd_ne ls _ hji, upd_ne ps _ hji]; exact hph j hj
  · by_cases hji : j = i
    · subst hji; simp
    · rw [upd_ne ls _ hji]; exact hms j hj (by rwa [upd_ne ps _ hji] at hnc)
  · intro j t' h1 hj ht' hf
    by_cases hji : j = i
    · subst hji; rw [upd_same] at hf; cases hf
    · rw [upd_ne ps _ hji] at hf; exact hown j t' h1 hj ht' hf

/-- **Every flush keeps the pool's invariant, with its witnesses.** -/
theorem inv_flush_w (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    {S S' : Sys L M B G} {i : Nat} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hI : InvW A R C P V Prog Post Hb fl Lo S ls ms ps jc) (hf : Flush A i S S') :
    InvW A R C P V Prog Post Hb fl Lo S' ls ms ps jc ∧ ShR R P S.mem S'.mem := by
  obtain ⟨hthr, hbT, hph, hms, hbody, hown, hpr, hh⟩ := hI
  obtain ⟨hthr', -, hbj, -⟩ := flush_shape hf
  have hi : i < P.T := Classical.byContradiction fun h ↦ by
    have hb := hbT i (by omega)
    cases hf with
    | head hne => exact hne hb
    | pass k _ hk => rw [hb] at hk; cases hk
  obtain ⟨hpr', hpvf⟩ := priv_flush hL hpr hi hf
  obtain ⟨hh', hvh, hshm⟩ := held_flush hh hL hC.sh hcls hC.word hi hf
  refine ⟨?_, hshm⟩
  refine ⟨fun j ↦ by rw [hthr']; exact hthr j, fun j hj ↦ by rw [hbj j (by omega)]; exact hbT j hj,
    hph, hms, ?_, fun j t h1 hj ht hfr e he ↦ hown j t h1 hj (by rw [← hthr']; exact ht) hfr e (flush_sub hf j e he),
    hpr', hh'⟩
  rcases hbody with ⟨hpre, hz⟩ | hP
  · rcases pre_flush (Prog := Prog) (Post := Post) (Hb := Hb) (fl := fl) hL hok hpre hi hf with h | h
    · exact .inl ⟨h, hz⟩
    · exact .inr (by rw [show jc = fun _ ↦ 0 from funext hz]; exact h)
  · exact .inr (pub_flush hL hC hok hP hi hf hpvf hvh fun k hk ↦ hh.shr_view hL hC.sh hh' hshm hk)

/-- **Every flush, and every step but thread 0's from `out`, keeps the pool's invariant**, with every other thread's
phase, protocol state and held bytes as they were (a thread that does not move keeps its ghost claim), the flag set
only by a refused move (`NulMove`). -/
theorem inv_move_w (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) {S S' : Sys L M B G} {i : Nat} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hI : InvW A R C P V Prog Post Hb fl Lo S ls ms ps jc) (hlc : Lc S.lib)
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    InvK A R C P V Prog Hb fl Lo Post S.mem (NulMove C S S' i) S' i ls ps := by
  rcases h with hf | ⟨hs, hno⟩
  · obtain ⟨hI', hsh⟩ := inv_flush_w hL hC hok hcls hI hf
    exact ⟨Hb, fl, ls, ms, ps, jc, hI', .inl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, hsh⟩
  obtain ⟨hthr, hbT, hph, hms, hbody, hown, hpr, hh⟩ := hI
  · obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])
    have hrun := run_step hex hh.run.wt hs
    -- a claimer back in `drain` settles first
    obtain ⟨ls₁, ps₁, hph, hms, hbody, hown, hset, hsame⟩ : ∃ (ls' : Nat → L) (ps' : Nat → Ph),
        (∀ i < P.T, C.ph (ls' i) = some (ps' i).pre ∧ C.wk (ls' i) = decide (i ≠ 0)) ∧
        (∀ i < P.T, (∀ c, ps' i ≠ .claim c) → ms i = ls' i) ∧
        ((Pre A R C P V S ps' ls' ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps' ls' jc) ∧
        OwnBuf R C P S ps' ∧ (∀ c, ps' i = .claim c → C.ph t.st ≠ some .take) ∧
        ∀ j, j ≠ i → ps' j = ps j ∧ ls' j = ls j := by
      by_cases hset : ∃ c, ps i = .claim c ∧ C.ph t.st = some .take
      · obtain ⟨c, hp, htk⟩ := hset
        have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
        obtain ⟨h1, h2, h3, h4⟩ := inv_settle hC hthr hph hms hP hown hi hp (hti ▸ htk)
        exact ⟨_, _, h1, h2, .inr h3, h4, (fun c' h ↦ by rw [upd_same] at h; cases h),
          fun j hj ↦ ⟨upd_ne ps _ hj, upd_ne ls _ hj⟩⟩
      · exact ⟨ls, ps, hph, hms, hbody, hown, fun c hp htk ↦ hset ⟨c, hp, htk⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    -- the move's witnesses, the others' as after the settling
    have hback : InvK A R C P V Prog Hb fl Lo Post S.mem (NulMove C S S' i) S' i ls₁ ps₁ →
        InvK A R C P V Prog Hb fl Lo Post S.mem (NulMove C S S' i) S' i ls ps :=
      fun ⟨hb, f, a, b, c, d, hw, hf, hk, hsh⟩ ↦ ⟨hb, f, a, b, c, d, hw, hf, fun j hj ↦
        ⟨(hk j hj).1.trans (hsame j hj).1, (hk j hj).2.1.trans (hsame j hj).2, (hk j hj).2.2⟩, hsh⟩
    -- a claim's step refuses only as `NulMove` says
    have hnul : ∀ l, (S'.thr i).map Thr.st = some l → C.nul t.st l → NulMove C S S' i := fun l hli hn ↦ by
      obtain ⟨t', ht'⟩ := thr_some hli
      rw [ht'] at hli
      exact ⟨t, t', ht, ht', by rw [Option.some.inj hli]; exact hn⟩
    have hmvs := thr_moves hC hcls hthr hph hms hbody hlc hi ht
    have hsp : ∀ t', S.thr i = some t' → ∀ g l m o, ¬ A.spawn t'.tb S.lib (t'.st, S.mem) g (l, m) o :=
      fun t' ht' ↦ by rw [ht] at ht'; cases ht'; exact hmvs.2 _
    rcases step_shape_lib hs ht with ⟨hm, hb, hth, hlb⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, hlj, hlb, hgv⟩ |
        ⟨g, l, es, hb0, hmv, hm, hb, hbj, hli, hlj, hlb, h3⟩ | ⟨g, l, m, o, hsp⟩
    · have htj : ∀ j, tbOf S' j = tbOf S j := fun j ↦ by
        cases hj : S.thr j with
        | some tj => exact tbOf_eq (fun _ _ ↦ step_tb hs) hj
        | none =>
          have := hth j
          rw [hj] at this
          cases hj' : S'.thr j with
          | some _ => rw [hj'] at this; cases this
          | none => simp [tbOf, hj, hj']
      have hfr : ∀ x, Free R P Hb Lo S x → Free R P Hb Lo S' x := fun x h ↦ by
        unfold Free; rw [hlb, hb]; exact h
      -- a sleep or a wake for no reason: memory and the threads' states stay
      have hrn : RunOk A R C P Hb S' := by
        refine ⟨hrun, pend_step hh.run.sl hs hsp ?_ ?_, fun k hk hi' hd ↦ ?_⟩
        · intro j tj a v _ _ _ _ _ hv hv'; rw [hm] at hv'; exact absurd hv hv'
        · intro t0 a ht0 hpw
          obtain ⟨t'', h1, h2⟩ := thr_st (hth i) ht0
          exact .inl ⟨t'', h1, h2 ▸ hpw⟩
        · rw [hm] at hi' hd
          obtain ⟨j, hj, tj, htj, hn, hg⟩ := hh.run.rn k hk hi' hd
          obtain ⟨t'', h1, h2⟩ := thr_st (hth j) htj
          exact ⟨j, hj, t'', h1, h2 ▸ hn, hg⟩
      have hrq : RqOk R C P Lo S' := hh.rq_keep hcls (fun x _ ↦ by rw [hm]) (fun x _ j _ e he _ ↦ by rwa [hb] at he)
        (fun x _ hl ↦ by rwa [hlb] at hl) fun j _ ↦ htj j
      have hh' : HeldOk A R C P Hb Lo S' :=
        ⟨hh.apart, hh.off, fun j hj x hx ↦ by rw [hlb]; exact hh.lib j hj x hx,
          fun j hj e he ↦ by rw [hb] at he; exact hh.buf j hj e he,
          fun j hj g' hg' ↦ by rw [hlb]; rw [hb] at hg'; exact hh.td j hj g' hg', hrn,
          fun x hx ↦ hfr x (hh.sw x hx), fun k hk h x hx ↦ by rw [wv, hm] at h; exact hfr x (hh.inc k hk h x hx),
          fun k hk h x hx ↦ by
            rw [wv, hm] at h; rw [hm] at hx
            obtain ⟨h1, h2⟩ := hh.done k hk h x hx; exact ⟨hfr x h1, h2⟩,
          fun x hx ↦ ⟨hfr x (hh.ro x hx).1, by rw [hm]; exact (hh.ro x hx).2⟩, hrq.1, hrq.2⟩
      refine hback ⟨Hb, fl, ls₁, ms, ps₁, jc, ⟨fun j ↦ by rw [hth]; exact hthr j, fun j hj ↦ by rw [hb]; exact hbT j hj,
        hph, hms, body_same hm hb htj hth hbody, ⟨fun j t' h1 hj ht' hfr e he ↦ ?_,
          priv_same hm hb htj hth hpr, hh'⟩⟩,
        .inl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, by rw [hm]; exact fun k _ ↦ ⟨.refl _, fun _ _ _ ↦ rfl⟩⟩
      obtain ⟨t0, ht0⟩ := thr_some (by rw [← hth j, ht']; rfl)
      rw [tb_eq (fun _ _ ↦ step_tb hs) ht0 ht']
      rw [hb] at he
      exact hown j t0 h1 hj ht0 hfr e he
    rotate_right
    · exact absurd hsp (hmvs.2 _ _ _ _ _)
    all_goals subst hlb
    all_goals refine hback ?_
    all_goals by_cases hcl : ∃ c, ps₁ i = .claim c
    · obtain ⟨c, hp⟩ := hcl
      have hP : Pub A R C P V Prog Post Hb fl S ps₁ ls₁ jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
      exact invK_mono (hnul _ hli) (inv_cstep hL hC hok hcls hthr hbT hph hms hP hown hpr hh hi hp ht (hset c hp)
        ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hlc hli hlj (fun _ _ ↦ step_tb hs) (fun _ _ _ ↦ hgv) hrun hs)
    · have hnc : ∀ c, ps₁ i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
      have hls : t.st = ls₁ i := hti.trans (hms i hi hnc)
      have hph' : C.ph t.st = some (ps₁ i) := by rw [hls, (hph i hi).1, Ph.pre_of hnc]
      have hno' : ps₁ i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
      rw [hls] at hd hmv hm hb
      exact inv_sd hL hC hok hcls hHC hthr hbT hph hms hbody hown hpr hh hi hnc hno' ht ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv
        hlc hli hlj (fun _ _ ↦ step_tb hs) hrun hs (hmvs.2 _) hls
    · obtain ⟨c, hp⟩ := hcl
      have hP : Pub A R C P V Prog Post Hb fl S ps₁ ls₁ jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
      have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [← hv] at hmv
      exact invK_mono (hnul _ hli) (inv_cstep hL hC hok hcls hthr hbT hph hms hP hown hpr hh hi hp ht (hset c hp)
        ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hlc hli hlj (fun _ _ ↦ step_tb hs)
        (fun hr hd hw ↦ by
          rcases h3 with h | h | h
          · exact absurd h hd
          · exact absurd hw h
          · rw [hr] at h; cases h) hrun hs)
    · have hnc : ∀ c, ps₁ i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
      have hls : t.st = ls₁ i := hti.trans (hms i hi hnc)
      have hph' : C.ph t.st = some (ps₁ i) := by rw [hls, (hph i hi).1, Ph.pre_of hnc]
      have hno' : ps₁ i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
      have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [hls, ← hv] at hmv
      exact inv_sd hL hC hok hcls hHC hthr hbT hph hms hbody hown hpr hh hi hnc hno' ht ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv
        hlc hli hlj (fun _ _ ↦ step_tb hs) hrun hs (hmvs.2 _) hls

/-- **Every flush, and every step but thread 0's from `out`, keeps the pool's invariant.** -/
theorem inv_move (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) {S S' : Sys L M B G} {i : Nat} (hI : Inv A R C P V Prog Post Lo S) (hlc : Lc S.lib)
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    Inv A R C P V Prog Post Lo S' :=
  let ⟨_, _, _, _, _, _, hw⟩ := hI
  let ⟨a, f, b, c, d, e, hw', _⟩ := inv_move_w hL hC hok hcls hHC hw hlc h
  ⟨a, f, b, c, d, e, hw'⟩

/-- **Every move from a state of the invariant keeps the library's state in `Lc`** (`thr_moves`). -/
theorem lc_move (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw) {S S' : Sys L M B G} {i : Nat}
    (hI : Inv A R C P V Prog Post Lo S) (hlc : Lc S.lib) (h : Step A i S S' ∨ Flush A i S S') : Lc S'.lib := by
  rcases h with hs | hf
  · obtain ⟨_, _, ls, ms, ps, jc, hthr, -, hph, hms, hbody, -⟩ := hI
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    obtain ⟨hk, hsp⟩ := thr_moves hC hcls hthr hph hms hbody hlc hi ht
    have hv : S.buf i = [] → S.mem = S.view A i := fun hb ↦ by simp [Sys.view, hb, Arch.view]
    cases hs with
    | exec ht' _ _ _ _ _ hmv _ => rw [ht] at ht'; cases ht'; exact hk _ _ _ hmv
    | execD ht' _ _ _ hb _ hmv _ => rw [ht] at ht'; cases ht'; rw [hv hb] at hmv; exact hk _ _ _ hmv
    | sleep => exact hlc
    | wake W R ht' _ hb _ hmv _ _ _ _ => rw [ht] at ht'; cases ht'; rw [hv hb] at hmv; exact hk _ _ _ hmv
    | spurious => exact hlc
    | resume ht' _ hb hmv _ => rw [ht] at ht'; cases ht'; rw [hv hb] at hmv; exact hk _ _ _ hmv
    | spawn j ht' _ _ _ hs' => rw [ht] at ht'; cases ht'; exact absurd hs' (hsp _ _ _ _ _)
  · rw [(flush_shape hf).2.1]; exact hlc

/-- **Another thread's move gives back to the library no byte that thread `k` holds** (the form AltLib2 carries):
at a phase by `HeldCls.lo`; in a claim by `HStep` (the library takes back only the claimer's bytes, apart from `k`'s);
a mode change or a flush leaves the library's state. -/
theorem others_free_apart (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) {S S' : Sys L M B G} {i k : Nat} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hI : InvW A R C P V Prog Post Hb fl Lo S ls ms ps jc) (hlc : Lc S.lib) (hk : k < P.T) (hik : i ≠ k)
    (h : Step A i S S' ∨ Flush A i S S') : ∀ x, Hb k x → Lo S'.lib x → Lo S.lib x := by
  intro x hx hl
  rcases h with hs | hf
  · obtain ⟨hthr, -, hph, hms, hbody, -, hpr, hh⟩ := hI
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hsm := hpr.sm i hi t ht
    have hro := hh.ro_view hL hcls hi
    -- the move `Moves A t.tb S.lib (t.st, d) S'.lib (l, es)` of thread `i` from the view `d` it reads
    have hmv : ∀ d l es, Moves A t.tb S.lib (t.st, d) S'.lib (l, es) → d = S.view A i → Lo S.lib x := by
      intro d l es hmv hd
      subst hd
      rcases thr_cases hthr hph hms hbody hi ht with ⟨c, hp, hP, hprog⟩ | ⟨-, hp, -⟩
      · by_cases htk : C.ph t.st = some .take
        · exact hHC.lo _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv x hl
        · obtain ⟨-, -, -, hnext⟩ := hC.step c t.tb (ls i) S.lib t.st _ S'.lib l es _ _ hprog htk hmv hlc
          obtain ⟨H', -, hhs⟩ := hnext (hh.hok hi)
          exact (hhs.2.2.2.1 x hl).resolve_right fun h ↦ hh.apart i k hi hk hik x h hx
      · exact hHC.lo _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv x hl
    rcases step_shape_lib hs ht with ⟨-, -, -, hlb⟩ | ⟨g, l, es, -, hm, -, -, -, -, -, hlb, -⟩ |
        ⟨g, l, es, hb0, hm, -, -, -, -, -, hlb, -⟩ | ⟨g, l, m, o, hsp⟩
    · rw [hlb] at hl; exact hl
    · subst hlb; exact hmv _ _ _ hm rfl
    · subst hlb; exact hmv _ _ _ hm (by simp [Sys.view, hb0, Arch.view])
    · exact absurd hsp ((thr_moves hC hcls hthr hph hms hbody hlc hi ht).2 _ _ _ _ _)
  · rw [(flush_shape hf).2.1] at hl; exact hl

/-- **Another thread's move keeps every live block of which thread `k` holds the first byte live, with its size**
(`Bk`, the form AltLib3 carries): at a phase by `LiveCls.ph`; in a claim by `LiveCls.claim`, the block's first byte
being `k`'s and so not the claimer's (`HeldOk.apart`); a mode change or a flush leaves the library's state. -/
theorem others_keep_live {Bk : G → BitVec 64 → Nat → Prop} (hC : Claims A R C P V Prog Post Lc Lo)
    (hcls : Classified A R C P Lc Lw) (hLv : LiveCls A C Prog Lc Bk) {S S' : Sys L M B G} {i k : Nat} {ls ms : Nat → L}
    {ps : Nat → Ph} {jc : Nat → Nat} (hI : InvW A R C P V Prog Post Hb fl Lo S ls ms ps jc) (hlc : Lc S.lib)
    (hk : k < P.T) (hik : i ≠ k) (h : Step A i S S' ∨ Flush A i S S') :
    ∀ q n, Hb k q → Bk S.lib q n → Bk S'.lib q n := by
  intro q n hq hb
  rcases h with hs | hf
  · obtain ⟨hthr, -, hph, hms, hbody, -, -, hh⟩ := hI
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    -- the move `Moves A t.tb S.lib (t.st, d) S'.lib (l, es)` of thread `i` from the view `d` it reads
    have hmv : ∀ d l es, Moves A t.tb S.lib (t.st, d) S'.lib (l, es) → d = S.view A i → Bk S'.lib q n := by
      intro d l es hmv hd
      subst hd
      rcases thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | ⟨-, hp, -⟩
      · by_cases htk : C.ph t.st = some .take
        · exact hLv.ph _ _ _ _ _ _ _ _ htk hmv hlc q n hb
        · exact hLv.claim c t.tb (ls i) S.lib t.st _ S'.lib l es _ _ hprog htk hmv hlc q n hb
            fun h ↦ hh.apart i k hi hk hik q h hq
      · exact hLv.ph _ _ _ _ _ _ _ _ hp hmv hlc q n hb
    rcases step_shape_lib hs ht with ⟨-, -, -, hlb⟩ | ⟨g, l, es, -, hm, -, -, -, -, -, hlb, -⟩ |
        ⟨g, l, es, hb0, hm, -, -, -, -, -, hlb, -⟩ | ⟨g, l, m, o, hsp⟩
    · rw [hlb]; exact hb
    · subst hlb; exact hmv _ _ _ hm rfl
    · subst hlb; exact hmv _ _ _ hm (by simp [Sys.view, hb0, Arch.view])
    · exact absurd hsp ((thr_moves hC hcls hthr hph hms hbody hlc hi ht).2 _ _ _ _ _)
  · rw [(flush_shape hf).2.1]; exact hb

end ProverAsm.Threads.Inv.Gen
