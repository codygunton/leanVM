import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Flush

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
  {Prog : Nat → BitVec 64 → L → M → Prop} {Post : Nat → M → Prop} {Lc : G → Prop}

/-- Every move of a thread at a phase but `out` keeps its kind. -/
theorem ev_wk {p : Ph} {s : L} {m : M} {l : L} {es : List B} (h : Ev A R C P p s m l es) (hp : p ≠ .out) :
    C.wk l = C.wk s := by
  cases p with
  | start => exact h.1
  | idle => exact h.1
  | out => exact absurd rfl hp
  | _ => exact h.1.2

theorem step_thr {S S' : Sys L M B G} {i : Nat} (h : Step A i S S') : ∃ t, S.thr i = some t := by
  cases h <;> exact ⟨_, by assumption⟩

/-- `Pre` and `Pub` read memory and the buffers only (and the threads through `ls`). -/
theorem body_same {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat} (hm : S'.mem = S.mem)
    (hb : S'.buf = S.buf) (ht : ∀ j, tbOf S' j = tbOf S j)
    (h : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) :
    (Pre A R C P V S' ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S' ps ls jc := by
  have hcl := fun c (h : ClaimSt A R P V Prog Post S ps ls c) ↦ claimSt_congr hm hb ht h
  obtain ⟨m, t, b, g⟩ := S
  obtain ⟨m', t', b', g'⟩ := S'
  simp only at hm hb
  subst hm hb
  rcases h with ⟨hp, hz⟩ | hp
  · exact .inl ⟨{ hp with }, hz⟩
  · exact .inr { hp with claims := fun c hc ↦ hcl c (hp.claims c hc) }

/-- `Priv` reads the buffers and the threads' pointers only. -/
theorem priv_same {S S' : Sys L M B G} (hb : S'.buf = S.buf) (ht : ∀ j, tbOf S' j = tbOf S j)
    (h : Priv R C P S) : Priv R C P S' :=
  ⟨fun a b ha hb' hab ↦ by rw [ht, ht]; exact h.dtb a b ha hb' hab,
    fun k hk e he x hn j hj hjk ↦ by rw [ht]; rw [hb] at he; exact h.buf k hk e he x hn j hj hjk,
    fun k hk g hg ↦ by rw [ht]; rw [hb] at hg; exact h.td k hk g hg⟩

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

theorem thr_some {o : Option (Thr L)} {s : L} (h : o.map Thr.st = some s) : ∃ t, o = some t := by
  cases o with
  | none => cases h
  | some t => exact ⟨t, rfl⟩

/-- A flush adds no entry to any buffer. -/
theorem flush_sub {S S' : Sys L M B G} {i : Nat} (h : Flush A i S S') (j : Nat) :
    ∀ e ∈ (S'.buf j).flatten, e ∈ (S.buf j).flatten := by
  obtain ⟨-, -, hbj, hc | ⟨b, g1, e, g2, c, hb, hb', -, -⟩⟩ := flush_shape h
  all_goals by_cases hji : j = i
  all_goals first | (rw [hbj j hji]; exact fun _ h ↦ h) | subst hji
  · obtain ⟨c, hb, hb', -⟩ := hc
    rw [hb', hb]; exact fun _ h ↦ by simp [h]
  · rw [hb]
    rcases hb' with hb' | ⟨-, -, -, hb'⟩ <;> rw [hb'] <;> intro a ha <;> simp only [List.flatten_append,
      List.flatten_cons, List.mem_append, List.mem_cons] at ha ⊢
    · rcases ha with h | (h | h) | h
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inr h)))
      · exact .inr (.inr h)
    · exact .inr (.inr ha)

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
  | take => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf
  | got c =>
    obtain ⟨-, -, h | ⟨-, h⟩ | ⟨-, h⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h
    · cases hf
    · cases hf
    · split at hf <;> cases hf
  | claim c => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf
  | close => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf
  | wait j => obtain ⟨-, -, h | ⟨h, -⟩⟩ := h <;> rw [hl, Option.some.injEq] at h <;> subst h <;> cases hf

/-- **A moving step keeps each free worker's buffer on its own bytes**: the mover's new entries by `Classified.own`,
or none (a step on memory); a worker freed by its exit's locked step has an empty buffer. -/
theorem own_sd (hcls : Classified A R C P) {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph}
    (hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t) {i : Nat} (hph : C.ph (ls i) = some (ps i))
    (hown : OwnBuf R C P S ps) (hno : ps i ≠ .out)
    {t : Thr L} (ht : S.thr i = some t) {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb g0 (ls i, S.view A i) g (l, es))
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) {p' : Ph} (hl : C.ph l = some p') :
    OwnBuf R C P S' (upd ps i p') := by
  intro j t' h1 hj ht' hf e he x hn
  obtain ⟨tj, htj⟩ := hex j h1 hj
  rw [tb_eq htb htj ht']
  by_cases hji : j = i
  · subst hji
    rw [upd_same] at hf
    rw [ht] at htj; cases htj
    have hev := hcls.ev _ _ _ _ _ _ _ _ hph hmv
    rcases hsd.2 with ⟨hd, -, hb⟩ | ⟨-, -, hb⟩
    · rw [(held_flat hb).1] at he
      have hpf : (ps j).free := (ev_free hev hl hf hno).resolve_right fun h ↦ hd h.2
      rcases List.mem_append.mp he with he | he
      · exact hown j t h1 hj ht hpf e he x hn
      · exact hcls.own _ _ _ _ _ _ _ _ hph hpf hd hmv e he x hn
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
theorem priv_flush (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} (hpr : Priv R C P S) (hi : i < P.T)
    (hf : Flush A i S S') :
    Priv R C P S' ∧ ∀ k < P.T, tbOf S' k = tbOf S k ∧ Agree R (C.pv (tbOf S k)) (S'.view A k) (S.view A k) := by
  obtain ⟨hthr, -, hbj, -⟩ := flush_shape hf
  have htb : ∀ k, tbOf S' k = tbOf S k := fun k ↦ by simp [tbOf, hthr]
  obtain ⟨hsub, hc | ⟨Pe, e, Qe, hb, hb', hm, hd⟩⟩ := flush_flat hL hf (hpr.td i hi)
  all_goals refine ⟨⟨fun a b ha hb hab ↦ by rw [htb, htb]; exact hpr.dtb a b ha hb hab,
    fun k hk e' he' x hn j hj hjk ↦ by rw [htb]; exact hpr.buf k hk e' (flush_sub hf k e' he') x hn j hj hjk,
    fun k hk g' hg' ↦ ?_⟩, fun k hk ↦ ⟨htb k, fun x hx ↦ ?_⟩⟩
  rotate_left
  all_goals first
    | (rw [htb]
       by_cases hki : k = i
       · subst hki; obtain ⟨g, hg, hs⟩ := hsub g' hg'; exact td_sub (hpr.td k hk g hg) hs
       · rw [hbj k hki] at hg'; exact hpr.td k hk g' hg')
    | skip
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

/-- **A moving step of thread `i` keeps the private bytes**: every other thread's pointer and view of its own, and
thread `i`'s view of its own is the step's entries applied to the view it read. -/
theorem priv_sd (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B}
    (hpr : Priv R C P S) (hi : i < P.T) (hex : ∀ j < P.T, ∃ tj, S.thr j = some tj)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) (hsd : SD A S S' i s g es)
    (hwr : ∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ tbOf S i → ¬ C.pv tb' x) (htd : TD R (C.pv (tbOf S i)) es)
    (hnow : ∀ e ∈ es, A.now s g e = true → ∀ x, R.Names e x → ¬ C.pv (tbOf S i) x) :
    Priv R C P S' ∧ PvK A R C P S S' i ∧ tbOf S' i = tbOf S i ∧
      Agree R (C.pv (tbOf S i)) (S'.view A i) (A.view (S.view A i) es) := by
  have hT : ∀ j < P.T, tbOf S' j = tbOf S j := fun j hj ↦ let ⟨_, h⟩ := hex j hj; tbOf_eq htb h
  have hbi : ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ e ∈ es := fun e he ↦ by
    rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
    · rw [(held_flat hb).1] at he
      exact (List.mem_append.mp he).imp id held_mem
    · rw [hb'] at he; cases he
  refine ⟨⟨fun a b ha hb hab ↦ by rw [hT a ha, hT b hb]; exact hpr.dtb a b ha hb hab,
    fun k hk e he x hn j hj hjk ↦ ?_, fun k hk g' hg' ↦ ?_⟩,
    fun j hj hji ↦ ⟨hT j hj, fun x hx ↦ sd_other hL (fun e he hn ↦ hwr e he x hn _
      (hpr.dtb j i hj hi hji) hx) hsd hji⟩, hT i hi, fun x hx ↦ ?_⟩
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
  · rw [sd_viewX hL (fun e he hn hne ↦ hnow e he hn x hne hx) hsd, byte_view hL]

/-- A moving step of thread `i`, at a phase but thread 0's `out`, keeps the invariant. -/
theorem inv_sd (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc) (hok : P.Ok) (hcls : Classified A R C P)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc)
    (hown : OwnBuf R C P S ps) (hpr : Priv R C P S) {i : Nat} (hi : i < P.T) (hno : ps i ≠ .out) {t : Thr L}
    (ht : S.thr i = some t) {g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb S.lib (ls i, S.view A i) g (l, es)) (hlc : Lc S.lib)
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) :
    Inv A R C P V Prog Post S' := by
  have hwk : C.wk l = decide (i ≠ 0) := by
    rw [ev_wk (hcls.ev _ _ _ _ _ _ _ _ (hph i hi).1 hmv) hno]; exact (hph i hi).2
  have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ls j) (by rw [hthr j]; simp [hj])
  have htS : tbOf S i = t.tb := tbOf_some ht
  obtain ⟨hpr', hpv, hti, hag⟩ := priv_sd (s := ls i) hL hpr hi hex htb hsd
    (fun e he x hn tb' hne ↦ hcls.wr _ _ _ _ _ _ _ _ (hph i hi).1 hmv e he x hn tb' (htS ▸ hne))
    (htS ▸ hcls.td _ _ _ _ _ _ _ _ (hph i hi).1 hmv)
    (fun e _ hn x hne ↦ hcls.nowPv (ls i) g e x _ (by rw [(hph i hi).1]; simp) hn hne)
  have hfin : ∀ p' jc', C.ph l = some p' →
      ((Pre A R C P V S' (upd ps i p') (upd ls i l) ∧ ∀ i, jc' i = 0) ∨
        Pub A R C P V Prog Post S' (upd ps i p') (upd ls i l) jc') → Inv A R C P V Prog Post S' :=
    fun p' jc' hl hb ↦ ⟨upd ls i l, upd ps i p', jc', fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [hli]; simp [hi]
      · rw [hlj j hji, hthr j, upd_ne ls l hji], fun j hj ↦ by rw [hsd.1 j (by omega)]; exact hbT j hj,
      fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp [hl, hwk]
        · rw [upd_ne ls l hji, upd_ne ps p' hji]; exact hph j hj, hb,
      own_sd hcls (fun j _ hj ↦ thr_some (s := ls j) (by rw [hthr j]; simp [hj])) (hph i hi).1 hown hno ht hsd hmv
        htb hl, hpr'⟩
  rcases hbody with ⟨hpre, hz⟩ | hP
  · obtain ⟨p', hl, h | h⟩ := pre_move (Prog := Prog) (Post := Post) hL hok hcls hpre hi (hph i hi).1 hsd hmv
    · exact hfin p' jc hl (.inl ⟨h, hz⟩)
    · exact hfin p' _ hl (.inr h)
  · obtain ⟨p', jc', hl, h⟩ := pub_move hL hC hok hcls hP hi (hph i hi).1 (hph i hi).2 hsd hmv hlc hno hpv
      ⟨htS, hti.trans htS, by rw [← htS]; exact hag⟩
    exact hfin p' jc' hl (.inr h)

/-- **Every flush, and every step but thread 0's from `out`, keeps the pool's invariant.** -/
theorem inv_move (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc) (hok : P.Ok) (hcls : Classified A R C P)
    {S S' : Sys L M B G} {i : Nat} (hI : Inv A R C P V Prog Post S) (hlc : Lc S.lib)
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    Inv A R C P V Prog Post S' := by
  obtain ⟨ls, ps, jc, hthr, hbT, hph, hbody, hown, hpr⟩ := hI
  rcases h with hf | ⟨hs, hno⟩
  · obtain ⟨hthr', -, hbj, -⟩ := flush_shape hf
    have hi : i < P.T := Classical.byContradiction fun h ↦ by
      have hb := hbT i (by omega)
      cases hf with
      | head hne => exact hne hb
      | pass k _ hk => rw [hb] at hk; cases hk
    obtain ⟨hpr', hpvf⟩ := priv_flush hL hpr hi hf
    refine ⟨ls, ps, jc, fun j ↦ by rw [hthr']; exact hthr j, fun j hj ↦ by rw [hbj j (by omega)]; exact hbT j hj,
      hph, ?_, fun j t h1 hj ht hfr e he ↦ hown j t h1 hj (by rw [← hthr']; exact ht) hfr e (flush_sub hf j e he),
      hpr'⟩
    rcases hbody with ⟨hpre, hz⟩ | hP
    · rcases pre_flush (Prog := Prog) (Post := Post) hL hok hpre hi hf with h | h
      · exact .inl ⟨h, hz⟩
      · exact .inr (by rw [show jc = fun _ ↦ 0 from funext hz]; exact h)
    · exact .inr (pub_flush hL hC hok hP hi hf hpvf)
  · obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hph' := (hph i hi).1
    rw [← hti] at hph'
    rcases step_shape hs ht with ⟨hm, hb, hth⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, hlj⟩ |
        ⟨g, l, es, hb0, hmv, hm, hb, hbj, hli, hlj⟩ | ⟨g, l, m, o, hsp⟩
    · have htj : ∀ j, tbOf S' j = tbOf S j := fun j ↦ by
        cases hj : S.thr j with
        | some tj => exact tbOf_eq (fun _ _ ↦ step_tb hs) hj
        | none =>
          have := hth j
          rw [hj] at this
          cases hj' : S'.thr j with
          | some _ => rw [hj'] at this; cases this
          | none => simp [tbOf, hj, hj']
      refine ⟨ls, ps, jc, fun j ↦ by rw [hth]; exact hthr j, fun j hj ↦ by rw [hb]; exact hbT j hj, hph,
        body_same hm hb htj hbody, ⟨fun j t' h1 hj ht' hfr e he ↦ ?_, priv_same hb htj hpr⟩⟩
      obtain ⟨t0, ht0⟩ := thr_some (by rw [← hth j, ht']; rfl)
      rw [tb_eq (fun _ _ ↦ step_tb hs) ht0 ht']
      rw [hb] at he
      exact hown j t0 h1 hj ht0 hfr e he
    all_goals first
      | exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hph']; simp)
      | skip
    all_goals have hno' : ps i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
    · rw [hti] at hd hmv hm hb
      exact inv_sd hL hC hok hcls hthr hbT hph hbody hown hpr hi hno' ht ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hlc hli hlj
        fun _ _ ↦ step_tb hs
    · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [hti, ← hv] at hmv
      exact inv_sd hL hC hok hcls hthr hbT hph hbody hown hpr hi hno' ht ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hlc hli hlj
        fun _ _ ↦ step_tb hs

/-- **Every move from a state of the invariant keeps the library's state in `Lc`** (`Claims.keep`): a thread there is
at a phase, and none at a phase spawns. -/
theorem lc_move (hC : Claims A R C P V Prog Post Lc) (hcls : Classified A R C P) {S S' : Sys L M B G} {i : Nat}
    (hI : Inv A R C P V Prog Post S) (hlc : Lc S.lib) (h : Step A i S S' ∨ Flush A i S S') : Lc S'.lib := by
  rcases h with hs | hf
  · obtain ⟨ls, ps, jc, hthr, -, hph, -⟩ := hI
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hp : C.ph t.st = some (ps i) := by rw [hti]; exact (hph i hi).1
    cases hs with
    | exec ht' _ _ _ _ _ hmv _ => rw [ht] at ht'; cases ht'; exact hC.keep _ _ _ _ _ _ _ _ hp hmv hlc
    | execD ht' _ _ _ _ _ hmv _ => rw [ht] at ht'; cases ht'; exact hC.keep _ _ _ _ _ _ _ _ hp hmv hlc
    | sleep => exact hlc
    | wake W R ht' _ _ _ hmv _ _ _ _ => rw [ht] at ht'; cases ht'; exact hC.keep _ _ _ _ _ _ _ _ hp hmv hlc
    | spurious => exact hlc
    | resume ht' _ _ hmv _ => rw [ht] at ht'; cases ht'; exact hC.keep _ _ _ _ _ _ _ _ hp hmv hlc
    | spawn j ht' _ _ _ hsp => rw [ht] at ht'; cases ht'; exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)
  · rw [(flush_shape hf).2.1]; exact hlc

end ProverAsm.Threads.Inv.Gen
