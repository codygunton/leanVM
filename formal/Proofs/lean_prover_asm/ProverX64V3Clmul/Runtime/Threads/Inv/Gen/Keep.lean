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
  {Prog : Nat → L → M → Prop} {Post : Nat → M → Prop}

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
    (hb : S'.buf = S.buf) (h : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) :
    (Pre A R C P V S' ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S' ps ls jc := by
  obtain ⟨m, t, b, g⟩ := S
  obtain ⟨m', t', b', g'⟩ := S'
  simp only at hm hb
  subst hm hb
  rcases h with ⟨hp, hz⟩ | hp
  · exact .inl ⟨{ hp with }, hz⟩
  · exact .inr { hp with }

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
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none)
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i)) (hown : OwnBuf R C P S ps) {i : Nat} (hno : ps i ≠ .out)
    {t : Thr L} (ht : S.thr i = some t) {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb g0 (ls i, S.view A i) g (l, es))
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) {p' : Ph} (hl : C.ph l = some p') :
    OwnBuf R C P S' (upd ps i p') := by
  intro j t' h1 hj ht' hf e he x hn
  obtain ⟨tj, htj⟩ := thr_some (s := ls j) (by rw [hthr j]; simp [hj])
  rw [tb_eq htb htj ht']
  by_cases hji : j = i
  · subst hji
    rw [upd_same] at hf
    rw [ht] at htj; cases htj
    have hev := hcls.ev _ _ _ _ _ _ _ _ (hph j hj) hmv
    rcases hsd.2 with ⟨hd, -, hb⟩ | ⟨-, -, hb⟩
    · rw [(held_flat hb).1] at he
      have hpf : (ps j).free := (ev_free hev hl hf hno).resolve_right fun h ↦ hd h.2
      rcases List.mem_append.mp he with he | he
      · exact hown j t h1 hj ht hpf e he x hn
      · exact hcls.own _ _ _ _ _ _ _ _ (hph j hj) hpf hd hmv e he x hn
    · rw [hb] at he; cases he
  · rw [upd_ne ps p' hji] at hf
    rw [hsd.1 j hji] at he
    exact hown j tj h1 hj htj hf e he x hn

/-- A moving step of thread `i`, at a phase but thread 0's `out`, keeps the invariant. -/
theorem inv_sd (hL : Laws A R) (hC : Claims A R C P V Prog Post) (hok : P.Ok) (hcls : Classified A R C P)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc)
    (hown : OwnBuf R C P S ps) {i : Nat} (hi : i < P.T) (hno : ps i ≠ .out) {t : Thr L} (ht : S.thr i = some t)
    {g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb S.lib (ls i, S.view A i) g (l, es))
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) :
    Inv A R C P V Prog Post S' := by
  have hwk : C.wk l = decide (i ≠ 0) := by
    rw [ev_wk (hcls.ev _ _ _ _ _ _ _ _ (hph i hi).1 hmv) hno]; exact (hph i hi).2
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
      own_sd hcls hthr (fun j hj ↦ (hph j hj).1) hown hno ht hsd hmv htb hl⟩
  rcases hbody with ⟨hpre, hz⟩ | hP
  · obtain ⟨p', hl, h | h⟩ := pre_move (Prog := Prog) (Post := Post) hL hok hcls hpre hi (hph i hi).1 hsd hmv
    · exact hfin p' jc hl (.inl ⟨h, hz⟩)
    · exact hfin p' _ hl (.inr h)
  · obtain ⟨p', jc', hl, h⟩ := pub_move hL hC hok hcls hP hi (hph i hi).1 (hph i hi).2 hsd hmv hno
    exact hfin p' jc' hl (.inr h)

/-- **Every flush, and every step but thread 0's from `out`, keeps the pool's invariant.** -/
theorem inv_move (hL : Laws A R) (hC : Claims A R C P V Prog Post) (hok : P.Ok) (hcls : Classified A R C P)
    {S S' : Sys L M B G} {i : Nat} (hI : Inv A R C P V Prog Post S)
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    Inv A R C P V Prog Post S' := by
  obtain ⟨ls, ps, jc, hthr, hbT, hph, hbody, hown⟩ := hI
  rcases h with hf | ⟨hs, hno⟩
  · obtain ⟨hthr', -, hbj, -⟩ := flush_shape hf
    have hi : i < P.T := Classical.byContradiction fun h ↦ by
      have hb := hbT i (by omega)
      cases hf with
      | head hne => exact hne hb
      | pass k _ hk => rw [hb] at hk; cases hk
    refine ⟨ls, ps, jc, fun j ↦ by rw [hthr']; exact hthr j, fun j hj ↦ by rw [hbj j (by omega)]; exact hbT j hj,
      hph, ?_, fun j t h1 hj ht hfr e he ↦ hown j t h1 hj (by rw [← hthr']; exact ht) hfr e (flush_sub hf j e he)⟩
    rcases hbody with ⟨hpre, hz⟩ | hP
    · rcases pre_flush (Prog := Prog) (Post := Post) hL hok hpre hi hf with h | h
      · exact .inl ⟨h, hz⟩
      · exact .inr (by rw [show jc = fun _ ↦ 0 from funext hz]; exact h)
    · exact .inr (pub_flush hL hC hok hP hi hf)
  · obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hph' := (hph i hi).1
    rw [← hti] at hph'
    rcases step_shape hs ht with ⟨hm, hb, hth⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, hlj⟩ |
        ⟨g, l, es, hb0, hmv, hm, hb, hbj, hli, hlj⟩ | ⟨g, l, m, o, hsp⟩
    · refine ⟨ls, ps, jc, fun j ↦ by rw [hth]; exact hthr j, fun j hj ↦ by rw [hb]; exact hbT j hj, hph,
        body_same hm hb hbody, fun j t' h1 hj ht' hfr e he ↦ ?_⟩
      obtain ⟨t0, ht0⟩ := thr_some (by rw [← hth j, ht']; rfl)
      rw [tb_eq (fun _ _ ↦ step_tb hs) ht0 ht']
      rw [hb] at he
      exact hown j t0 h1 hj ht0 hfr e he
    all_goals first
      | exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hph']; simp)
      | skip
    all_goals have hno' : ps i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
    · rw [hti] at hd hmv hm hb
      exact inv_sd hL hC hok hcls hthr hbT hph hbody hown hi hno' ht ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hli hlj
        fun _ _ ↦ step_tb hs
    · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [hti, ← hv] at hmv
      exact inv_sd hL hC hok hcls hthr hbT hph hbody hown hi hno' ht ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hli hlj
        fun _ _ ↦ step_tb hs

end ProverAsm.Threads.Inv.Gen
