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

/-- A moving step of thread `i`, at a phase but thread 0's `out`, keeps the invariant. -/
theorem inv_sd (hL : Laws A R) (hC : Claims A R C P V Prog Post) (hok : P.Ok) (hcls : Classified A R C P)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) {i : Nat}
    (hi : i < P.T) (hno : ps i ≠ .out) {tb : BitVec 64} {g : G} {l : L} {es : List B}
    (hsd : SD A S S' i (ls i) g es) (hmv : Moves A tb S.lib (ls i, S.view A i) g (l, es))
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) :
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
        · rw [upd_ne ls l hji, upd_ne ps p' hji]; exact hph j hj, hb⟩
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
  obtain ⟨ls, ps, jc, hthr, hbT, hph, hbody⟩ := hI
  rcases h with hf | ⟨hs, hno⟩
  · obtain ⟨hthr', -, hbj, -⟩ := flush_shape hf
    have hi : i < P.T := Classical.byContradiction fun h ↦ by
      have hb := hbT i (by omega)
      cases hf with
      | head hne => exact hne hb
      | pass k _ hk => rw [hb] at hk; cases hk
    refine ⟨ls, ps, jc, fun j ↦ by rw [hthr']; exact hthr j, fun j hj ↦ by rw [hbj j (by omega)]; exact hbT j hj,
      hph, ?_⟩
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
    · exact ⟨ls, ps, jc, fun j ↦ by rw [hth]; exact hthr j, fun j hj ↦ by rw [hb]; exact hbT j hj, hph,
        body_same hm hb hbody⟩
    all_goals first
      | exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hph']; simp)
      | skip
    all_goals have hno' : ps i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
    · rw [hti] at hd hmv hm hb
      exact inv_sd hL hC hok hcls hthr hbT hph hbody hi hno' ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hli hlj
    · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [hti, ← hv] at hmv
      exact inv_sd hL hC hok hcls hthr hbT hph hbody hi hno' ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hli hlj

end ProverAsm.Threads.Inv.Gen
