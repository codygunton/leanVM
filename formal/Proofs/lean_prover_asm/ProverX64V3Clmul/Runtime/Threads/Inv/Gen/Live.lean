import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Win

/-!
# WINDOW's `live`, the general half: a fair run moves every thread that can

- `fair_steps`: in a fair run, a thread that stays running and can step whenever its buffer is empty steps again
  (`Run.Fair`'s two assumptions: its buffer drains, `drains`; then it is enabled, and `threads` moves it);
- `Modes`: a thread at a phase that is no free worker's runs (only a free worker sleeps in a futex wait), kept by
  every step of a thread at a phase and by every flush.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site}

/-! ## A fair run moves a running thread -/

/-- A buffer's size: its groups and its entries. -/
def bsz (b : List (List B)) : Nat := b.length + b.flatten.length

theorem pop_lt {S : Sys L M B G} {i : Nat} (h : S.buf i ≠ []) : bsz ((S.pop A i).buf i) < bsz (S.buf i) := by
  unfold Sys.pop
  split
  · contradiction
  · rename_i rest hb; simp [hb, bsz]
  · rename_i e rest hb; simp [hb, bsz]; omega
  · rename_i e g rest _ hb; simp [hb, bsz]

/-- A flush does not grow the buffer, and needs one that is not empty. -/
theorem flush_le {S S' : Sys L M B G} {i : Nat} (h : Flush A i S S') :
    bsz (S'.buf i) ≤ bsz (S.buf i) ∧ S.buf i ≠ [] := by
  obtain ⟨-, -, -, ⟨c, hb, hb', -⟩ | ⟨b, g1, e, g2, c, hb, hb' | ⟨rfl, rfl, rfl, hb'⟩, -, -⟩⟩ := flush_shape h
  all_goals rw [hb, hb']; simp [bsz]
  all_goals omega

/-- **A fair run moves a thread that stays running and can step whenever its buffer is empty**: from any moment
on, it steps again. -/
theorem fair_steps {r : Run A} (hf : r.Fair) {i n : Nat}
    (hrun : ∀ k, n ≤ k → ∃ t, (r.s k).thr i = some t ∧ t.mode = .run)
    (hen : ∀ k, n ≤ k → (r.s k).buf i = [] → ∃ S', Step A i (r.s k) S') :
    ∃ k, n ≤ k ∧ r.who k = i ∧ Step A i (r.s k) (r.s (k + 1)) := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ k, n ≤ k → ¬ (r.who k = i ∧ Step A i (r.s k) (r.s (k + 1))) := fun k hk h ↦ hno ⟨k, hk, h⟩
  -- at each moment the buffer does not grow, and an empty one stays empty
  have hone : ∀ k, n ≤ k → bsz ((r.s (k + 1)).buf i) ≤ bsz ((r.s k).buf i) ∧
      ((r.s k).buf i = [] → (r.s (k + 1)).buf i = []) := by
    intro k hk
    obtain ⟨t, ht, -⟩ := hrun k hk
    rcases r.next k with hs | hfl | ⟨-, -, he⟩
    · have hw : i ≠ r.who k := fun h ↦ hno' k hk ⟨h.symm, h ▸ hs⟩
      rw [(step_other hs hw ht).2]; exact ⟨Nat.le_refl _, id⟩
    · by_cases hw : r.who k = i
      · rw [hw] at hfl
        exact ⟨(flush_le hfl).1, fun h0 ↦ absurd h0 (flush_le hfl).2⟩
      · rw [(flush_shape hfl).2.2.1 i fun h ↦ hw h.symm]; exact ⟨Nat.le_refl _, id⟩
    · rw [he]; exact ⟨Nat.le_refl _, id⟩
  have hmono : ∀ k, n ≤ k → ∀ m, bsz ((r.s (k + m)).buf i) ≤ bsz ((r.s k).buf i) := by
    intro k hk m
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => exact Nat.le_trans (hone (k + m) (by omega)).1 ih
  have hstay : ∀ k, n ≤ k → (r.s k).buf i = [] → ∀ m, (r.s (k + m)).buf i = [] := by
    intro k hk h0 m
    induction m with
    | zero => exact h0
    | succ m ih => exact (hone (k + m) (by omega)).2 ih
  -- the buffer empties: each drain of it shrinks it
  have hemp : ∀ s k, n ≤ k → bsz ((r.s k).buf i) ≤ s → ∃ K, k ≤ K ∧ (r.s K).buf i = [] := by
    intro s
    induction s with
    | zero =>
      intro k _ hs
      refine ⟨k, Nat.le_refl _, ?_⟩
      cases h : (r.s k).buf i with
      | nil => rfl
      | cons _ _ => rw [h] at hs; simp [bsz] at hs
    | succ s ih =>
      intro k hk hs
      by_cases h0 : (r.s k).buf i = []
      · exact ⟨k, Nat.le_refl _, h0⟩
      · obtain ⟨k', hk', hne, hpop⟩ := hf.drains i k h0
        have hlt : bsz ((r.s (k' + 1)).buf i) < bsz ((r.s k').buf i) := by rw [hpop]; exact pop_lt hne
        have hle := hmono k hk (k' - k)
        rw [show k + (k' - k) = k' by omega] at hle
        obtain ⟨K, hK, hK0⟩ := ih (k' + 1) (by omega) (by omega)
        exact ⟨K, by omega, hK0⟩
  obtain ⟨K, hK, hK0⟩ := hemp _ n (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨k, hk, hstep | hdis⟩ := hf.threads i K
  · exact hno' k (by omega) hstep
  · apply hdis
    obtain ⟨t, ht, hr⟩ := hrun k (by omega)
    have hb : (r.s k).buf i = [] := by
      have := hstay K (by omega) hK0 (k - K)
      rwa [show K + (k - K) = k by omega] at this
    exact ⟨t, ht, fun a ha ↦ (by rw [hr] at ha; cases ha), hen k (by omega) hb⟩

/-! ## Only a free worker sleeps -/

/-- **Only a free worker does not run**: a thread that is not running stands at a free worker's phase (a thread at
no phase, in a claim, runs). -/
def Modes (C : Cls L) (S : Sys L M B G) : Prop :=
  ∀ i t, S.thr i = some t → t.mode ≠ .run → ∃ p, C.ph t.st = some p ∧ p.free

theorem Modes.run {S : Sys L M B G} (hm : Modes C S) {i : Nat} {t : Thr L} (ht : S.thr i = some t)
    (hnf : ∀ p, C.ph t.st = some p → ¬ p.free) : t.mode = .run :=
  Classical.byContradiction fun hr ↦ let ⟨p, hp, hf⟩ := hm i t ht hr; hnf p hp hf

/-- **A step keeps `Modes`**, when only a free worker's state waits on a futex and the stepping thread waits only at
a phase and spawns nothing: a sleeper is a free worker, so what wakes it is one too. -/
theorem modes_step (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) {S S' : Sys L M B G} {i : Nat}
    (hm : Modes C S) (h : Step A i S S') (hw : ∀ t, S.thr i = some t → A.wait t.st ≠ none → C.ph t.st ≠ none)
    (hsp : ∀ t, S.thr i = some t → ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) : Modes C S' := by
  intro j t' ht' hnr
  cases h with
  | exec _ hr =>
    simp only [Sys.set] at ht'; split at ht'
    · cases ht'; exact absurd hr hnr
    · exact hm j t' ht' hnr
  | execD _ hr =>
    simp only [Sys.set] at ht'; split at ht'
    · cases ht'; exact absurd hr hnr
    · exact hm j t' ht' hnr
  | sleep hti _ _ hwt =>
    simp only [Sys.set] at ht'; split at ht'
    · cases ht'
      have hn := hw _ hti (by rw [hwt]; simp)
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
      exact ⟨p, hp, hsl _ _ hp (by rw [hwt]; simp)⟩
    · exact hm j t' ht' hnr
  | wake W R _ hr _ _ _ _ hW =>
    simp only at ht'
    split at ht'
    · cases ht'; exact absurd hr hnr
    · split at ht'
      next hWj =>
        obtain ⟨t0, h0, hs⟩ := hW j hWj
        rw [h0, Option.map_some, Option.some.injEq] at ht'; subst ht'
        exact hm j t0 h0 (by rw [hs]; simp)
      · split at ht'
        · cases h0 : S.thr j with
          | none => rw [h0] at ht'; cases ht'
          | some t0 => rw [h0, Option.map_some, Option.some.injEq] at ht'; subst ht'; exact absurd rfl hnr
        · exact hm j t' ht' hnr
  | spurious hti ha =>
    simp only [Sys.set] at ht'; split at ht'
    · next hji =>
      cases ht'; subst hji
      obtain ⟨p, hp, hf⟩ := hm _ _ hti (by rw [ha]; simp)
      exact ⟨p, hp, hf⟩
    · exact hm j t' ht' hnr
  | resume =>
    simp only [Sys.set] at ht'; split at ht'
    · cases ht'; exact absurd rfl hnr
    · exact hm j t' ht' hnr
  | spawn k hti _ _ _ hs => exact absurd hs (hsp _ hti _ _ _ _)

theorem modes_flush {S S' : Sys L M B G} {i : Nat} (hm : Modes C S) (h : Flush A i S S') : Modes C S' := by
  intro j t ht
  rw [(flush_shape h).1] at ht
  exact hm j t ht

/-! ## After the publication the counter does not fall -/

section
variable {V : M} {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop}

/-- A step whose entries name no byte of `X` keeps memory on `X`. -/
theorem sd_off (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B} {X : BitVec 64 → Prop}
    (hsd : SD A S S' i s g es) (h : Off R X es) : Agree R X S'.mem S.mem := fun x hx ↦ by
  rcases hsd.2 with ⟨-, hm, -⟩ | ⟨-, hm, -⟩ <;> rw [hm, byte_view hL]
  · exact lv_off (fun e he hn ↦ h e (List.mem_filter.mp he).1 x hn hx) _
  · exact lv_off (fun e he hn ↦ h e he x hn hx) _

/-- **A ticket drawn after the publication**: the counter `b` more (no wrap: `Site.Ok.room`). -/
theorem ctr_take (hL : Laws A R) (hok : P.Ok) {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} {s : L} {g : G} {es : List B}
    (hsd : SD A S S' i s g es) (hd : A.direct s)
    (hs : Sets A R P (S.view A i) es P.ctr ((wd (R.byte (S.view A i)) P.ctr + P.b) % 2 ^ 64)) :
    W R S' P.ctr = W R S P.ctr + P.b ∧ W R S P.ctr + P.b < P.n + P.b * (3 * P.T + 3) := by
  obtain ⟨hb, -, -, -, hv⟩ := sd_word hL hsd hd hs
  have hview : S.view A i = S.mem := by simp [Sys.view, hb, Arch.view]
  rw [hview] at hv
  change W R S' P.ctr = (W R S P.ctr + P.b) % 2 ^ 64 at hv
  have hroom := pub_room hP
  have hc := hP.ctr
  have hr := hok.room
  have hb1 := hok.b1
  rw [Nat.mul_succ] at hr
  rw [hv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, ?_⟩
  rw [Nat.mul_succ]
  omega

/-- **Every move of a thread at a phase, after the publication, keeps the counter or draws a ticket.** -/
theorem ctr_sd (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T) {s : L}
    (hph : C.ph s = some (ps i)) {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hsd : SD A S S' i s g es) (hmv : Moves A tb g0 (s, S.view A i) g (l, es)) (hno : ps i ≠ .out) :
    W R S P.ctr ≤ W R S' P.ctr := by
  have hev := hcls.ev tb g0 s (S.view A i) g l es (ps i) hph hmv
  have hQ : Q A R P s (S.view A i) es → W R S P.ctr ≤ W R S' P.ctr := fun hq ↦
    Nat.le_of_eq (W_congr fun x hx ↦ (sd_quiet hL hsd hq).1 x (Site.trk_ctr hx)).symm
  have hW : ∀ a v, A.direct s → Sets A R P (S.view A i) es a v → (∀ x, In8 P.ctr x → ¬ In8 a x) →
      W R S P.ctr ≤ W R S' P.ctr := fun a v hd hs ha ↦
    Nat.le_of_eq (W_congr fun x hx ↦ (sd_word hL hsd hd hs).2.2.1 x (Site.trk_ctr hx) (ha x hx)).symm
  generalize hp : ps i = p at hev hno
  cases p with
  | start => exact hQ (.inl hev.2.1)
  | idle => exact hQ (.inl hev.2.1)
  | gated =>
    obtain ⟨-, ⟨-, hq⟩ | ⟨-, hd, -, hs⟩⟩ := hev
    · exact hQ hq
    · exact hW _ _ hd hs fun x h ↦ (hok.ce x h).2.1
  | take =>
    obtain ⟨-, ⟨-, hq⟩ | ⟨-, hd, hs⟩⟩ := hev
    · exact hQ hq
    · rw [(ctr_take hL hok hP hsd hd hs).1]; exact Nat.le_add_right _ _
  | got c => exact hQ hev.2.1
  | claim c => exact hev.elim
  | exit =>
    obtain ⟨-, ⟨-, hq⟩ | ⟨-, hd, hs⟩⟩ := hev
    · exact hQ hq
    · exact hW _ _ hd hs fun x h ↦ (hok.ce x h).1
  | st k =>
    by_cases h0 : i = 0
    · subst h0; have := hP.p0; rw [hp] at this; cases this
    · have := hP.pw i (by omega) hi; rw [hp] at this; cases this
  | bump =>
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, hd, hs⟩⟩ := hev
    · exact hQ (.inl fun e he ↦ by cases he)
    · exact hW _ _ hd hs fun x h ↦ (hok.ce x h).2.2
  | wake => exact hQ hev.2.1
  | close =>
    obtain ⟨-, ⟨-, hq⟩ | ⟨-, hd, hs⟩⟩ := hev
    · exact hQ hq
    · exact hW _ _ hd hs fun x h ↦ (hok.ce x h).2.1
  | wait j => exact hQ hev.2.1
  | out => exact absurd rfl hno

/-- **A flush after the publication keeps the counter**: no buffer holds an entry on it. -/
theorem ctr_flush (hL : Laws A R) (hok : P.Ok) {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (hi : i < P.T) (h : Flush A i S S') :
    W R S' P.ctr = W R S P.ctr := by
  obtain ⟨-, -, -, ⟨c, -, -, hm⟩ | ⟨b, g1, e, g2, c, hb, -, hm, -⟩⟩ := flush_shape h
  · unfold W; rw [hm]
  · have he : e ∈ (S.buf i).flatten := by rw [hb]; simp
    refine W_congr fun x hx ↦ ?_
    rw [hm, hL.apply, lastV_nn fun hn ↦ ?_]
    obtain ⟨⟨c, hc, hw⟩, -⟩ := hP.bufT i hi e he x hn (Site.trk_ctr hx)
    exact hok.wX x (Site.wd_ctr hx) (.inr ⟨c, hc, hw⟩)

/-- **A move of thread `i` from a state of the invariant after the publication keeps the counter or raises it**
(but thread 0's from `out`): at a phase by its `Ev`; a claim's step writes only its claim's output; back in
`drain`, the claimer settles at `take` first. -/
theorem ctr_mv (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {Lc : G → Prop}
    (hC : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hlc : Lc S.lib) {i : Nat} (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t) (hno : C.ph t.st ≠ some .out)
    {g : G} {l : L} {es : List B} (hsd : SD A S S' i t.st g es) (hmv : Moves A t.tb S.lib (t.st, S.view A i) g (l, es)) :
    W R S P.ctr ≤ W R S' P.ctr := by
  have hti : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  by_cases hcl : ∃ c, ps i = .claim c
  · obtain ⟨c, hp⟩ := hcl
    have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
    obtain ⟨⟨t0, ht0, hprog⟩, -⟩ := pub_claimR hP hi hp hc
    rw [ht] at ht0; cases ht0
    rw [tbOf_some ht] at hprog
    by_cases htk : C.ph t.st = some .take
    · obtain ⟨hk, hpost⟩ := hC.done c _ _ _ _ _ _ hprog htk
      exact ctr_sd hL hok hcls (pub_settle hC hP hi hp hk hpost) hi (by rw [upd_same]; exact htk) hsd hmv
        (by rw [upd_same]; simp)
    · obtain ⟨⟨-, hwr, -⟩, -⟩ := hC.step c t.tb (ls i) S.lib t.st (S.view A i) g l es _ _ hprog htk hmv hlc
      exact Nat.le_of_eq (W_congr fun x hx ↦ sd_off hL hsd (X := In8 P.ctr) (fun e he x hn hx ↦
        hok.wX x (Site.wd_ctr hx) (.inr ⟨c, hc, hwr e he x hn (Site.trk_ctr hx)⟩)) x hx).symm
  · have hnc : ∀ c, ps i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
    have hph' : C.ph t.st = some (ps i) := by rw [hti, hms i hi hnc, (hph i hi).1, Ph.pre_of hnc]
    exact ctr_sd hL hok hcls hP hi hph' hsd hmv fun h ↦ hno (by rw [hph', h])

/-- **Every move after the publication keeps the counter or raises it** (but thread 0's from `out`). -/
theorem ctr_move (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {Lc : G → Prop}
    (hC : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ms i = ls i) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hlc : Lc S.lib) {i : Nat}
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    W R S P.ctr ≤ W R S' P.ctr := by
  rcases h with hf | ⟨hs, hno⟩
  · have hi : i < P.T := Classical.byContradiction fun h ↦ (flush_le hf).2 (hbT i (by omega))
    exact Nat.le_of_eq (ctr_flush hL hok hP hi hf).symm
  · obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    have hmvs := thr_moves hC hcls hthr hph hms (.inr hP) hlc hi ht
    rcases step_shape hs ht with ⟨hm, -, -⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, -, -⟩ |
        ⟨g, l, es, hb0, hmv, hm, hb, hbj, -, -⟩ | ⟨g, l, m, o, hsp⟩
    · exact Nat.le_of_eq (by unfold W; rw [hm])
    · exact ctr_mv hL hok hcls hC hthr hph hms hP hlc hi ht (hno t ht) ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv
    · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [← hv] at hmv
      exact ctr_mv hL hok hcls hC hthr hph hms hP hlc hi ht (hno t ht) ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv
    · exact absurd hsp (hmvs.2 _ _ _ _ _)

end

/-! ## A running thread steps again -/

/-- **A thread that does not step keeps its state.** -/
theorem stays {r : Run A} {i n : Nat} {t : Thr L} (ht : (r.s n).thr i = some t) :
    ∀ m, (∀ k, n ≤ k → k < n + m → ¬ (r.who k = i ∧ Step A i (r.s k) (r.s (k + 1)))) →
      ∃ t', (r.s (n + m)).thr i = some t' ∧ t'.st = t.st
  | 0, _ => ⟨t, ht, rfl⟩
  | m + 1, h => by
    obtain ⟨t', ht', hst⟩ := stays ht m fun k h1 h2 ↦ h k h1 (by omega)
    rcases r.next (n + m) with hs | hf | ⟨-, -, he⟩
    · have hw : i ≠ r.who (n + m) := fun hw ↦ h (n + m) (by omega) (by omega) ⟨hw.symm, hw ▸ hs⟩
      obtain ⟨⟨t'', h'', hs'', -⟩, -⟩ := step_other hs hw ht'
      exact ⟨t'', h'', hs''.trans hst⟩
    · exact ⟨t', by show (r.s (n + m + 1)).thr i = some t'; rw [(flush_shape hf).1]; exact ht', hst⟩
    · exact ⟨t', by rw [show n + (m + 1) = n + m + 1 by omega, he]; exact ht', hst⟩

/-- **A running thread steps again**, in a fair run along which the invariant of its phase keeps it running
(`Modes`) and lets it step whenever its buffer is empty. -/
theorem steps_again {r : Run A} (hf : r.Fair) (hmo : ∀ k, Modes C (r.s k)) {i n : Nat} {t : Thr L}
    (ht : (r.s n).thr i = some t) (hnf : ∀ p, C.ph t.st = some p → ¬ p.free)
    (hen : ∀ k t', (r.s k).thr i = some t' → t'.mode = .run → (r.s k).buf i = [] → ∃ S', Step A i (r.s k) S') :
    ∃ k, n ≤ k ∧ r.who k = i ∧ Step A i (r.s k) (r.s (k + 1)) := by
  apply Classical.byContradiction
  intro hno
  have hst : ∀ k, n ≤ k → ∃ t', (r.s k).thr i = some t' ∧ t'.st = t.st := fun k hk ↦ by
    have := stays ht (k - n) fun k' h1 _ h ↦ hno ⟨k', h1, h⟩
    rwa [show n + (k - n) = k by omega] at this
  have hrun : ∀ k, n ≤ k → ∃ t', (r.s k).thr i = some t' ∧ t'.mode = .run := fun k hk ↦ by
    obtain ⟨t', ht', he⟩ := hst k hk
    exact ⟨t', ht', (hmo k).run ht' (by rw [he]; exact hnf)⟩
  exact hno (fair_steps hf hrun fun k hk hb ↦
    let ⟨t', ht', hr⟩ := hrun k hk
    hen k t' ht' hr hb)

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

/-! ## Reaching a goal by a well-founded measure -/

/-- The lexicographic order on four numbers. -/
def Lx : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

theorem lx_wf : WellFounded Lx :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

theorem lex_trans {α β : Type} {r : α → α → Prop} {s : β → β → Prop} (hr : ∀ a b c, r a b → r b c → r a c)
    (hs : ∀ a b c, s a b → s b c → s a c) : ∀ {x y z : α × β}, Prod.Lex r s x y → Prod.Lex r s y z → Prod.Lex r s x z
  | _, _, _, .left _ _ h1, .left _ _ h2 => .left _ _ (hr _ _ _ h1 h2)
  | _, _, _, .left _ _ h1, .right _ _ => .left _ _ h1
  | _, _, _, .right _ _, .left _ _ h2 => .left _ _ h2
  | _, _, _, .right _ h1, .right _ h2 => .right _ (hs _ _ _ h1 h2)

theorem lx_trans {x y z : Nat × Nat × Nat × Nat} (h1 : Lx x y) (h2 : Lx y z) : Lx x z := by
  have hn : ∀ a b c : Nat, a < b → b < c → a < c := fun _ _ _ h h' ↦ Nat.lt_trans h h'
  have h2' : ∀ a b c : Nat × Nat, Prod.Lex (· < ·) (· < ·) a b → Prod.Lex (· < ·) (· < ·) b c →
      Prod.Lex (· < ·) (· < ·) a c := fun _ _ _ ↦ lex_trans hn hn
  have h3' : ∀ a b c : Nat × Nat × Nat, Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a b →
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) b c → Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a c :=
    fun _ _ _ ↦ lex_trans hn h2'
  exact lex_trans hn h3' h1 h2

theorem lx_1 {a a' b b' c c' d d' : Nat} (h : a < a') : Lx (a, b, c, d) (a', b', c', d') := .left _ _ h
theorem lx_2 {a b b' c c' d d' : Nat} (h : b < b') : Lx (a, b, c, d) (a, b', c', d') := .right _ (.left _ _ h)
theorem lx_3 {a b c c' d d' : Nat} (h : c < c') : Lx (a, b, c, d) (a, b, c', d') := .right _ (.right _ (.left _ _ h))
theorem lx_4 {a b c d d' : Nat} (h : d < d') : Lx (a, b, c, d) (a, b, c, d') := .right _ (.right _ (.right _ h))

theorem lx_24 {a b b' c d d' : Nat} (hb : b ≤ b') (hd : d < d') : Lx (a, b, c, d) (a, b', c, d') := by
  rcases Nat.lt_or_eq_of_le hb with h | h
  · exact lx_2 h
  · rw [h]; exact lx_4 hd

theorem lx_23 {a b b' c c' d d' : Nat} (hb : b ≤ b') (hc : c < c') : Lx (a, b, c, d) (a, b', c', d') := by
  rcases Nat.lt_or_eq_of_le hb with h | h
  · exact lx_2 h
  · rw [h]; exact lx_3 hc

/-- **A goal reached by a well-founded measure** `f` of the moments: if the measure never grows short of the goal,
falls at each moment of `Big`, and from each moment on that never reaches the goal some moment is in `Big`, then
the goal is reached. -/
theorem reach (f : Nat → Nat × Nat × Nat × Nat) (Goal Big : Nat → Prop)
    (hle : ∀ k, ¬ Goal k → ¬ Goal (k + 1) → f (k + 1) = f k ∨ Lx (f (k + 1)) (f k))
    (hlt : ∀ k, ¬ Goal k → Big k → ¬ Goal (k + 1) → Lx (f (k + 1)) (f k))
    (hbig : ∀ n, (∀ k, n ≤ k → ¬ Goal k) → ∃ k, n ≤ k ∧ Big k) (n : Nat) : ∃ k, n ≤ k ∧ Goal k := by
  apply Classical.byContradiction
  intro hno
  have hng : ∀ k, n ≤ k → ¬ Goal k := fun k hk hg ↦ hno ⟨k, hk, hg⟩
  suffices ∀ a m, f m = a → n ≤ m → False from this _ n rfl (Nat.le_refl _)
  intro a
  refine lx_wf.induction (C := fun a ↦ ∀ m, f m = a → n ≤ m → False) a fun a ih m hm hnm ↦ ?_
  obtain ⟨k1, hk1, hb⟩ := hbig m fun k hk ↦ hng k (by omega)
  have hup : ∀ j, f (m + j) = f m ∨ Lx (f (m + j)) (f m) := by
    intro j
    induction j with
    | zero => exact .inl rfl
    | succ j ihj =>
      rcases hle (m + j) (hng _ (by omega)) (hng _ (by omega)) with h | h
      · rw [show m + (j + 1) = m + j + 1 by omega, h]; exact ihj
      · rw [show m + (j + 1) = m + j + 1 by omega]
        rcases ihj with h' | h'
        · rw [← h']; exact .inr h
        · exact .inr (lx_trans h h')
  have h1 := hlt k1 (hng _ (by omega)) hb (hng _ (by omega))
  have h2 : Lx (f (k1 + 1)) a := by
    rw [← hm]
    rcases hup (k1 - m) with h | h <;> rw [show m + (k1 - m) = k1 by omega] at h
    · rw [← h]; exact h1
    · exact lx_trans h1 h
  exact ih _ h2 (k1 + 1) rfl (by omega)

end ProverAsm.Threads.Inv.Gen
