import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Live

/-!
# WINDOW's `live`, the general half: thread 0 reaches `out`

In a fair run along which the invariant holds, thread 0 reaches `out` (or a thread stops), given progress at the
invariant's states, a measure `μ` falling at each move that stays at a phase (but a free worker's, and the wait's
while `exited` is not yet its count: the claims' termination, the loops' bounds), and only free workers sleeping:

- thread 0 reaches its wait (`rho0`: its phase's rank, the counter's room in `drain`, the place in a round, `μ`);
- every joined worker, the entry word closed, leaves (`rhoW`), and none joins again;
- then `exited` is the wait's count, and thread 0 leaves the wait for `out`.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → M → Prop} {Post : Nat → M → Prop} {Lc : G → Prop}

/-- **A running thread not at a futex wait moves**: a buffered step, a step on memory, or a spawn. -/
theorem step_run {S S' : Sys L M B G} {i : Nat} {t : Thr L} (h : Step A i S S') (ht : S.thr i = some t)
    (hr : t.mode = .run) (hw : A.wait t.st = none) :
    (∃ g l es, ¬ A.direct t.st ∧ Moves A t.tb S.lib (t.st, S.view A i) g (l, es) ∧
      SD A S S' i t.st g es ∧ (S'.thr i).map Thr.st = some l) ∨
    (∃ g l es, S.buf i = [] ∧ Moves A t.tb S.lib (t.st, S.mem) g (l, es) ∧ SD A S S' i t.st g es ∧
      (S'.thr i).map Thr.st = some l) ∨
    (∃ g l m o, A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) := by
  cases h with
  | exec ht' _ _ _ _ hd hmv _ =>
    rw [ht] at ht'; cases ht'
    exact .inl ⟨_, _, _, hd, hmv, ⟨fun j hj ↦ by simp [Sys.set, hj], .inl ⟨hd, rfl, by simp [Sys.set]⟩⟩,
      by simp [Sys.set]⟩
  | execD ht' _ _ _ hb _ hmv hv =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inl ⟨_, _, _, hb, hmv, ⟨fun j hj ↦ by simp [Sys.set, hj], .inr ⟨hb, hv.symm, by simp [Sys.set]⟩⟩,
      by simp [Sys.set]⟩)
  | sleep ht' _ _ hw' =>
    rw [ht] at ht'; cases ht'; rw [hw] at hw'; cases hw'
  | wake W R ht' _ hb _ hmv hv =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inl ⟨_, _, _, hb, hmv, ⟨fun j _ ↦ rfl, .inr ⟨hb, hv.symm, hb⟩⟩, by simp⟩)
  | spurious ht' ha =>
    rw [ht] at ht'; cases ht'; rw [hr] at ha; cases ha
  | resume ht' ha =>
    rw [ht] at ht'; cases ht'; rw [hr] at ha; cases ha
  | spawn j ht' _ _ _ hs =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inr ⟨_, _, _, _, hs⟩)

/-- **A running thread at a phase, not at a futex wait, moves**: a step on its view (memory, with its buffer empty,
for a step on memory). -/
theorem step_mv (hcls : Classified A R C P) {S S' : Sys L M B G} {i : Nat} {t : Thr L} (h : Step A i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hw : A.wait t.st = none) (hph : C.ph t.st ≠ none) :
    ∃ g l es, Moves A t.tb S.lib (t.st, S.view A i) g (l, es) ∧ SD A S S' i t.st g es ∧
      (S'.thr i).map Thr.st = some l := by
  rcases step_run h ht hr hw with ⟨g, l, es, -, hmv, hsd, hl⟩ | ⟨g, l, es, hb, hmv, hsd, hl⟩ | ⟨g, l, m, o, hs⟩
  · exact ⟨g, l, es, hmv, hsd, hl⟩
  · have hv : S.view A i = S.mem := by simp [Sys.view, hb, Arch.view]
    exact ⟨g, l, es, by rw [hv]; exact hmv, hsd, hl⟩
  · exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hs) hph

/-- **The measure of the moves that stay at a phase**: such a move lowers `μ`, but a free worker's, and the wait's
while `exited` in the view is not yet its count (the claims' termination, the loops' bounds). -/
def Dec (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (μ : L → Nat) : Prop :=
  ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → C.ph l = some p → ¬ p.free →
    p ≠ .out → (∀ j, p = .wait j → wd (R.byte m) P.exi = j) → μ l < μ s

/-! ## Thread 0 reaches its wait -/

/-- Thread 0's phases in order. -/
def Ph.rk : Ph → Nat
  | .st k => 9 - k
  | .bump => 5
  | .wake => 4
  | .take | .got _ | .claim _ => 2
  | .close => 1
  | _ => 0

/-- In `drain`. -/
def Ph.lp : Ph → Bool
  | .take | .got _ | .claim _ => true
  | _ => false

/-- The place in a round of `drain`. -/
def Ph.sb : Ph → Nat
  | .got _ => 2
  | .claim _ => 1
  | _ => 0

/-- The counter's bound (`Site.Ok.room`). -/
def Bd (P : Site) : Nat := P.n + P.b * (3 * P.T + 3)

/-- **Thread 0's measure**: its phase's rank, the counter's room while in `drain`, the place in a round, `μ`. -/
def rho0 (R : Rd M B) (C : Cls L) (P : Site) (μ : L → Nat) (S : Sys L M B G) : Nat × Nat × Nat × Nat :=
  match S.thr 0 with
  | some t =>
    match C.ph t.st with
    | some p => (p.rk, if p.lp then Bd P - W R S P.ctr else 0, p.sb, μ t.st)
    | none => (0, 0, 0, 0)
  | none => (0, 0, 0, 0)

theorem rho0_of {μ : L → Nat} {S : Sys L M B G} {s : L} {p : Ph} (h : (S.thr 0).map Thr.st = some s)
    (hp : C.ph s = some p) :
    rho0 R C P μ S = (p.rk, if p.lp then Bd P - W R S P.ctr else 0, p.sb, μ s) := by
  obtain ⟨t, ht⟩ := thr_some h
  rw [ht, Option.map_some, Option.some.injEq] at h
  subst h
  simp only [rho0, ht, hp]

/-- Thread 0 stands at the dispatcher's phases: before the opening's stores, or after the publication. -/
theorem body_p0 {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) :
    (ps 0).disp ∨ ∃ k, ps 0 = .st k := by
  rcases hbody with ⟨hp, -⟩ | hp
  · rcases hp.p0 with ⟨k, -, h⟩ | h
    · exact .inr ⟨k, h⟩
    · exact .inl (by rw [h]; rfl)
  · exact .inl hp.p0

/-- **Thread 0's move lowers its measure**, or takes it to its wait. -/
theorem rho0_step (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {μ : L → Nat} (hdec : Dec A R C P μ)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none)
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) (hT : 0 < P.T)
    {tb : BitVec 64} {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' 0 (ls 0) g es)
    (hmv : Moves A tb g0 (ls 0, S.view A 0) g (l, es)) (hl : (S'.thr 0).map Thr.st = some l)
    (hnw : ∀ j, ps 0 ≠ .wait j) (hno : ps 0 ≠ .out) :
    Lx (rho0 R C P μ S') (rho0 R C P μ S) ∨ ∃ j, C.ph l = some (.wait j) := by
  have h0 : (S.thr 0).map Thr.st = some (ls 0) := by rw [hthr 0]; simp [hT]
  have hph0 := (hph 0 hT).1
  have hwk : C.wk (ls 0) = false := by rw [(hph 0 hT).2]; rfl
  rw [rho0_of h0 hph0]
  have hev := hcls.ev tb g0 (ls 0) (S.view A 0) g l es (ps 0) hph0 hmv
  have hd0 := body_p0 hbody
  have hnf : ¬ (ps 0).free := by
    rcases hd0 with h' | ⟨k, h'⟩
    · revert h'; generalize ps 0 = p; cases p <;> simp [Ph.free, Ph.disp]
    · rw [h']; simp [Ph.free]
  have hd : C.ph l = some (ps 0) → μ l < μ (ls 0) := fun hl' ↦
    hdec tb g0 (ls 0) (S.view A 0) g l es (ps 0) hph0 hmv hl' hnf hno fun j h ↦ absurd h (hnw j)
  have hP : (ps 0).lp → Pub A R C P V Prog Post S ps ls jc := fun h ↦ by
    rcases hbody with ⟨hp, -⟩ | hp
    · rcases hp.p0 with ⟨k, -, h'⟩ | h' <;> rw [h'] at h <;> cases h
    · exact hp
  have hroom : (ps 0).lp → Bd P - W R S' P.ctr ≤ Bd P - W R S P.ctr := fun h ↦ by
    exact Nat.sub_le_sub_left (ctr_sd hL hok hcls (hP h) hT hph0 hsd hmv hno) _
  generalize hp : ps 0 = p at hev hnw hno hd hnf hP hroom hd0
  cases p with
  | st k =>
    obtain ⟨-, ⟨h, -⟩ | ⟨hk, h, -⟩⟩ := hev
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, Bool.false_eq_true, ↓reduceIte]
      exact lx_4 (hd h)
    · refine .inl ?_
      split at h
      · rw [rho0_of hl h]; apply lx_1; simp only [Ph.rk]; omega
      · rw [rho0_of hl h]; apply lx_1; simp only [Ph.rk]; omega
  | bump =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact .inl (by rw [rho0_of hl h]; simp only [Ph.lp, Bool.false_eq_true, ↓reduceIte]; exact lx_4 (hd h))
    · exact .inl (by rw [rho0_of hl h]; exact lx_1 (by simp only [Ph.rk]; omega))
  | wake =>
    obtain ⟨-, -, h | h⟩ := hev
    · exact .inl (by rw [rho0_of hl h]; simp only [Ph.lp, Bool.false_eq_true, ↓reduceIte]; exact lx_4 (hd h))
    · exact .inl (by rw [rho0_of hl h]; exact lx_1 (by simp only [Ph.rk]; omega))
  | take =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, hd', hs⟩⟩ := hev
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, ↓reduceIte]
      exact lx_24 (hroom rfl) (hd h)
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ctr_take hL hok (hP rfl) hsd hd' hs
      rw [h1]
      apply lx_2
      have hb1 := hok.b1
      unfold Bd
      generalize W R S P.ctr = w at h2 ⊢
      omega
  | got c =>
    obtain ⟨-, -, h | ⟨-, h⟩ | ⟨-, h⟩⟩ := hev
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, ↓reduceIte]
      exact lx_24 (hroom rfl) (hd h)
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, Ph.sb, ↓reduceIte]
      exact lx_23 (hroom rfl) (by omega)
    · simp only [hwk, Bool.false_eq_true, ↓reduceIte] at h
      exact .inl (by rw [rho0_of hl h]; exact lx_1 (by simp only [Ph.rk]; omega))
  | claim c =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, ↓reduceIte]
      exact lx_24 (hroom rfl) (hd h)
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, Ph.sb, ↓reduceIte]
      exact lx_23 (hroom rfl) (by omega)
  | close =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact .inl (by rw [rho0_of hl h]; simp only [Ph.lp, Bool.false_eq_true, ↓reduceIte]; exact lx_4 (hd h))
    · exact .inr ⟨_, h⟩
  | wait j => exact absurd rfl (hnw j)
  | out => exact absurd rfl hno
  | start | idle | gated | exit => rcases hd0 with h | ⟨k, h⟩ <;> cases h

/-- **Another thread's move, or a flush, does not raise thread 0's measure**: thread 0 stays, and in `drain` the
counter does not fall. -/
theorem rho0_other (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {μ : L → Nat} {S S' : Sys L M B G}
    {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) (hT : 0 < P.T)
    {i : Nat} (h : Flush A i S S' ∨ (Step A i S S' ∧ i ≠ 0 ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    rho0 R C P μ S' = rho0 R C P μ S ∨ Lx (rho0 R C P μ S') (rho0 R C P μ S) := by
  have h0 : (S.thr 0).map Thr.st = some (ls 0) := by rw [hthr 0]; simp [hT]
  obtain ⟨t, ht⟩ := thr_some h0
  have h0' : (S'.thr 0).map Thr.st = some (ls 0) := by
    rcases h with hf | ⟨hs, hi, -⟩
    · rw [(flush_shape hf).1]; exact h0
    · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hi) ht
      rw [ht', Option.map_some, hst, ← Option.map_some, ← ht, h0]
  have hph0 := (hph 0 hT).1
  rw [rho0_of h0' hph0, rho0_of h0 hph0]
  by_cases hlp : (ps 0).lp = true
  · have hP : Pub A R C P V Prog Post S ps ls jc := by
      rcases hbody with ⟨hp, -⟩ | hp
      · rcases hp.p0 with ⟨k, -, h'⟩ | h' <;> rw [h'] at hlp <;> cases hlp
      · exact hp
    have hc := ctr_move hL hok hcls hthr hbT (fun i hi ↦ (hph i hi).1) hP
      (h.imp id fun ⟨hs, _, hno⟩ ↦ ⟨hs, hno⟩)
    simp only [hlp, ↓reduceIte]
    rcases Nat.lt_or_eq_of_le (Nat.sub_le_sub_left hc (Bd P)) with h' | h'
    · exact .inr (lx_2 h')
    · rw [h']; exact .inl rfl
  · simp only [hlp, Bool.false_eq_true, ↓reduceIte, true_or]

/-- Thread 0 stands at its wait. -/
def AtWait (C : Cls L) (S : Sys L M B G) : Prop := ∃ j t, S.thr 0 = some t ∧ C.ph t.st = some (.wait j)

/-- **Thread 0 reaches its wait**, in a fair run along which the invariant holds, thread 0 is never at `out`, only
free workers sleep, and a running thread with an empty buffer can step. -/
theorem reach_wait (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {μ : L → Nat} (hdec : Dec A R C P μ)
    (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) (hT : 0 < P.T) {r : Run A} (hf : r.Fair)
    (hinv : ∀ k, Inv A R C P V Prog Post (r.s k)) (hmo : ∀ k, Modes C (r.s k))
    (hen : ∀ k i t, (r.s k).thr i = some t → t.mode = .run → (r.s k).buf i = [] → ∃ S', Step A i (r.s k) S')
    (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out) (n : Nat) :
    ∃ k, n ≤ k ∧ AtWait C (r.s k) := by
  -- thread 0 at each moment: its state, a phase that is no free worker's, running, at no futex wait
  have h0 : ∀ k, ∃ t p, (r.s k).thr 0 = some t ∧ C.ph t.st = some p ∧ ¬ p.free ∧ t.mode = .run ∧
      A.wait t.st = none := fun k ↦ by
    obtain ⟨ls, ps, jc, hthr, -, hph, hbody, -⟩ := hinv k
    obtain ⟨t, ht⟩ := thr_some (s := ls 0) (by rw [hthr 0]; simp [hT])
    have hst : t.st = ls 0 := by have := hthr 0; rw [ht] at this; simpa [hT] using this
    have hnf : ¬ (ps 0).free := by
      rcases body_p0 hbody with h' | ⟨k, h'⟩
      · revert h'; generalize ps 0 = p; cases p <;> simp [Ph.free, Ph.disp]
      · rw [h']; simp [Ph.free]
    have hp : C.ph t.st = some (ps 0) := by rw [hst]; exact (hph 0 hT).1
    refine ⟨t, ps 0, ht, hp, hnf, hmo k 0 t (ps 0) ht hp hnf, ?_⟩
    cases hw : A.wait t.st with
    | none => rfl
    | some _ => exact absurd (hsl _ _ hp (by rw [hw]; simp)) hnf
  -- thread 0's step lowers its measure or takes it to its wait
  have hstep : ∀ k, ¬ AtWait C (r.s k) → r.who k = 0 → Step A 0 (r.s k) (r.s (k + 1)) →
      Lx (rho0 R C P μ (r.s (k + 1))) (rho0 R C P μ (r.s k)) ∨ AtWait C (r.s (k + 1)) := by
    intro k hw _ hs
    obtain ⟨ls, ps, jc, hthr, -, hph, hbody, -⟩ := hinv k
    obtain ⟨t, p, ht, hp, -, hr, hwt⟩ := h0 k
    have hst : t.st = ls 0 := by have := hthr 0; rw [ht] at this; simpa [hT] using this
    have hp0 : ps 0 = p := by have := (hph 0 hT).1; rw [← hst, hp] at this; exact (Option.some.inj this).symm
    obtain ⟨g, l, es, hmv, hsd, hl⟩ := step_mv hcls hs ht hr hwt (by rw [hp]; simp)
    rw [hst] at hmv hsd
    rcases rho0_step hL hok hcls hdec hthr hph hbody hT hsd hmv hl
        (fun j h ↦ hw ⟨j, t, ht, by rw [hp, ← hp0, h]⟩) (fun h ↦ hno k t ht (by rw [hp, ← hp0, h])) with h | ⟨j, h⟩
    · exact .inl h
    · obtain ⟨t', ht'⟩ := thr_some hl
      rw [ht', Option.map_some, Option.some.injEq] at hl
      exact .inr ⟨j, t', ht', by rw [hl]; exact h⟩
  refine reach (fun k ↦ rho0 R C P μ (r.s k)) (fun k ↦ AtWait C (r.s k))
    (fun k ↦ r.who k = 0 ∧ Step A 0 (r.s k) (r.s (k + 1))) (fun k hw hw' ↦ ?_)
    (fun k hw hb hw' ↦ (hstep k hw hb.1 hb.2).resolve_right hw') (fun m _ ↦ ?_) n
  · obtain ⟨ls, ps, jc, hthr, hbT, hph, hbody, -⟩ := hinv k
    rcases r.next k with hs | hfl | ⟨-, -, he⟩
    · by_cases hw0 : r.who k = 0
      · exact .inr ((hstep k hw hw0 (hw0 ▸ hs)).resolve_right hw')
      · refine rho0_other hL hok hcls hthr hbT hph hbody hT (.inr ⟨hs, hw0, fun t ht ho ↦ ?_⟩)
        exact inv_no_out (hinv k) hw0 ht ho
    · exact rho0_other hL hok hcls hthr hbT hph hbody hT (.inl hfl)
    · rw [he]; exact .inl rfl
  · obtain ⟨t, p, ht, hp, hnf, -, -⟩ := h0 m
    obtain ⟨k, hk, hwk, hs⟩ := steps_again hf hmo ht hp hnf fun k t' ht' hr hb ↦ hen k 0 t' ht' hr hb
    exact ⟨k, hk, hwk, hs⟩

/-! ## The joined workers leave -/

/-- The place of a joined worker in its join. -/
def Ph.sbw : Ph → Nat
  | .got _ => 3
  | .claim _ => 2
  | .take => 1
  | _ => 0

/-- **A worker's measure**: the counter's room, its place in its join, `μ`. -/
def rhoW (R : Rd M B) (C : Cls L) (P : Site) (μ : L → Nat) (i : Nat) (S : Sys L M B G) : Nat × Nat × Nat × Nat :=
  match S.thr i with
  | some t =>
    match C.ph t.st with
    | some p => (0, Bd P - W R S P.ctr, p.sbw, μ t.st)
    | none => (0, 0, 0, 0)
  | none => (0, 0, 0, 0)

theorem rhoW_of {μ : L → Nat} {i : Nat} {S : Sys L M B G} {s : L} {p : Ph} (h : (S.thr i).map Thr.st = some s)
    (hp : C.ph s = some p) : rhoW R C P μ i S = (0, Bd P - W R S P.ctr, p.sbw, μ s) := by
  obtain ⟨t, ht⟩ := thr_some h
  rw [ht, Option.map_some, Option.some.injEq] at h
  subst h
  simp only [rhoW, ht, hp]

/-- **A joined worker's move lowers its measure**, or frees it. -/
theorem rhoW_step (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {μ : L → Nat} (hdec : Dec A R C P μ)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hP : Pub A R C P V Prog Post S ps ls jc) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T)
    (hs0 : (S.thr i).map Thr.st = some (ls i)) {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hsd : SD A S S' i (ls i) g es) (hmv : Moves A tb g0 (ls i, S.view A i) g (l, es))
    (hl : (S'.thr i).map Thr.st = some l) (hnf : ¬ (ps i).free) :
    Lx (rhoW R C P μ i S') (rhoW R C P μ i S) ∨ ∃ p', C.ph l = some p' ∧ p'.free := by
  have hphi := (hph i hi).1
  have hwk : C.wk (ls i) = true := by rw [(hph i hi).2]; simp; omega
  have hw := hP.pw i h1 hi
  have hno : ps i ≠ .out := fun h ↦ by rw [h] at hw; cases hw
  rw [rhoW_of hs0 hphi]
  have hev := hcls.ev tb g0 (ls i) (S.view A i) g l es (ps i) hphi hmv
  have hd : C.ph l = some (ps i) → μ l < μ (ls i) := fun hl' ↦
    hdec tb g0 (ls i) (S.view A i) g l es (ps i) hphi hmv hl' hnf hno fun j h ↦ by rw [h] at hw; cases hw
  have hroom : Bd P - W R S' P.ctr ≤ Bd P - W R S P.ctr :=
    Nat.sub_le_sub_left (ctr_sd hL hok hcls hP hi hphi hsd hmv hno) _
  generalize hp : ps i = p at hev hno hd hnf hw
  cases p with
  | take =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, hd', hs⟩⟩ := hev
    · exact .inl (by rw [rhoW_of hl h]; exact lx_24 hroom (hd h))
    · refine .inl ?_
      rw [rhoW_of hl h]
      obtain ⟨h1', h2⟩ := ctr_take hL hok hP hsd hd' hs
      rw [h1']
      apply lx_2
      have hb1 := hok.b1
      unfold Bd
      generalize W R S P.ctr = w at h2 ⊢
      omega
  | got c =>
    obtain ⟨-, -, h | ⟨-, h⟩ | ⟨-, h⟩⟩ := hev
    · exact .inl (by rw [rhoW_of hl h]; exact lx_24 hroom (hd h))
    · exact .inl (by rw [rhoW_of hl h]; exact lx_23 hroom (by simp only [Ph.sbw]; omega))
    · simp only [hwk, ↓reduceIte] at h
      exact .inl (by rw [rhoW_of hl h]; exact lx_23 hroom (by simp only [Ph.sbw]; omega))
  | claim c =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact .inl (by rw [rhoW_of hl h]; exact lx_24 hroom (hd h))
    · exact .inl (by rw [rhoW_of hl h]; exact lx_23 hroom (by simp only [Ph.sbw]; omega))
  | exit =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact .inl (by rw [rhoW_of hl h]; exact lx_24 hroom (hd h))
    · exact .inr ⟨_, h, rfl⟩
  | start | idle | gated => exact absurd rfl hnf
  | st _ | bump | wake | close | wait _ | out => cases hw

/-- **A free worker stays free once the entry word is closed** (thread 0 past its close). -/
theorem free_stay (hL : Laws A R) (hcls : Classified A R C P) {S : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hP : Pub A R C P V Prog Post S ps ls jc) (hcl : (ps 0).cl0) {i : Nat} (hi : i < P.T)
    (hphi : C.ph (ls i) = some (ps i)) (hf : (ps i).free) {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hmv : Moves A tb g0 (ls i, S.view A i) g (l, es)) : ∃ p', C.ph l = some p' ∧ p'.free := by
  have hev := hcls.ev tb g0 (ls i) (S.view A i) g l es (ps i) hphi hmv
  have hnc : ¬ ((∃ c, ps i = .claim c) ∨ ps i = .take) := (Ph.free_cls (n := P.n) hf).2.2.2.2
  have hvw := pub_wd hL hP hi hnc (a := P.ent) fun x ↦ Site.trk_ent
  generalize hp : ps i = p at hev hf hvw
  cases p with
  | start =>
    obtain ⟨-, -, h | ⟨h, -⟩⟩ := hev
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  | idle =>
    obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  | gated =>
    obtain ⟨-, ⟨h | h, -⟩ | ⟨-, -, hnc', -⟩⟩ := hev
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
    · refine absurd ?_ hnc'
      rw [hvw, hP.ent, ite_eq_left hcl]
      unfold Closed
      omega
  | _ => cases hf

/-- **Another thread's move, or a flush, does not raise a worker's measure.** -/
theorem rhoW_other (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {μ : L → Nat} {S S' : Sys L M B G}
    {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i)) (hP : Pub A R C P V Prog Post S ps ls jc) {i j : Nat}
    (hi : i < P.T) (h : Flush A j S S' ∨ (Step A j S S' ∧ j ≠ i ∧ ∀ t, S.thr j = some t → C.ph t.st ≠ some .out)) :
    rhoW R C P μ i S' = rhoW R C P μ i S ∨ Lx (rhoW R C P μ i S') (rhoW R C P μ i S) := by
  have h0 : (S.thr i).map Thr.st = some (ls i) := by rw [hthr i]; simp [hi]
  obtain ⟨t, ht⟩ := thr_some h0
  have h0' : (S'.thr i).map Thr.st = some (ls i) := by
    rcases h with hf | ⟨hs, hji, -⟩
    · rw [(flush_shape hf).1]; exact h0
    · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hji) ht
      rw [ht', Option.map_some, hst, ← Option.map_some, ← ht, h0]
  rw [rhoW_of h0' (hph i hi), rhoW_of h0 (hph i hi)]
  have hc := ctr_move hL hok hcls hthr hbT hph hP (h.imp id fun ⟨hs, _, hno⟩ ↦ ⟨hs, hno⟩)
  rcases Nat.lt_or_eq_of_le (Nat.sub_le_sub_left hc (Bd P)) with h' | h'
  · exact .inr (lx_2 h')
  · rw [h']; exact .inl rfl

/-- At thread 0's wait the invariant's body is `Pub`. -/
theorem wait_pub {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post S ps ls jc) {j : Nat}
    (h : ps 0 = .wait j) : Pub A R C P V Prog Post S ps ls jc := by
  rcases hbody with ⟨hp, -⟩ | hp
  · rcases hp.p0 with ⟨k, -, h'⟩ | h' <;> rw [h'] at h <;> cases h
  · exact hp

theorem thr_ls {S : Sys L M B G} {ls : Nat → L} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none)
    {i : Nat} {t : Thr L} (ht : S.thr i = some t) : i < P.T ∧ t.st = ls i := by
  have := hthr i
  rw [ht] at this
  by_cases hi : i < P.T
  · simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at this; exact ⟨hi, this⟩
  · simp [hi] at this

/-- Thread 0 stands at its wait for `j` exits. -/
def WaitAt (C : Cls L) (j : Nat) (S : Sys L M B G) : Prop := ∃ t, S.thr 0 = some t ∧ C.ph t.st = some (.wait j)

/-- Worker `i` is free. -/
def FreeAt (C : Cls L) (i : Nat) (S : Sys L M B G) : Prop := ∃ t p, S.thr i = some t ∧ C.ph t.st = some p ∧ p.free

/-- **Thread 0 stays at its wait**, never reaching `out`. -/
theorem wait_stays (hcls : Classified A R C P) (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free)
    {r : Run A} (hmo : ∀ k, Modes C (r.s k)) (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out)
    {j k : Nat} (h : WaitAt C j (r.s k)) : WaitAt C j (r.s (k + 1)) := by
  obtain ⟨t, ht, hp⟩ := h
  rcases r.next k with hs | hfl | ⟨-, -, he⟩
  · by_cases hw : r.who k = 0
    · rw [hw] at hs
      have hnf : ¬ (Ph.wait j).free := by simp [Ph.free]
      have hr := hmo k 0 t _ ht hp hnf
      have hwt : A.wait t.st = none := by
        cases hw' : A.wait t.st with
        | none => rfl
        | some _ => exact absurd (hsl _ _ hp (by rw [hw']; simp)) hnf
      obtain ⟨g, l, es, hmv, -, hl⟩ := step_mv hcls hs ht hr hwt (by rw [hp]; simp)
      obtain ⟨t', ht'⟩ := thr_some hl
      rw [ht', Option.map_some, Option.some.injEq] at hl
      obtain ⟨-, -, h | ⟨h, -⟩⟩ := hcls.ev _ _ _ _ _ _ _ _ hp hmv
      · exact ⟨t', ht', by rw [hl]; exact h⟩
      · exact absurd (by rw [hl]; exact h) (hno (k + 1) t' ht')
    · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hw) ht
      exact ⟨t', ht', by rw [hst]; exact hp⟩
  · exact ⟨t, by rw [(flush_shape hfl).1]; exact ht, hp⟩
  · exact ⟨t, by rw [he]; exact ht, hp⟩

theorem wait_from (hcls : Classified A R C P) (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free)
    {r : Run A} (hmo : ∀ k, Modes C (r.s k)) (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out)
    {j k : Nat} (h : WaitAt C j (r.s k)) : ∀ m, WaitAt C j (r.s (k + m))
  | 0 => h
  | m + 1 => wait_stays hcls hsl hmo hno (wait_from hcls hsl hmo hno h m)

section
variable (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P) {μ : L → Nat} (hdec : Dec A R C P μ)
  (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) {r : Run A} (hf : r.Fair)
  (hinv : ∀ k, Inv A R C P V Prog Post (r.s k)) (hmo : ∀ k, Modes C (r.s k))
  (hen : ∀ k i t, (r.s k).thr i = some t → t.mode = .run → (r.s k).buf i = [] → ∃ S', Step A i (r.s k) S')
  (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out) {j K : Nat} (hK : ∀ m, WaitAt C j (r.s (K + m)))
include hL hok hcls hsl hinv hmo hno hK

omit hL hok hcls hsl hmo hno in
/-- The invariant's parts at a moment from `K` on: thread 0 at its wait, `Pub`. -/
theorem at_wait (m : Nat) : ∃ ls ps jc,
    (∀ i, ((r.s (K + m)).thr i).map Thr.st = if i < P.T then some (ls i) else none) ∧
    (∀ i, P.T ≤ i → (r.s (K + m)).buf i = []) ∧
    (∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0)) ∧
    ps 0 = .wait j ∧ Pub A R C P V Prog Post (r.s (K + m)) ps ls jc := by
  obtain ⟨ls, ps, jc, hthr, hbT, hph, hbody, -⟩ := hinv (K + m)
  obtain ⟨t, ht, hp⟩ := hK m
  obtain ⟨hT, hst⟩ := thr_ls hthr ht
  have hp0 : ps 0 = .wait j := by have := (hph 0 hT).1; rw [← hst, hp] at this; exact (Option.some.inj this).symm
  exact ⟨ls, ps, jc, hthr, hbT, hph, hp0, wait_pub hbody hp0⟩

omit hok hsl hmo hno in
/-- **A free worker stays free** while thread 0 waits. -/
theorem free_next {i m : Nat} (h : FreeAt C i (r.s (K + m))) : FreeAt C i (r.s (K + m + 1)) := by
  obtain ⟨t, p, ht, hp, hfr⟩ := h
  obtain ⟨ls, ps, jc, hthr, -, hph, hp0, hP⟩ := at_wait hinv hK m
  obtain ⟨hi, hst⟩ := thr_ls hthr ht
  have hpi : ps i = p := by have := (hph i hi).1; rw [← hst, hp] at this; exact (Option.some.inj this).symm
  have hcl : (ps 0).cl0 := by rw [hp0]; rfl
  rcases r.next (K + m) with hs | hfl | ⟨-, -, he⟩
  · by_cases hw : r.who (K + m) = i
    · rw [hw] at hs
      rcases step_shape hs ht with ⟨-, -, hth⟩ | ⟨g, l, es, -, hmv, -, -, -, hli, -⟩ |
          ⟨g, l, es, hb0, hmv, -, -, -, hli, -⟩ | ⟨g, l, m', o, hsp⟩
      · have := hth i
        rw [ht, Option.map_some] at this
        obtain ⟨t', ht'⟩ := thr_some this
        rw [ht', Option.map_some, Option.some.injEq] at this
        exact ⟨t', p, ht', by rw [this]; exact hp, hfr⟩
      · rw [hst] at hmv
        obtain ⟨p', hl, hf'⟩ := free_stay hL hcls hP hcl hi (hph i hi).1 (by rw [hpi]; exact hfr) hmv
        obtain ⟨t', ht'⟩ := thr_some hli
        rw [ht', Option.map_some, Option.some.injEq] at hli
        exact ⟨t', p', ht', by rw [hli]; exact hl, hf'⟩
      · have hv : (r.s (K + m)).view A i = (r.s (K + m)).mem := by simp [Sys.view, hb0, Arch.view]
        rw [hst, ← hv] at hmv
        obtain ⟨p', hl, hf'⟩ := free_stay hL hcls hP hcl hi (hph i hi).1 (by rw [hpi]; exact hfr) hmv
        obtain ⟨t', ht'⟩ := thr_some hli
        rw [ht', Option.map_some, Option.some.injEq] at hli
        exact ⟨t', p', ht', by rw [hli]; exact hl, hf'⟩
      · exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)
    · obtain ⟨⟨t', ht', hs', -⟩, -⟩ := step_other hs (Ne.symm hw) ht
      exact ⟨t', p, ht', by rw [hs']; exact hp, hfr⟩
  · exact ⟨t, p, by rw [(flush_shape hfl).1]; exact ht, hp, hfr⟩
  · exact ⟨t, p, by rw [he]; exact ht, hp, hfr⟩

omit hok hsl hmo hno in
theorem free_from {i m : Nat} (h : FreeAt C i (r.s (K + m))) : ∀ d, FreeAt C i (r.s (K + m + d))
  | 0 => h
  | d + 1 => by
    have h' := free_from h d
    rw [Nat.add_assoc] at h'
    have := free_next hL hcls hinv hK (m := m + d) h'
    rwa [← Nat.add_assoc, Nat.add_assoc (K + m)] at this

include hdec hf hen in
/-- **A worker is eventually free** while thread 0 waits. -/
theorem worker_frees {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) : ∃ m, FreeAt C i (r.s (K + m)) := by
  -- a step of worker `i`, not free, lowers its measure or frees it
  have hstep : ∀ m, ¬ FreeAt C i (r.s (K + m)) → r.who (K + m) = i → Step A i (r.s (K + m)) (r.s (K + m + 1)) →
      Lx (rhoW R C P μ i (r.s (K + m + 1))) (rhoW R C P μ i (r.s (K + m))) ∨ FreeAt C i (r.s (K + m + 1)) := by
    intro m hnf _ hs
    obtain ⟨ls, ps, jc, hthr, -, hph, -, hP⟩ := at_wait hinv hK m
    obtain ⟨t, ht⟩ := thr_some (s := ls i) (by rw [hthr i]; simp [hi])
    obtain ⟨-, hst⟩ := thr_ls hthr ht
    have hp : C.ph t.st = some (ps i) := by rw [hst]; exact (hph i hi).1
    have hnf' : ¬ (ps i).free := fun h ↦ hnf ⟨t, ps i, ht, hp, h⟩
    have hr := hmo _ i t _ ht hp hnf'
    have hwt : A.wait t.st = none := by
      cases hw' : A.wait t.st with
      | none => rfl
      | some _ => exact absurd (hsl _ _ hp (by rw [hw']; simp)) hnf'
    obtain ⟨g, l, es, hmv, hsd, hl⟩ := step_mv hcls hs ht hr hwt (by rw [hp]; simp)
    rw [hst] at hmv hsd
    rcases rhoW_step hL hok hcls hdec hph hP h1 hi (by rw [hthr i]; simp [hi]) hsd hmv hl hnf' with h | ⟨p', hl', hf'⟩
    · exact .inl h
    · obtain ⟨t', ht'⟩ := thr_some hl
      rw [ht', Option.map_some, Option.some.injEq] at hl
      exact .inr ⟨t', p', ht', by rw [hl]; exact hl', hf'⟩
  suffices hr : ∃ m, 0 ≤ m ∧ FreeAt C i (r.s (K + m)) by obtain ⟨m, -, hm⟩ := hr; exact ⟨m, hm⟩
  refine reach (fun m ↦ rhoW R C P μ i (r.s (K + m))) (fun m ↦ FreeAt C i (r.s (K + m)))
    (fun m ↦ r.who (K + m) = i ∧ Step A i (r.s (K + m)) (r.s (K + m + 1))) (fun m hw hw' ↦ ?_)
    (fun m hw hb hw' ↦ (hstep m hw hb.1 hb.2).resolve_right hw') (fun m hm ↦ ?_) 0
  · obtain ⟨ls, ps, jc, hthr, hbT, hph, -, hP⟩ := at_wait hinv hK m
    rcases r.next (K + m) with hs | hfl | ⟨-, -, he⟩
    · by_cases hwi : r.who (K + m) = i
      · exact .inr ((hstep m hw hwi (hwi ▸ hs)).resolve_right hw')
      · refine rhoW_other hL hok hcls hthr hbT (fun i hi ↦ (hph i hi).1) hP hi (.inr ⟨hs, hwi, fun t ht ho ↦ ?_⟩)
        by_cases h0 : r.who (K + m) = 0
        · rw [h0] at ht; exact hno _ t ht ho
        · exact inv_no_out (hinv _) h0 ht ho
    · exact rhoW_other hL hok hcls hthr hbT (fun i hi ↦ (hph i hi).1) hP hi (.inl hfl)
    · rw [show K + (m + 1) = K + m + 1 by omega, he]; exact .inl rfl
  · obtain ⟨ls, ps, jc, hthr, -, hph, -, -⟩ := at_wait hinv hK m
    obtain ⟨t, ht⟩ := thr_some (s := ls i) (by rw [hthr i]; simp [hi])
    obtain ⟨-, hst⟩ := thr_ls hthr ht
    have hp : C.ph t.st = some (ps i) := by rw [hst]; exact (hph i hi).1
    have hnf' : ¬ (ps i).free := fun h ↦ hm m (Nat.le_refl _) ⟨t, ps i, ht, hp, h⟩
    obtain ⟨k, hk, hwk, hs⟩ := steps_again hf hmo ht hp hnf' fun k t' ht' hr hb ↦ hen k i t' ht' hr hb
    refine ⟨k - K, by omega, ?_⟩
    rw [show K + (k - K) = k by omega]
    exact ⟨hwk, hs⟩

include hdec hf hen in
/-- **Every worker is free from some moment on**, while thread 0 waits. -/
theorem all_free : ∀ n, ∃ m, ∀ d i, 1 ≤ i → i < n → i < P.T → FreeAt C i (r.s (K + m + d))
  | 0 => ⟨0, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨m, hm⟩ := all_free n
    by_cases hn : 1 ≤ n ∧ n < P.T
    · obtain ⟨m', hm'⟩ := worker_frees hL hok hcls hdec hsl hf hinv hmo hen hno hK hn.1 hn.2
      refine ⟨m + m', fun d i h1 hi hiT ↦ ?_⟩
      by_cases hin : i = n
      · subst hin
        have := free_from hL hcls hinv hK hm' (m + d)
        rwa [show K + m' + (m + d) = K + (m + m') + d by omega] at this
      · have := hm (m' + d) i h1 (by omega) hiT
        rwa [show K + m + (m' + d) = K + (m + m') + d by omega] at this
    · exact ⟨m, fun d i h1 hi hiT ↦ hm d i h1 (by omega) hiT⟩

end

/-- **Thread 0 reaches `out`, or a thread stops**: in a fair run from a state of the invariant in which only free
workers sleep-wait (`Modes`), for an instance whose moves that stay at a phase lower `μ` (`Dec`), where only a free
worker's state waits on a futex, and at whose invariant's states a running thread with an empty buffer steps or
stands at a stop. -/
theorem live_out (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc) (hok : P.Ok) (hcls : Classified A R C P)
    {μ : L → Nat} (hdec : Dec A R C P μ) (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) (hT : 0 < P.T)
    {Stp : L → Prop}
    (hsafe : ∀ S, Inv A R C P V Prog Post S → ∀ i t, S.thr i = some t → t.mode = .run → S.buf i = [] →
      (∃ S', Step A i S S') ∨ Stp t.st)
    {r : Run A} (hf : r.Fair) (h0 : Inv A R C P V Prog Post (r.s 0)) (hl0 : Lc (r.s 0).lib)
    (hm0 : Modes C (r.s 0)) :
    ∃ n, (∃ t, (r.s n).thr 0 = some t ∧ C.ph t.st = some .out) ∨ ∃ i t, (r.s n).thr i = some t ∧ Stp t.st := by
  apply Classical.byContradiction
  intro hH
  have hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out := fun k t ht ho ↦ hH ⟨k, .inl ⟨t, ht, ho⟩⟩
  have hns : ∀ k i t, (r.s k).thr i = some t → ¬ Stp t.st := fun k i t ht hs ↦ hH ⟨k, .inr ⟨i, t, ht, hs⟩⟩
  have hinv : ∀ k, Inv A R C P V Prog Post (r.s k) := fun k ↦
    (inv_upto hL hC hok hcls h0 hl0 (n := k) (fun k' _ t ht ↦ hno k' t ht) k (Nat.le_refl _)).1
  have hmo : ∀ k, Modes C (r.s k) := by
    intro k
    induction k with
    | zero => exact hm0
    | succ k ih =>
      rcases r.next k with hs | hfl | ⟨-, -, he⟩
      · refine modes_step hsl hcls.spawn ih hs fun t ht ↦ ?_
        obtain ⟨ls, ps, jc, hthr, -, hph, -, -⟩ := hinv k
        obtain ⟨hi, hst⟩ := thr_ls hthr ht
        rw [hst, (hph _ hi).1]; simp
      · exact modes_flush ih hfl
      · rw [he]; exact ih
  have hen : ∀ k i t, (r.s k).thr i = some t → t.mode = .run → (r.s k).buf i = [] →
      ∃ S', Step A i (r.s k) S' := fun k i t ht hr hb ↦ (hsafe _ (hinv k) i t ht hr hb).resolve_right (hns k i t ht)
  -- thread 0 reaches its wait for some `j` exits, and stays there
  obtain ⟨K, -, j, t0, ht0, hp0⟩ := reach_wait hL hok hcls hdec hsl hT hf hinv hmo hen hno 0
  have hK : ∀ m, WaitAt C j (r.s (K + m)) := wait_from hcls hsl hmo hno ⟨t0, ht0, hp0⟩
  -- every worker is free from some moment on
  obtain ⟨m, hm⟩ := all_free hL hok hcls hdec hsl hf hinv hmo hen hno hK P.T
  -- then `exited` is the wait's count, and each step of thread 0 lowers `μ` of its state
  have hstep : ∀ d, r.who (K + m + d) = 0 → Step A 0 (r.s (K + m + d)) (r.s (K + m + d + 1)) →
      ∃ t t', (r.s (K + m + d)).thr 0 = some t ∧ (r.s (K + m + d + 1)).thr 0 = some t' ∧ μ t'.st < μ t.st := by
    intro d _ hs
    obtain ⟨ls, ps, jc, hthr, -, hph, hp0, hP⟩ := at_wait hinv hK (m + d)
    rw [← Nat.add_assoc] at hthr hP
    obtain ⟨t, ht, hpt⟩ := hK (m + d)
    rw [← Nat.add_assoc] at ht
    have hnf : ¬ (Ph.wait j).free := by simp [Ph.free]
    have hr := hmo _ 0 t _ ht hpt hnf
    have hwt : A.wait t.st = none := by
      cases hw' : A.wait t.st with
      | none => rfl
      | some _ => exact absurd (hsl _ _ hpt (by rw [hw']; simp)) hnf
    obtain ⟨g, l, es, hmv, -, hl⟩ := step_mv hcls hs ht hr hwt (by rw [hpt]; simp)
    obtain ⟨t', ht'⟩ := thr_some hl
    rw [ht', Option.map_some, Option.some.injEq] at hl
    -- no worker joined: `exited` is the count, in thread 0's view too
    have hJ : nJ P ps = 0 := sumTo_zero fun i hi ↦ by
      by_cases h0 : i = 0
      · simp [h0]
      · obtain ⟨ti, pi, hti, hpi, hfi⟩ := hm d i (by omega) hi hi
        obtain ⟨-, hsti⟩ := thr_ls hthr hti
        have : ps i = pi := by have := (hph i hi).1; rw [← hsti, hpi] at this; exact (Option.some.inj this).symm
        simp only [h0, ↓reduceIte, this, (Ph.free_cls (n := P.n) hfi).2.1, Bool.toNat_false]
    have hex : W R (r.s (K + m + d)) P.exi = j := by
      have := hP.bal; have := hP.wait j hp0; omega
    have hv := pub_wd hL hP hT (by rw [hp0]; simp) (a := P.exi) fun x ↦ Site.trk_exi
    have hst : t.st = ls 0 := (thr_ls hthr ht).2
    obtain ⟨-, -, h | ⟨h, -⟩⟩ := hcls.ev _ _ _ _ _ _ _ _ hpt hmv
    · refine ⟨t, t', ht, ht', ?_⟩
      rw [hl]
      refine hdec _ _ _ _ _ _ _ _ hpt hmv h hnf (by simp) fun j' hj ↦ ?_
      cases hj
      exact hv.trans hex
    · exact absurd (by rw [hl]; exact h) (hno _ t' ht')
  -- a measure that falls at each of thread 0's steps and never grows: a contradiction
  let mu0 : Nat → Nat := fun d ↦ (((r.s (K + m + d)).thr 0).map fun t ↦ μ t.st).getD 0
  suffices hr : ∃ k, 0 ≤ k ∧ False by obtain ⟨_, -, h⟩ := hr; exact h
  refine reach (fun d ↦ (0, 0, 0, mu0 d)) (fun _ ↦ False)
    (fun d ↦ r.who (K + m + d) = 0 ∧ Step A 0 (r.s (K + m + d)) (r.s (K + m + d + 1)))
    (fun d _ _ ↦ ?_) (fun d _ hb _ ↦ ?_) (fun n _ ↦ ?_) 0
  · obtain ⟨t, ht, -⟩ := hK (m + d)
    rw [← Nat.add_assoc] at ht
    rcases r.next (K + m + d) with hs | hfl | ⟨-, -, he⟩
    · by_cases hw : r.who (K + m + d) = 0
      · obtain ⟨t, t', ht, ht', hlt⟩ := hstep d hw (hw ▸ hs)
        refine .inr (lx_4 ?_)
        simp only [mu0, show K + m + (d + 1) = K + m + d + 1 by omega, ht, ht', Option.map_some,
          Option.getD_some]
        exact hlt
      · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hw) ht
        refine .inl ?_
        simp only [mu0, show K + m + (d + 1) = K + m + d + 1 by omega, ht, ht', Option.map_some,
          Option.getD_some, hst]
    · refine .inl ?_
      simp only [mu0, show K + m + (d + 1) = K + m + d + 1 by omega, (flush_shape hfl).1]
    · refine .inl ?_
      simp only [mu0, show K + m + (d + 1) = K + m + d + 1 by omega, he]
  · obtain ⟨t, t', ht, ht', hlt⟩ := hstep d hb.1 hb.2
    refine lx_4 ?_
    simp only [mu0, show K + m + (d + 1) = K + m + d + 1 by omega, ht, ht', Option.map_some, Option.getD_some]
    exact hlt
  · obtain ⟨t, ht, hpt⟩ := hK (m + n)
    rw [← Nat.add_assoc] at ht
    obtain ⟨k, hk, hwk, hs⟩ := steps_again hf hmo ht hpt (by simp [Ph.free]) fun k t' ht' hr hb ↦ hen k 0 t' ht' hr hb
    refine ⟨k - (K + m), by omega, ?_⟩
    rw [show K + m + (k - (K + m)) = k by omega]
    exact ⟨hwk, hs⟩

end ProverAsm.Threads.Inv.Gen
