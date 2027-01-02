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
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop}

/-- **An awake thread whose futex wait would not sleep moves**: a buffered step, a step on memory (a woken one's
return among them), or a spawn. -/
theorem step_run {S S' : Sys L M B G} {i : Nat} {t : Thr L} (h : Step A i S S') (ht : S.thr i = some t)
    (hr : ∀ a, t.mode ≠ .asleep a) (hw : ∀ a v, A.wait t.st = some (a, v) → A.word S.mem a ≠ v) :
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
  | sleep ht' _ _ hw' hv =>
    rw [ht] at ht'; cases ht'; exact absurd hv (hw _ _ hw')
  | wake W R ht' _ hb _ hmv hv =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inl ⟨_, _, _, hb, hmv, ⟨fun j _ ↦ rfl, .inr ⟨hb, hv.symm, hb⟩⟩, by simp⟩)
  | spurious ht' ha =>
    rw [ht] at ht'; cases ht'; exact absurd ha (hr _)
  | resume ht' _ hb hmv hv =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inl ⟨_, _, _, hb, hmv, ⟨fun j hj ↦ by simp [Sys.set, hj], .inr ⟨hb, hv.symm, by simp [Sys.set]⟩⟩,
      by simp [Sys.set]⟩)
  | spawn j ht' _ _ _ hs =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inr ⟨_, _, _, _, hs⟩)

/-- **An awake thread that spawns nothing, whose futex wait would not sleep, moves**: a step on its view (memory,
with its buffer empty, for a step on memory). -/
theorem step_mv {S S' : Sys L M B G} {i : Nat} {t : Thr L} (h : Step A i S S')
    (ht : S.thr i = some t) (hr : ∀ a, t.mode ≠ .asleep a)
    (hw : ∀ a v, A.wait t.st = some (a, v) → A.word S.mem a ≠ v)
    (hsp : ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) :
    ∃ g l es, Moves A t.tb S.lib (t.st, S.view A i) g (l, es) ∧ SD A S S' i t.st g es ∧
      (S'.thr i).map Thr.st = some l := by
  rcases step_run h ht hr hw with ⟨g, l, es, -, hmv, hsd, hl⟩ | ⟨g, l, es, hb, hmv, hsd, hl⟩ | ⟨g, l, m, o, hs⟩
  · exact ⟨g, l, es, hmv, hsd, hl⟩
  · have hv : S.view A i = S.mem := by simp [Sys.view, hb, Arch.view]
    exact ⟨g, l, es, by rw [hv]; exact hmv, hsd, hl⟩
  · exact absurd hs (hsp _ _ _ _)

/-- The invariant's private bytes (`Priv` reads the state only). -/
theorem inv_priv {S : Sys L M B G} (hI : Inv A R C P V Prog Post Lo St S) : Priv A R C P S := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, hpr, -⟩ := hI
  exact hpr

/-- **At a state of the invariant, each thread's view agrees with its state's copy on its private bytes.** -/
theorem inv_sm {S : Sys L M B G} (hI : Inv A R C P V Prog Post Lo St S) {i : Nat} {t : Thr L}
    (ht : S.thr i = some t) : SmAg R C t.tb (S.view A i) t.st := by
  obtain ⟨_, _, _, ms, _, _, hthr, -, -, -, -, -, hpr, -⟩ := hI
  have hi : i < P.T := Classical.byContradiction fun h ↦ by have := hthr i; rw [ht] at this; simp [h] at this
  exact hpr.sm i hi t ht

/-- **At a state of the invariant, each thread's view has the read-only values** (`HeldOk.ro`). -/
theorem inv_ro (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {S : Sys L M B G} (hI : Inv A R C P V Prog Post Lo St S) :
    ∀ i < P.T, RoAg R C C.roA (S.view A i) := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hh, -⟩ := hI
  exact fun i hi ↦ hh.ro_view hL hcls hi

/-- **The measure of the moves that stay at a phase**: such a move lowers `μ`, but a free worker's, and the wait's
while `exited` in the view is not yet its count (the claims' termination, the loops' bounds). -/
def Dec (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (μ : L → Nat) : Prop :=
  ∀ tb g s m g' l es p, C.ph s = some p → SmAg R C tb m s → RoAg R C (C.roOf p) m →
    Moves A tb g (s, m) g' (l, es) → C.ph l = some p → ¬ p.free → p ≠ .out → (∀ j, p = .wait j → wd (R.byte m) P.exi = j) → μ l < μ s

/-- **The claims' measure**: a claim's step, not back in `drain`, to no phase, lowers `μ` (the claims'
termination), but a step of a claim that holds no guarded byte and owes no wake while some shared word runs in its
view (a `Once` waiter's loop). -/
def DecC (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site)
    (Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop) (μ : L → Nat) : Prop :=
  ∀ c tb k g s m g' l es H fl, Prog c tb k s m H fl → C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) →
    C.ph l = none → μ l < μ s ∨ ((∀ j < P.ns, ∀ x, (P.sh j).g x → ¬ H x) ∧ (∀ a, ¬ C.pw s a) ∧
      ∃ j < P.ns, ¬ (P.sh j).inc ((P.sh j).v (R.byte m)) ∧ ¬ (P.sh j).done ((P.sh j).v (R.byte m)))

/-- **No shared word runs** in `m`: each is not begun or complete. -/
def NoRun (R : Rd M B) (P : Site) (m : M) : Prop :=
  ∀ j < P.ns, (P.sh j).inc ((P.sh j).v (R.byte m)) ∨ (P.sh j).done ((P.sh j).v (R.byte m))

/-- No shared word runs, in memory and in each thread's view. -/
def NoRunS (A : Arch L M B G) (R : Rd M B) (P : Site) (S : Sys L M B G) : Prop :=
  NoRun R P S.mem ∧ ∀ i < P.T, NoRun R P (S.view A i)

theorem DecC.lt {μ : L → Nat} (h : DecC A R C P Prog μ) {c : Nat} {tb : BitVec 64} {k g s m g' l es H fl}
    (hp : Prog c tb k s m H fl) (htk : C.ph s ≠ some .take) (hmv : Moves A tb g (s, m) g' (l, es))
    (hl : C.ph l = none) (hnr : NoRun R P m) : μ l < μ s :=
  (h c tb k g s m g' l es H fl hp htk hmv hl).resolve_right fun ⟨_, _, j, hj, h1, h2⟩ ↦ (hnr j hj).elim h1 h2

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

/-- The phase a thread's state is read at, in a claim (at no phase) `claim 0`: the measures' reading. -/
def phD (C : Cls L) (s : L) : Ph := (C.ph s).getD (.claim 0)

/-- **Thread 0's measure**: its phase's rank, the counter's room while in `drain`, the place in a round, `μ`. -/
def rho0 (R : Rd M B) (C : Cls L) (P : Site) (μ : L → Nat) (S : Sys L M B G) : Nat × Nat × Nat × Nat :=
  match S.thr 0 with
  | some t => ((phD C t.st).rk, if (phD C t.st).lp then Bd P - W R S P.ctr else 0, (phD C t.st).sb, μ t.st)
  | none => (0, 0, 0, 0)

theorem rho0_at {μ : L → Nat} {S : Sys L M B G} {s : L} {p : Ph} (h : (S.thr 0).map Thr.st = some s)
    (hp : phD C s = p) :
    rho0 R C P μ S = (p.rk, if p.lp then Bd P - W R S P.ctr else 0, p.sb, μ s) := by
  obtain ⟨t, ht⟩ := thr_some h
  rw [ht, Option.map_some, Option.some.injEq] at h
  subst h hp
  simp only [rho0, ht]

theorem rho0_of {μ : L → Nat} {S : Sys L M B G} {s : L} {p : Ph} (h : (S.thr 0).map Thr.st = some s)
    (hp : C.ph s = some p) :
    rho0 R C P μ S = (p.rk, if p.lp then Bd P - W R S P.ctr else 0, p.sb, μ s) :=
  rho0_at h (by simp [phD, hp])

/-- Thread 0 in a claim, at no phase: `claim 0`'s rank, room and place. -/
theorem rho0_none {μ : L → Nat} {S : Sys L M B G} {s : L} (h : (S.thr 0).map Thr.st = some s)
    (hn : C.ph s = none) : rho0 R C P μ S = (2, Bd P - W R S P.ctr, 1, μ s) := by
  rw [rho0_at h (p := .claim 0) (by simp [phD, hn])]
  simp only [Ph.rk, Ph.lp, Ph.sb, ↓reduceIte]

/-- **Thread 0's measure does not grow** while its state stays and, in `drain`, the counter does not fall. -/
theorem rho0_mono {μ : L → Nat} {S S' : Sys L M B G} (hs : (S'.thr 0).map Thr.st = (S.thr 0).map Thr.st)
    (hc : ∀ t, S.thr 0 = some t → (phD C t.st).lp = true → W R S P.ctr ≤ W R S' P.ctr) :
    rho0 R C P μ S' = rho0 R C P μ S ∨ Lx (rho0 R C P μ S') (rho0 R C P μ S) := by
  cases h : S.thr 0 with
  | none =>
    rw [h] at hs
    cases h' : S'.thr 0 with
    | none => exact .inl (by simp only [rho0, h, h'])
    | some _ => rw [h'] at hs; cases hs
  | some t =>
    rw [h] at hs
    obtain ⟨t', ht', hst⟩ := thr_st (S := S) (S' := S') (j := 0) (by rw [h]; exact hs) h
    rw [rho0_at (by rw [ht']; rfl) rfl, rho0_at (by rw [h]; rfl) rfl, hst]
    by_cases hlp : (phD C t.st).lp = true
    · simp only [hlp, ↓reduceIte]
      rcases Nat.lt_or_eq_of_le (Nat.sub_le_sub_left (hc t h hlp) (Bd P)) with h' | h'
      · exact .inr (lx_2 h')
      · rw [h']; exact .inl rfl
    · simp only [hlp, Bool.false_eq_true, ↓reduceIte, true_or]

/-- Thread 0 stands at the dispatcher's phases: before the opening's stores, or after the publication. -/
theorem body_p0 {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) :
    (ps 0).disp ∨ ∃ k, ps 0 = .st k := by
  rcases hbody with ⟨hp, -⟩ | hp
  · rcases hp.p0 with ⟨k, -, h⟩ | h
    · exact .inr ⟨k, h⟩
    · exact .inl (by rw [h]; rfl)
  · exact .inl hp.p0

/-- **Thread 0's move at a phase lowers its measure**, or takes it to its wait. -/
theorem rho0_step (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) {μ : L → Nat} (hdec : Dec A R C P μ)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hT : 0 < P.T)
    {s : L} (h0 : (S.thr 0).map Thr.st = some s) (hph0 : C.ph s = some (ps 0)) (hwk : C.wk s = false)
    {tb : BitVec 64} {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' 0 s g es)
    (hmv : Moves A tb g0 (s, S.view A 0) g (l, es)) (hsm : SmAg R C tb (S.view A 0) s) (hro : RoAg R C C.roA (S.view A 0))
    (hl : (S'.thr 0).map Thr.st = some l) (hnw : ∀ j, ps 0 ≠ .wait j) (hno : ps 0 ≠ .out) :
    Lx (rho0 R C P μ S') (rho0 R C P μ S) ∨ ∃ j, C.ph l = some (.wait j) := by
  rw [rho0_of h0 hph0]
  have hev := hcls.ev tb g0 s (S.view A 0) g l es (ps 0) hph0 hsm (hcls.roAg hro) hmv
  have hd0 := body_p0 hbody
  have hnf : ¬ (ps 0).free := by
    rcases hd0 with h' | ⟨k, h'⟩
    · revert h'; generalize ps 0 = p; cases p <;> simp [Ph.free, Ph.disp]
    · rw [h']; simp [Ph.free]
  have hd : C.ph l = some (ps 0) → μ l < μ s := fun hl' ↦
    hdec tb g0 s (S.view A 0) g l es (ps 0) hph0 hsm (hcls.roAg hro) hmv hl' hnf hno fun j h ↦ absurd h (hnw j)
  have hP : (ps 0).lp → Pub A R C P V Prog Post Hb fl S ps ls jc := fun h ↦ by
    rcases hbody with ⟨hp, -⟩ | hp
    · rcases hp.p0 with ⟨k, -, h'⟩ | h' <;> rw [h'] at h <;> cases h
    · exact hp
  have hroom : (ps 0).lp → Bd P - W R S' P.ctr ≤ Bd P - W R S P.ctr := fun h ↦ by
    exact Nat.sub_le_sub_left (ctr_sd hL hok hcls (hP h) hT hph0 hsd hmv hsm hro hno) _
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
    obtain ⟨-, ⟨h, -⟩ | ⟨h, hd', hs⟩ | ⟨-, -, h⟩⟩ := hev
    · refine .inl ?_
      rw [rho0_of hl h]
      simp only [Ph.lp, ↓reduceIte]
      exact lx_24 (hroom rfl) (hd h)
    rotate_left
    · -- a load of the counter past the tasks: to the close, a lower rank
      simp only [hwk, Bool.false_eq_true, ↓reduceIte] at h
      exact .inl (by rw [rho0_of hl h]; exact lx_1 (by simp only [Ph.rk]; omega))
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
      rw [rho0_none hl h]
      simp only [Ph.lp, Ph.sb, Ph.rk, ↓reduceIte]
      exact lx_23 (hroom rfl) (by omega)
    · simp only [hwk, Bool.false_eq_true, ↓reduceIte] at h
      exact .inl (by rw [rho0_of hl h]; exact lx_1 (by simp only [Ph.rk]; omega))
  | claim c => exact hev.elim
  | close =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact .inl (by rw [rho0_of hl h]; simp only [Ph.lp, Bool.false_eq_true, ↓reduceIte]; exact lx_4 (hd h))
    · exact .inr ⟨_, h⟩
  | wait j => exact absurd rfl (hnw j)
  | out => exact absurd rfl hno
  | start | idle | gated | exit => rcases hd0 with h | ⟨k, h⟩ <;> cases h

/-- **Thread 0's step in a claim lowers its measure**: not back in `drain`, it stays at no phase with `μ` lower
(`DecC`, no word running), or reaches `take`; the counter does not fall. -/
theorem rho0_claim (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    {μ : L → Nat} (hdc : DecC A R C P Prog μ) {S S' : Sys L M B G} (hnr : NoRun R P (S.view A 0))
    {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hlc : Lc S.lib) (hT : 0 < P.T) {c : Nat} (hp : ps 0 = .claim c) {t : Thr L} (ht : S.thr 0 = some t)
    (htk : C.ph t.st ≠ some .take) {g : G} {l : L} {es : List B} (hsd : SD A S S' 0 t.st g es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A 0) g (l, es)) (hsm : SmAg R C t.tb (S.view A 0) t.st) (hro : RoAg R C C.roA (S.view A 0))
    (hl : (S'.thr 0).map Thr.st = some l) :
    Lx (rho0 R C P μ S') (rho0 R C P μ S) := by
  have hprog := claim_prog hP hT hp ht
  have hn : C.ph t.st = none := (hC.noPh _ _ _ _ _ _ _ hprog).resolve_right htk
  obtain ⟨-, -, hph', -⟩ := hC.step c t.tb (ls 0) S.lib t.st (S.view A 0) g l es _ _ hprog htk hmv hlc
  have hroom : Bd P - W R S' P.ctr ≤ Bd P - W R S P.ctr :=
    Nat.sub_le_sub_left (ctr_mv hL hok hcls hC hthr hph hms hP hlc hT ht (hC.not_out hprog) hsd hmv hsm hro
      fun h ↦ absurd h (by rw [hp]; simp)) _
  rw [rho0_none (S := S) (by rw [ht]; rfl) hn]
  rcases hph' with hn' | hk'
  · rw [rho0_none hl hn']; exact lx_24 hroom (hdc.lt hprog htk hmv hn' hnr)
  · rw [rho0_of hl hk']; simp only [Ph.rk, Ph.lp, Ph.sb, ↓reduceIte]; exact lx_23 hroom (by omega)

/-- **Thread 0's step from a state of the invariant lowers its measure**, or takes it to its wait: at a phase
(`rho0_step`), in a claim (`rho0_claim`), back in `drain` settled at `take`. -/
theorem rho0_mv (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    {μ : L → Nat} (hdec : Dec A R C P μ) (hdc : DecC A R C P Prog μ) {S S' : Sys L M B G} {ls ms : Nat → L}
    {ps : Nat → Ph} {jc : Nat → Nat} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hlc : Lc S.lib)
    (hnr : NoRun R P (S.view A 0))
    (hT : 0 < P.T) {t : Thr L} (ht : S.thr 0 = some t) (hnw : ∀ j, C.ph t.st ≠ some (.wait j))
    (hno : C.ph t.st ≠ some .out) {g : G} {l : L} {es : List B} (hsd : SD A S S' 0 t.st g es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A 0) g (l, es)) (hsm : SmAg R C t.tb (S.view A 0) t.st) (hro : RoAg R C C.roA (S.view A 0))
    (hl : (S'.thr 0).map Thr.st = some l) :
    Lx (rho0 R C P μ S') (rho0 R C P μ S) ∨ ∃ j, C.ph l = some (.wait j) := by
  have h0 : (S.thr 0).map Thr.st = some t.st := by rw [ht]; rfl
  have hs0 : ps 0 ≠ .start := fun h ↦ start_ne0 hbody h rfl
  rcases thr_cases hthr hph hms hbody hT ht with ⟨c, hp, hP, hprog⟩ | hs | ⟨hnc, hph', hls, -⟩
  · by_cases htk : C.ph t.st = some .take
    · obtain ⟨hk, hpost⟩ := hC.done c _ _ _ _ _ _ hprog htk
      exact rho0_step hL hok hcls hdec (.inr (pub_settle hC hP hT hp hk hpost)) hT h0
        (by rw [upd_same]; exact htk) (by rw [hk.2, (hph 0 hT hs0).2]; rfl) hsd hmv hsm hro hl
        (by rw [upd_same]; simp) (by rw [upd_same]; simp)
    · exact .inl (rho0_claim hL hok hcls hC hdc hnr hthr hph hms hP hlc hT hp ht htk hsd hmv hsm hro hl)
  · exact absurd hs hs0
  · exact rho0_step hL hok hcls hdec hbody hT h0 hph' (by rw [hls, (hph 0 hT hs0).2]; rfl) hsd hmv hsm hro hl
      (fun j h ↦ hnw j (by rw [hph', h])) (fun h ↦ hno (by rw [hph', h]))

/-- **Another thread's move, or a flush, does not raise thread 0's measure**: thread 0 stays, and in `drain` the
counter does not fall. -/
theorem rho0_other (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    {μ : L → Nat} {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hlc : Lc S.lib)
    (hsf : StF A R C P S ps)
    (hpr : Priv A R C P S) (hrv : ∀ i < P.T, RoAg R C C.roA (S.view A i)) (hT : 0 < P.T)
    {i : Nat} (h : Flush A i S S' ∨ (Step A i S S' ∧ i ≠ 0 ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    rho0 R C P μ S' = rho0 R C P μ S ∨ Lx (rho0 R C P μ S') (rho0 R C P μ S) := by
  have hs : (S'.thr 0).map Thr.st = (S.thr 0).map Thr.st := by
    rcases h with hf | ⟨hs, hi, -⟩
    · rw [(flush_shape hf).1]
    · have h0 : (S.thr 0).map Thr.st = some (ms 0) := by rw [hthr 0]; simp [hT]
      obtain ⟨t, ht⟩ := thr_some h0
      obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hi) ht
      rw [ht', ht, Option.map_some, Option.map_some, hst]
  refine rho0_mono hs fun t ht hlp ↦ ?_
  rcases hbody with ⟨hpre, hz⟩ | hP
  · -- before the publication thread 0 is before its opening's stores or at the bump: not in `drain`
    rcases thr_cases (Prog := Prog) (Post := Post) (Hb := Hb) (fl := fl) hthr hph hms (.inl ⟨hpre, hz⟩) hT ht with
      ⟨c, hp, -⟩ | hs | ⟨-, hph', -⟩
    · exact absurd hp (pre_nc hpre hT c)
    · exact absurd rfl (start_ne0 (Prog := Prog) (Post := Post) (Hb := Hb) (fl := fl) (.inl ⟨hpre, hz⟩) hs)
    · simp only [phD, hph', Option.getD_some] at hlp
      rcases hpre.p0 with ⟨k, -, h'⟩ | h' <;> rw [h'] at hlp <;> cases hlp
  · exact ctr_move hL hok hcls hC hthr hbT hph hms hP hsf hpr hrv hlc (h.imp id fun ⟨hs, _, hno⟩ ↦ ⟨hs, hno⟩)

/-- Thread 0 stands at its wait. -/
def AtWait (C : Cls L) (S : Sys L M B G) : Prop := ∃ j t, S.thr 0 = some t ∧ C.ph t.st = some (.wait j)

/-- **A thread of the invariant at no free worker's phase is awake, and its futex wait would not sleep**, while no
shared word runs: at a phase by `Modes` and `hsl`; in a claim it waits only on a word's value one sleeps on, which is
running (`Claims.wait`, `ShOk.qr`). -/
theorem thr_run (hC : Claims A R C P V Prog Post Lc Lo) (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free)
    {S : Sys L M B G} (hmo : Modes C S) (hnr : NoRun R P S.mem) {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hi : i < P.T) (hns : ps i ≠ .start) {t : Thr L} (ht : S.thr i = some t)
    (hnf : ∀ p, C.ph t.st = some p → ¬ p.free) :
    (∀ a, t.mode ≠ .asleep a) ∧ ∀ a v, A.wait t.st = some (a, v) → A.word S.mem a ≠ v := by
  refine ⟨hmo.awake ht hnf, fun a v hw hv ↦ ?_⟩
  rcases thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hph', -⟩
  · rcases hC.noPh _ _ _ _ _ _ _ hprog with hn | hk
    · obtain ⟨-, ⟨j, hj, rfl, hq⟩, -⟩ := hC.wait _ _ _ _ _ _ _ hprog (by rw [hn]; simp) a v hw
      rw [hC.word j hj] at hv
      obtain ⟨h1, h2⟩ := hC.sh.qr j hj v hq
      rw [← hv] at h1 h2
      exact (hnr j hj).elim h1 h2
    · exact hnf _ hk (hsl _ _ hk (by rw [hw]; simp))
  · exact hns hs
  · exact hnf _ hph' (hsl _ _ hph' (by rw [hw]; simp))

/-- **A thread of the invariant in a claim is at no free worker's phase**, nor at a phase outside its own. -/
theorem thr_nf (hC : Claims A R C P V Prog Post Lc Lo) {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t) (hf : ¬ (ps i).free) : ∀ p, C.ph t.st = some p → ¬ p.free := by
  intro p hp
  rcases thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hph', -⟩
  · rcases hC.noPh _ _ _ _ _ _ _ hprog with hn | hk
    · rw [hn] at hp; cases hp
    · rw [hk] at hp; cases hp; simp [Ph.free]
  · exact absurd (by rw [hs]; rfl) hf
  · rw [hph'] at hp; cases hp; exact hf

/-- **Thread 0 reaches its wait**, in a fair run along which the invariant holds, thread 0 is never at `out`, only
free workers sleep, no shared word runs, and an awake thread with an empty buffer can step. -/
theorem reach_wait (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    (hSt : Starts A R C P V Prog Post Lo St Lc) {μ : L → Nat} (hdec : Dec A R C P μ) (hdc : DecC A R C P Prog μ)
    (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) (hT : 0 < P.T) {r : Run A} (hf : r.Fair)
    (hinv : ∀ k, Inv A R C P V Prog Post Lo St (r.s k) ∧ Lc (r.s k).lib) (hmo : ∀ k, Modes C (r.s k))
    (hnr : ∀ k, NoRunS A R P (r.s k))
    (hen : ∀ k i t, (r.s k).thr i = some t → (∀ a, t.mode ≠ .asleep a) → (r.s k).buf i = [] →
      ∃ S', Step A i (r.s k) S')
    (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out) (n : Nat) :
    ∃ k, n ≤ k ∧ AtWait C (r.s k) := by
  -- thread 0 at each moment: at no free worker's phase, awake, its futex wait not sleeping
  have h0 : ∀ k, ∃ t, (r.s k).thr 0 = some t ∧ (∀ p, C.ph t.st = some p → ¬ p.free) ∧
      (∀ a, t.mode ≠ .asleep a) ∧ ∀ a v, A.wait t.st = some (a, v) → A.word (r.s k).mem a ≠ v := fun k ↦ by
    obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hbody, -⟩ := (hinv k).1
    obtain ⟨t, ht⟩ := thr_some (s := ms 0) (by rw [hthr 0]; simp [hT])
    have hnf0 : ¬ (ps 0).free := by
      rcases body_p0 hbody with h' | ⟨k, h'⟩
      · revert h'; generalize ps 0 = p; cases p <;> simp [Ph.free, Ph.disp]
      · rw [h']; simp [Ph.free]
    have hnf := thr_nf hC hthr hph hms hbody hT ht hnf0
    exact ⟨t, ht, hnf, thr_run hC hsl (hmo k) (hnr k).1 hthr hph hms hbody hT (fun h ↦ start_ne0 hbody h rfl) ht hnf⟩
  -- thread 0's step lowers its measure or takes it to its wait
  have hstep : ∀ k, ¬ AtWait C (r.s k) → r.who k = 0 → Step A 0 (r.s k) (r.s (k + 1)) →
      Lx (rho0 R C P μ (r.s (k + 1))) (rho0 R C P μ (r.s k)) ∨ AtWait C (r.s (k + 1)) := by
    intro k hw _ hs
    obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hbody, -⟩ := (hinv k).1
    obtain ⟨t, ht, -, hr, hwt⟩ := h0 k
    have hsp := (thr_moves hC hcls hthr hph hms hbody (hinv k).2 hT ht
      fun h ↦ absurd rfl (start_ne0 hbody h)).2 (r.s k).mem
    obtain ⟨g, l, es, hmv, hsd, hl⟩ := step_mv hs ht hr hwt hsp
    rcases rho0_mv hL hok hcls hC hdec hdc hthr hph hms hbody (hinv k).2 ((hnr k).2 0 hT) hT ht
        (fun j h ↦ hw ⟨j, t, ht, h⟩)
        (hno k t ht) hsd hmv (inv_sm (hinv k).1 ht) (inv_ro hL hcls (hinv k).1 0 hT) hl with h | ⟨j, h⟩
    · exact .inl h
    · obtain ⟨t', ht'⟩ := thr_some hl
      rw [ht', Option.map_some, Option.some.injEq] at hl
      exact .inr ⟨j, t', ht', by rw [hl]; exact h⟩
  refine reach (fun k ↦ rho0 R C P μ (r.s k)) (fun k ↦ AtWait C (r.s k))
    (fun k ↦ r.who k = 0 ∧ Step A 0 (r.s k) (r.s (k + 1))) (fun k hw hw' ↦ ?_)
    (fun k hw hb hw' ↦ (hstep k hw hb.1 hb.2).resolve_right hw') (fun m _ ↦ ?_) n
  · obtain ⟨Hb, fl, ls, ms, ps, jc, hIw⟩ := (hinv k).1
    obtain ⟨hthr, hbT, hph, hms, hbody, -⟩ := id hIw
    have hsf := hSt.stF hIw (hinv k).2
    rcases r.next k with hs | hfl | ⟨-, -, he⟩
    · by_cases hw0 : r.who k = 0
      · exact .inr ((hstep k hw hw0 (hw0 ▸ hs)).resolve_right hw')
      · refine rho0_other hL hok hcls hC hthr hbT hph hms hbody (hinv k).2 hsf (inv_priv (hinv k).1)
          (inv_ro hL hcls (hinv k).1) hT
          (.inr ⟨hs, hw0, fun t ht ho ↦ ?_⟩)
        exact inv_no_out hC hSt (hinv k).1 hw0 ht ho
    · exact rho0_other hL hok hcls hC hthr hbT hph hms hbody (hinv k).2 hsf (inv_priv (hinv k).1)
        (inv_ro hL hcls (hinv k).1) hT (.inl hfl)
    · rw [he]; exact .inl rfl
  · obtain ⟨t, ht, hnf, -, -⟩ := h0 m
    obtain ⟨k, hk, hwk, hs⟩ := steps_again hf hmo ht hnf fun k t' ht' hr hb ↦ hen k 0 t' ht' hr hb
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
  | some t => (0, Bd P - W R S P.ctr, (phD C t.st).sbw, μ t.st)
  | none => (0, 0, 0, 0)

theorem rhoW_at {μ : L → Nat} {i : Nat} {S : Sys L M B G} {s : L} (h : (S.thr i).map Thr.st = some s) :
    rhoW R C P μ i S = (0, Bd P - W R S P.ctr, (phD C s).sbw, μ s) := by
  obtain ⟨t, ht⟩ := thr_some h
  rw [ht, Option.map_some, Option.some.injEq] at h
  subst h
  simp only [rhoW, ht]

theorem rhoW_of {μ : L → Nat} {i : Nat} {S : Sys L M B G} {s : L} {p : Ph} (h : (S.thr i).map Thr.st = some s)
    (hp : C.ph s = some p) : rhoW R C P μ i S = (0, Bd P - W R S P.ctr, p.sbw, μ s) := by
  rw [rhoW_at h]; simp [phD, hp]

theorem rhoW_none {μ : L → Nat} {i : Nat} {S : Sys L M B G} {s : L} (h : (S.thr i).map Thr.st = some s)
    (hn : C.ph s = none) : rhoW R C P μ i S = (0, Bd P - W R S P.ctr, 2, μ s) := by
  rw [rhoW_at h]; simp [phD, hn, Ph.sbw]

/-- **A joined worker's move at a phase lowers its measure**, or frees it. -/
theorem rhoW_step (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) {μ : L → Nat} (hdec : Dec A R C P μ)
    {S S' : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) {s : L}
    (hs0 : (S.thr i).map Thr.st = some s) (hphi : C.ph s = some (ps i)) (hwk : C.wk s = true)
    {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hsd : SD A S S' i s g es) (hmv : Moves A tb g0 (s, S.view A i) g (l, es)) (hsm : SmAg R C tb (S.view A i) s) (hro : RoAg R C C.roA (S.view A i))
    (hl : (S'.thr i).map Thr.st = some l) (hnf : ¬ (ps i).free) :
    Lx (rhoW R C P μ i S') (rhoW R C P μ i S) ∨ ∃ p', C.ph l = some p' ∧ p'.free := by
  have hw := hP.pw i h1 hi
  have hno : ps i ≠ .out := fun h ↦ by rw [h] at hw; cases hw
  rw [rhoW_of hs0 hphi]
  have hev := hcls.ev tb g0 s (S.view A i) g l es (ps i) hphi hsm (hcls.roAg hro) hmv
  have hd : C.ph l = some (ps i) → μ l < μ s := fun hl' ↦
    hdec tb g0 s (S.view A i) g l es (ps i) hphi hsm (hcls.roAg hro) hmv hl' hnf hno fun j h ↦ by rw [h] at hw; cases hw
  have hroom : Bd P - W R S' P.ctr ≤ Bd P - W R S P.ctr :=
    Nat.sub_le_sub_left (ctr_sd hL hok hcls hP hi hphi hsd hmv hsm hro hno) _
  generalize hp : ps i = p at hev hno hd hnf hw
  cases p with
  | take =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, hd', hs⟩ | ⟨-, -, h⟩⟩ := hev
    · exact .inl (by rw [rhoW_of hl h]; exact lx_24 hroom (hd h))
    rotate_left
    · -- a load of the counter past the tasks: to the exit, a lower place in the join
      simp only [hwk, ↓reduceIte] at h
      exact .inl (by rw [rhoW_of hl h]; exact lx_23 hroom (by simp only [Ph.sbw]; omega))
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
    · exact .inl (by rw [rhoW_none hl h]; exact lx_23 hroom (by simp only [Ph.sbw]; omega))
    · simp only [hwk, ↓reduceIte] at h
      exact .inl (by rw [rhoW_of hl h]; exact lx_23 hroom (by simp only [Ph.sbw]; omega))
  | claim c => exact hev.elim
  | exit =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hev
    · exact .inl (by rw [rhoW_of hl h]; exact lx_24 hroom (hd h))
    · exact .inr ⟨_, h, rfl⟩
  | start | idle | gated => exact absurd rfl hnf
  | st _ | bump | wake | close | wait _ | out => cases hw

/-- **A worker's step in a claim lowers its measure** (`rho0_claim`'s). -/
theorem rhoW_claim (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    {μ : L → Nat} (hdc : DecC A R C P Prog μ) {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hlc : Lc S.lib) {i : Nat} (hi : i < P.T) (hnr : NoRun R P (S.view A i)) {c : Nat} (hp : ps i = .claim c)
    {t : Thr L} (ht : S.thr i = some t)
    (htk : C.ph t.st ≠ some .take) {g : G} {l : L} {es : List B} (hsd : SD A S S' i t.st g es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A i) g (l, es)) (hsm : SmAg R C t.tb (S.view A i) t.st) (hro : RoAg R C C.roA (S.view A i))
    (hl : (S'.thr i).map Thr.st = some l) :
    Lx (rhoW R C P μ i S') (rhoW R C P μ i S) := by
  have hprog := claim_prog hP hi hp ht
  have hn : C.ph t.st = none := (hC.noPh _ _ _ _ _ _ _ hprog).resolve_right htk
  obtain ⟨-, -, hph', -⟩ := hC.step c t.tb (ls i) S.lib t.st (S.view A i) g l es _ _ hprog htk hmv hlc
  have hroom : Bd P - W R S' P.ctr ≤ Bd P - W R S P.ctr :=
    Nat.sub_le_sub_left (ctr_mv hL hok hcls hC hthr hph hms hP hlc hi ht (hC.not_out hprog) hsd hmv hsm hro
      fun h ↦ absurd h (by rw [hp]; simp)) _
  rw [rhoW_none (S := S) (by rw [ht]; rfl) hn]
  rcases hph' with hn' | hk'
  · rw [rhoW_none hl hn']; exact lx_24 hroom (hdc.lt hprog htk hmv hn' hnr)
  · rw [rhoW_of hl hk']; exact lx_23 hroom (by simp only [Ph.sbw]; omega)

/-- **A joined worker's step from a state of the invariant lowers its measure**, or frees it. -/
theorem rhoW_mv (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    {μ : L → Nat} (hdec : Dec A R C P μ) (hdc : DecC A R C P Prog μ) {S S' : Sys L M B G} {ls ms : Nat → L}
    {ps : Nat → Ph} {jc : Nat → Nat} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hlc : Lc S.lib) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) (hns : ps i ≠ .start) (hnr : NoRun R P (S.view A i))
    {t : Thr L} (ht : S.thr i = some t)
    (hnf : ∀ p, C.ph t.st = some p → ¬ p.free) {g : G} {l : L} {es : List B} (hsd : SD A S S' i t.st g es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A i) g (l, es)) (hsm : SmAg R C t.tb (S.view A i) t.st) (hro : RoAg R C C.roA (S.view A i))
    (hl : (S'.thr i).map Thr.st = some l) :
    Lx (rhoW R C P μ i S') (rhoW R C P μ i S) ∨ ∃ p', C.ph l = some p' ∧ p'.free := by
  have h0 : (S.thr i).map Thr.st = some t.st := by rw [ht]; rfl
  have hwk : C.wk (ls i) = true := by rw [(hph i hi hns).2]; simp; omega
  rcases thr_cases hthr hph hms (.inr hP) hi ht with ⟨c, hp, -, hprog⟩ | hs | ⟨-, hph', hls, -⟩
  · by_cases htk : C.ph t.st = some .take
    · obtain ⟨hk, hpost⟩ := hC.done c _ _ _ _ _ _ hprog htk
      exact rhoW_step hL hok hcls hdec (pub_settle hC hP hi hp hk hpost) h1 hi h0 (by rw [upd_same]; exact htk)
        (by rw [hk.2]; exact hwk) hsd hmv hsm hro hl (by rw [upd_same]; simp [Ph.free])
    · exact .inl (rhoW_claim hL hok hcls hC hdc hthr hph hms hP hlc hi hnr hp ht htk hsd hmv hsm hro hl)
  · exact absurd hs hns
  · exact rhoW_step hL hok hcls hdec hP h1 hi h0 hph' (by rw [hls]; exact hwk) hsd hmv hsm hro hl (hnf _ hph')

/-- **A free worker stays free once the entry word is closed** (thread 0 past its close). -/
theorem free_stay (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {S : Sys L M B G} {ls : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) (hcl : (ps 0).cl0) {i : Nat} (hi : i < P.T) {s : L}
    (hphi : C.ph s = some (ps i)) (hf : (ps i).free) {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hmv : Moves A tb g0 (s, S.view A i) g (l, es)) (hsm : SmAg R C tb (S.view A i) s) (hro : RoAg R C C.roA (S.view A i)) :
    ∃ p', C.ph l = some p' ∧ p'.free := by
  have hev := hcls.ev tb g0 s (S.view A i) g l es (ps i) hphi hsm (hcls.roAg hro) hmv
  have hnc : ¬ (ps i).bt := (Ph.free_cls (n := P.n) hf).2.2.2.2
  have hvw := pub_wd hL hP hi hnc (a := P.ent) fun x ↦ Site.trk_ent
  generalize hp : ps i = p at hev hf hvw
  cases p with
  | start => exact hev.elim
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
theorem rhoW_other (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
    {μ : L → Nat} {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i) (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hsf : StF A R C P S ps)
    (hpr : Priv A R C P S) (hrv : ∀ i < P.T, RoAg R C C.roA (S.view A i)) (hlc : Lc S.lib) {i j : Nat}
    (hi : i < P.T)
    (h : Flush A j S S' ∨ (Step A j S S' ∧ j ≠ i ∧ ∀ t, S.thr j = some t → C.ph t.st ≠ some .out)) :
    rhoW R C P μ i S' = rhoW R C P μ i S ∨ Lx (rhoW R C P μ i S') (rhoW R C P μ i S) := by
  have h0 : (S.thr i).map Thr.st = some (ms i) := by rw [hthr i]; simp [hi]
  obtain ⟨t, ht⟩ := thr_some h0
  have h0' : (S'.thr i).map Thr.st = some (ms i) := by
    rcases h with hf | ⟨hs, hji, -⟩
    · rw [(flush_shape hf).1]; exact h0
    · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hji) ht
      rw [ht', Option.map_some, hst, ← Option.map_some, ← ht, h0]
  rw [rhoW_at h0', rhoW_at h0]
  have hc := ctr_move hL hok hcls hC hthr hbT hph hms hP hsf hpr hrv hlc (h.imp id fun ⟨hs, _, hno⟩ ↦ ⟨hs, hno⟩)
  rcases Nat.lt_or_eq_of_le (Nat.sub_le_sub_left hc (Bd P)) with h' | h'
  · exact .inr (lx_2 h')
  · rw [h']; exact .inl rfl

/-- At thread 0's wait the invariant's body is `Pub`. -/
theorem wait_pub {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {j : Nat}
    (h : ps 0 = .wait j) : Pub A R C P V Prog Post Hb fl S ps ls jc := by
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
theorem wait_stays (hcls : Classified A R C P Lc Lw) (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free)
    {r : Run A} (hmo : ∀ k, Modes C (r.s k)) (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out)
    (hsm : ∀ k t, (r.s k).thr 0 = some t → SmAg R C t.tb ((r.s k).view A 0) t.st)
    (hro : ∀ k t, (r.s k).thr 0 = some t → RoAg R C C.roA ((r.s k).view A 0))
    {j k : Nat} (h : WaitAt C j (r.s k)) : WaitAt C j (r.s (k + 1)) := by
  obtain ⟨t, ht, hp⟩ := h
  rcases r.next k with hs | hfl | ⟨-, -, he⟩
  · by_cases hw : r.who k = 0
    · rw [hw] at hs
      have hnf : ¬ (Ph.wait j).free := by simp [Ph.free]
      have hr := (hmo k).awake ht fun p' hp' ↦ by rw [hp] at hp'; cases hp'; exact hnf
      have hwt : ∀ a v, A.wait t.st = some (a, v) → A.word (r.s k).mem a ≠ v := fun a v hw' ↦
        absurd (hsl _ _ hp (by rw [hw']; simp)) hnf
      obtain ⟨g, l, es, hmv, -, hl⟩ := step_mv hs ht hr hwt
        fun g l m o hs' ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hs') (by rw [hp]; simp)
      obtain ⟨t', ht'⟩ := thr_some hl
      rw [ht', Option.map_some, Option.some.injEq] at hl
      obtain ⟨-, -, h | ⟨h, -⟩⟩ := hcls.ev _ _ _ _ _ _ _ _ hp (hsm k t ht) (hcls.roAg (hro k t ht)) hmv
      · exact ⟨t', ht', by rw [hl]; exact h⟩
      · exact absurd (by rw [hl]; exact h) (hno (k + 1) t' ht')
    · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hw) ht
      exact ⟨t', ht', by rw [hst]; exact hp⟩
  · exact ⟨t, by rw [(flush_shape hfl).1]; exact ht, hp⟩
  · exact ⟨t, by rw [he]; exact ht, hp⟩

theorem wait_from (hcls : Classified A R C P Lc Lw) (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free)
    {r : Run A} (hmo : ∀ k, Modes C (r.s k)) (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out)
    (hsm : ∀ k t, (r.s k).thr 0 = some t → SmAg R C t.tb ((r.s k).view A 0) t.st)
    (hro : ∀ k t, (r.s k).thr 0 = some t → RoAg R C C.roA ((r.s k).view A 0))
    {j k : Nat} (h : WaitAt C j (r.s k)) : ∀ m, WaitAt C j (r.s (k + m))
  | 0 => h
  | m + 1 => wait_stays hcls hsl hmo hno hsm hro (wait_from hcls hsl hmo hno hsm hro h m)

/-- A thread's state that is in a claim is at no free worker's phase: a worker at a free phase is at its phase. -/
theorem free_ph (hC : Claims A R C P V Prog Post Lc Lo) {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hsf : StF A R C P S ps) {i : Nat}
    (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t) {p : Ph} (hp : C.ph t.st = some p) (hf : p.free) :
    ps i = p := by
  rcases thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hph', -⟩
  · exfalso
    rcases hC.noPh _ _ _ _ _ _ _ hprog with h | h <;> rw [h] at hp <;> cases hp
    exact absurd hf (by simp [Ph.free])
  · rw [(hsf i t hi hs ht).1] at hp; cases hp
  · rw [hph'] at hp; exact Option.some.inj hp

section
variable (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) (hC : Claims A R C P V Prog Post Lc Lo)
  (hSt : Starts A R C P V Prog Post Lo St Lc) {μ : L → Nat} (hdec : Dec A R C P μ) (hdc : DecC A R C P Prog μ)
  (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) {r : Run A} (hf : r.Fair)
  (hinv : ∀ k, Inv A R C P V Prog Post Lo St (r.s k) ∧ Lc (r.s k).lib) (hmo : ∀ k, Modes C (r.s k))
  (hnr : ∀ k, NoRunS A R P (r.s k))
  (hen : ∀ k i t, (r.s k).thr i = some t → (∀ a, t.mode ≠ .asleep a) → (r.s k).buf i = [] →
    ∃ S', Step A i (r.s k) S')
  (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out) {j K : Nat} (hK : ∀ m, WaitAt C j (r.s (K + m)))
include hL hok hcls hC hSt hsl hinv hmo hno hK

omit hL hok hcls hsl hmo hno in
/-- The invariant's parts at a moment from `K` on: thread 0 at its wait, `Pub`, the workers in their start with the
start predicate and `StF`. -/
theorem at_wait (m : Nat) : ∃ (Hb : Nat → BitVec 64 → Prop) (fl : Prop) (ls ms : Nat → L) (ps : Nat → Ph) (jc : Nat → Nat),
    (∀ i, ((r.s (K + m)).thr i).map Thr.st = if i < P.T then some (ms i) else none) ∧
    (∀ i, P.T ≤ i → (r.s (K + m)).buf i = []) ∧
    (∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0)) ∧
    (∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i) ∧
    ps 0 = .wait j ∧ Pub A R C P V Prog Post Hb fl (r.s (K + m)) ps ls jc ∧
    (∀ i < P.T, ps i = .start → St i Hb (r.s (K + m))) ∧ StF A R C P (r.s (K + m)) ps := by
  obtain ⟨Hb, fl, ls, ms, ps, jc, hIw⟩ := (hinv (K + m)).1
  have hsf := hSt.stF hIw (hinv (K + m)).2
  obtain ⟨hthr, hbT, hph, hms, hbody, -, -, -, hsts⟩ := hIw
  obtain ⟨t, ht, hp⟩ := hK m
  have hT : 0 < P.T := (thr_ls hthr ht).1
  have hp0 : ps 0 = .wait j := by
    rcases thr_cases hthr hph hms hbody hT ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hph', -⟩
    · exfalso; rcases hC.noPh _ _ _ _ _ _ _ hprog with h | h <;> rw [h] at hp <;> cases hp
    · exact absurd rfl (start_ne0 hbody hs)
    · rw [hph'] at hp; exact Option.some.inj hp
  exact ⟨Hb, fl, ls, ms, ps, jc, hthr, hbT, hph, hms, hp0, wait_pub hbody hp0, fun i hi hs ↦ (hsts i hi hs).1, hsf⟩

omit hok hsl hmo hno in
/-- **A free worker stays free** while thread 0 waits. -/
theorem free_next {i m : Nat} (h : FreeAt C i (r.s (K + m))) : FreeAt C i (r.s (K + m + 1)) := by
  obtain ⟨t, p, ht, hp, hfr⟩ := h
  obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hp0, hP, -, hsf⟩ := at_wait hC hSt hinv hK m
  obtain ⟨hi, -⟩ := thr_ls hthr ht
  have hpi : ps i = p := free_ph hC hthr hph hms (.inr hP) hsf hi ht hp hfr
  have hphi : C.ph t.st = some (ps i) := by rw [hpi]; exact hp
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
      · obtain ⟨p', hl, hf'⟩ :=
          free_stay hL hcls hP hcl hi hphi (by rw [hpi]; exact hfr) hmv (inv_sm (hinv (K + m)).1 ht)
          (inv_ro hL hcls (hinv (K + m)).1 i hi)
        obtain ⟨t', ht'⟩ := thr_some hli
        rw [ht', Option.map_some, Option.some.injEq] at hli
        exact ⟨t', p', ht', by rw [hli]; exact hl, hf'⟩
      · have hv : (r.s (K + m)).view A i = (r.s (K + m)).mem := by simp [Sys.view, hb0, Arch.view]
        rw [← hv] at hmv
        obtain ⟨p', hl, hf'⟩ :=
          free_stay hL hcls hP hcl hi hphi (by rw [hpi]; exact hfr) hmv (inv_sm (hinv (K + m)).1 ht)
          (inv_ro hL hcls (hinv (K + m)).1 i hi)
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
    have := free_next hL hcls hC hSt hinv hK (m := m + d) h'
    rwa [← Nat.add_assoc, Nat.add_assoc (K + m)] at this

include hdec hdc hf hen hnr in
/-- **A worker is eventually free** while thread 0 waits, once its start ended for good (`hse`, the run's: every
start ends, owed to the start's liveness). -/
theorem worker_frees (hse : ∀ i, i < P.T → ∀ n, ∃ m, n ≤ m ∧ ∀ d H, ¬ St i H (r.s (m + d))) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) :
    ∃ m, FreeAt C i (r.s (K + m)) := by
  obtain ⟨m0, hm0, hse0⟩ := hse i hi K
  -- from `m0 - K` on, worker `i` is in no start
  have hns : ∀ m (ps : Nat → Ph) H, m0 - K ≤ m → (ps i = .start → St i H (r.s (K + m))) → ps i ≠ .start :=
    fun m ps H hm hst hs ↦
    hse0 (K + m - m0) H (by rw [show m0 + (K + m - m0) = K + m by omega]; exact hst hs)
  -- a step of worker `i`, not free, lowers its measure or frees it
  have hstep : ∀ m, m0 - K ≤ m → ¬ FreeAt C i (r.s (K + m)) → r.who (K + m) = i →
      Step A i (r.s (K + m)) (r.s (K + m + 1)) →
      Lx (rhoW R C P μ i (r.s (K + m + 1))) (rhoW R C P μ i (r.s (K + m))) ∨ FreeAt C i (r.s (K + m + 1)) := by
    intro m hm hnf _ hs
    obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, -, hP, hsts, hsf⟩ := at_wait hC hSt hinv hK m
    have hnsi := hns m ps _ hm (hsts i hi)
    obtain ⟨t, ht⟩ := thr_some (s := ms i) (by rw [hthr i]; simp [hi])
    have hnf' : ∀ p, C.ph t.st = some p → ¬ p.free := fun p hp h ↦ hnf ⟨t, p, ht, hp, h⟩
    obtain ⟨hr, hwt⟩ := thr_run hC hsl (hmo _) (hnr _).1 hthr hph hms (.inr hP) hi hnsi ht hnf'
    have hsp := (thr_moves hC hcls hthr hph hms (.inr hP) (hinv _).2 hi ht fun h ↦ absurd h hnsi).2
      (r.s (K + m)).mem
    obtain ⟨g, l, es, hmv, hsd, hl⟩ := step_mv hs ht hr hwt hsp
    rcases rhoW_mv hL hok hcls hC hdec hdc hthr hph hms hP (hinv _).2 h1 hi hnsi ((hnr _).2 i hi) ht hnf' hsd hmv
      (inv_sm (hinv (K + m)).1 ht) (inv_ro hL hcls (hinv (K + m)).1 i hi) hl with h | ⟨p', hl', hf'⟩
    · exact .inl h
    · obtain ⟨t', ht'⟩ := thr_some hl
      rw [ht', Option.map_some, Option.some.injEq] at hl
      exact .inr ⟨t', p', ht', by rw [hl]; exact hl', hf'⟩
  suffices hr : ∃ m, m0 - K ≤ m ∧ (FreeAt C i (r.s (K + m)) ∨ m < m0 - K) by
    obtain ⟨m, hm, h | h⟩ := hr
    · exact ⟨m, h⟩
    · omega
  refine reach (fun m ↦ rhoW R C P μ i (r.s (K + m))) (fun m ↦ FreeAt C i (r.s (K + m)) ∨ m < m0 - K)
    (fun m ↦ r.who (K + m) = i ∧ Step A i (r.s (K + m)) (r.s (K + m + 1))) (fun m hw hw' ↦ ?_)
    (fun m hw hb hw' ↦ (hstep m (Nat.le_of_not_lt fun h ↦ hw (.inr h)) (fun h ↦ hw (.inl h)) hb.1 hb.2).resolve_right fun h ↦ hw' (.inl h))
    (fun m hm ↦ ?_) (m0 - K)
  · obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, hbT, hph, hms, -, hP, -, hsf⟩ := at_wait hC hSt hinv hK m
    rcases r.next (K + m) with hs | hfl | ⟨-, -, he⟩
    · by_cases hwi : r.who (K + m) = i
      · exact .inr ((hstep m (Nat.le_of_not_lt fun h ↦ hw (.inr h)) (fun h ↦ hw (.inl h)) hwi (hwi ▸ hs)).resolve_right fun h ↦ hw' (.inl h))
      · refine rhoW_other hL hok hcls hC hthr hbT hph hms hP hsf (inv_priv (hinv (K + m)).1)
          (inv_ro hL hcls (hinv (K + m)).1) (hinv _).2 hi
          (.inr ⟨hs, hwi, fun t ht ho ↦ ?_⟩)
        by_cases h0 : r.who (K + m) = 0
        · rw [h0] at ht; exact hno _ t ht ho
        · exact inv_no_out hC hSt (hinv _).1 h0 ht ho
    · exact rhoW_other hL hok hcls hC hthr hbT hph hms hP hsf (inv_priv (hinv (K + m)).1)
        (inv_ro hL hcls (hinv (K + m)).1) (hinv _).2 hi (.inl hfl)
    · rw [show K + (m + 1) = K + m + 1 by omega, he]; exact .inl rfl
  · obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, -, -, -, -⟩ := at_wait hC hSt hinv hK m
    obtain ⟨t, ht⟩ := thr_some (s := ms i) (by rw [hthr i]; simp [hi])
    have hnf' : ∀ p, C.ph t.st = some p → ¬ p.free := fun p hp h ↦
      hm m (Nat.le_refl _) (.inl ⟨t, p, ht, hp, h⟩)
    obtain ⟨k, hk, hwk, hs⟩ := steps_again hf hmo ht hnf' fun k t' ht' hr hb ↦ hen k i t' ht' hr hb
    refine ⟨k - K, by omega, ?_⟩
    rw [show K + (k - K) = k by omega]
    exact ⟨hwk, hs⟩

include hdec hdc hf hen hnr in
/-- **Every worker is free from some moment on**, while thread 0 waits. -/
theorem all_free (hse : ∀ i, i < P.T → ∀ n, ∃ m, n ≤ m ∧ ∀ d H, ¬ St i H (r.s (m + d))) :
    ∀ n, ∃ m, ∀ d i, 1 ≤ i → i < n → i < P.T → FreeAt C i (r.s (K + m + d))
  | 0 => ⟨0, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨m, hm⟩ := all_free hse n
    by_cases hn : 1 ≤ n ∧ n < P.T
    · obtain ⟨m', hm'⟩ := worker_frees hL hok hcls hC hSt hdec hdc hsl hf hinv hmo hnr hen hno hK hse hn.1 hn.2
      refine ⟨m + m', fun d i h1 hi hiT ↦ ?_⟩
      by_cases hin : i = n
      · subst hin
        have := free_from hL hcls hC hSt hinv hK hm' (m + d)
        rwa [show K + m' + (m + d) = K + (m + m') + d by omega] at this
      · have := hm (m' + d) i h1 (by omega) hiT
        rwa [show K + m + (m' + d) = K + (m + m') + d by omega] at this
    · exact ⟨m, fun d i h1 hi hiT ↦ hm d i h1 (by omega) hiT⟩

end

/-- **Thread 0 reaches `out`**, the core: in a fair run along which the invariant holds, only free workers sleep
(`Modes`), no shared word runs, an awake thread with an empty buffer steps, for an instance whose moves that stay at
a phase lower `μ` (`Dec`), as do its claims' steps (`DecC`), where only a free worker's state waits on a futex, thread
0 is at `out` at some moment. -/
theorem live_from (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hSt : Starts A R C P V Prog Post Lo St Lc) {μ : L → Nat} (hdec : Dec A R C P μ) (hdc : DecC A R C P Prog μ)
    (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) (hT : 0 < P.T) {r : Run A} (hf : r.Fair)
    (hinv : ∀ k, Inv A R C P V Prog Post Lo St (r.s k) ∧ Lc (r.s k).lib) (hmo : ∀ k, Modes C (r.s k))
    (hnr : ∀ k, NoRunS A R P (r.s k))
    (hen : ∀ k i t, (r.s k).thr i = some t → (∀ a, t.mode ≠ .asleep a) → (r.s k).buf i = [] →
      ∃ S', Step A i (r.s k) S')
    (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out)
    (hse : ∀ i, i < P.T → ∀ n, ∃ m, n ≤ m ∧ ∀ d H, ¬ St i H (r.s (m + d))) : False := by
  -- thread 0 reaches its wait for some `j` exits, and stays there
  obtain ⟨K, -, j, t0, ht0, hp0⟩ := reach_wait hL hok hcls hC hSt hdec hdc hsl hT hf hinv hmo hnr hen hno 0
  have hK : ∀ m, WaitAt C j (r.s (K + m)) :=
    wait_from hcls hsl hmo hno (fun k _ ht ↦ inv_sm (hinv k).1 ht)
      (fun k _ _ ↦ inv_ro hL hcls (hinv k).1 0 hT) ⟨t0, ht0, hp0⟩
  -- every worker is free from some moment on
  obtain ⟨m, hm⟩ := all_free hL hok hcls hC hSt hdec hdc hsl hf hinv hmo hnr hen hno hK hse P.T
  -- then `exited` is the wait's count, and each step of thread 0 lowers `μ` of its state
  have hstep : ∀ d, r.who (K + m + d) = 0 → Step A 0 (r.s (K + m + d)) (r.s (K + m + d + 1)) →
      ∃ t t', (r.s (K + m + d)).thr 0 = some t ∧ (r.s (K + m + d + 1)).thr 0 = some t' ∧ μ t'.st < μ t.st := by
    intro d _ hs
    obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hp0, hP, -, hsf⟩ := at_wait hC hSt hinv hK (m + d)
    rw [← Nat.add_assoc] at hthr hP hsf
    obtain ⟨t, ht, hpt⟩ := hK (m + d)
    rw [← Nat.add_assoc] at ht
    have hnf : ¬ (Ph.wait j).free := by simp [Ph.free]
    have hr := (hmo _).awake ht fun p hp ↦ by rw [hpt] at hp; cases hp; exact hnf
    have hwt : ∀ a v, A.wait t.st = some (a, v) → A.word (r.s (K + m + d)).mem a ≠ v := fun a v hw' ↦
      absurd (hsl _ _ hpt (by rw [hw']; simp)) hnf
    obtain ⟨g, l, es, hmv, -, hl⟩ := step_mv hs ht hr hwt
      fun g l m o hs' ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hs') (by rw [hpt]; simp)
    obtain ⟨t', ht'⟩ := thr_some hl
    rw [ht', Option.map_some, Option.some.injEq] at hl
    -- no worker joined: `exited` is the count, in thread 0's view too
    have hJ : nJ P ps = 0 := sumTo_zero fun i hi ↦ by
      by_cases h0 : i = 0
      · simp [h0]
      · obtain ⟨ti, pi, hti, hpi, hfi⟩ := hm d i (by omega) hi hi
        have : ps i = pi := free_ph hC hthr hph hms (.inr hP) hsf hi hti hpi hfi
        simp only [h0, ↓reduceIte, this, (Ph.free_cls (n := P.n) hfi).2.1, Bool.toNat_false]
    have hex : W R (r.s (K + m + d)) P.exi = j := by
      have := hP.bal; have := hP.wait j hp0; omega
    have hv := pub_wd hL hP hT (by rw [hp0]; simp) (a := P.exi) fun x ↦ Site.trk_exi
    have hsm0 := inv_sm (hinv (K + m + d)).1 ht
    have hro0 := hcls.roAg (p := .wait j) (inv_ro hL hcls (hinv (K + m + d)).1 0 hT)
    obtain ⟨-, -, h | ⟨h, -⟩⟩ := hcls.ev _ _ _ _ _ _ _ _ hpt hsm0 hro0 hmv
    · refine ⟨t, t', ht, ht', ?_⟩
      rw [hl]
      refine hdec _ _ _ _ _ _ _ _ hpt hsm0 hro0 hmv h hnf (by simp) fun j' hj ↦ ?_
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
    obtain ⟨k, hk, hwk, hs⟩ := steps_again hf hmo ht (fun p hp ↦ by rw [hpt] at hp; cases hp; simp [Ph.free])
      fun k t' ht' hr hb ↦ hen k 0 t' ht' hr hb
    refine ⟨k - (K + m), by omega, ?_⟩
    rw [show K + m + (k - (K + m)) = k by omega]
    exact ⟨hwk, hs⟩

end ProverAsm.Threads.Inv.Gen
