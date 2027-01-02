import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.LiveOut

/-!
# WINDOW's `live` with shared words: every word completes, then no claim sleeps

In a fair run along which the invariant holds (with the shared words' `RunOk`):

- `falls`: a thread whose obligation lasts, awake and whose own steps lower `μ`, ends it;
- `word_done`: a running word completes: its winner holds its guarded bytes (`RunOk.rn`), so it never waits and its
  claim's measure falls (`DecC` escapes only for a non-holder owing no wake);
- `no_run_after`: from some moment on no word runs (each word's rank is monotone and finite);
- `no_new_sleep`: then no claim falls asleep (it sleeps only on a value one sleeps on, which is running);
- `sleeper_wakes`: each claim asleep then leaves its sleep: its word left the value it slept on, so a wake is owed on
  it (`RunOk.sl`, the one lemma `pend_step`), by a thread that never waits, whose measure falls until its wake of all;
- `modes_after`: so from some moment on only free workers sleep (`Modes`), and `live_out` runs `live_from` there.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop}
  {Lo : G → BitVec 64 → Prop}

/-! ## The run from a moment on -/

/-- The run from the moment `K` on. -/
def runAfter (r : Run A) (K : Nat) : Run A where
  s k := r.s (K + k)
  who k := r.who (K + k)
  next k := by rw [show K + (k + 1) = K + k + 1 by omega]; exact r.next (K + k)

theorem fair_after {r : Run A} (hf : r.Fair) (K : Nat) : (runAfter r K).Fair where
  threads i n := by
    obtain ⟨k, hk, h⟩ := hf.threads i (K + n)
    refine ⟨k - K, by omega, ?_⟩
    simp only [runAfter]
    rw [show K + (k - K + 1) = k + 1 by omega, show K + (k - K) = k by omega]; exact h
  drains i n hb := by
    obtain ⟨k, hk, h1, h2⟩ := hf.drains i (K + n) hb
    refine ⟨k - K, by omega, ?_⟩
    simp only [runAfter]
    rw [show K + (k - K + 1) = k + 1 by omega, show K + (k - K) = k by omega]; exact ⟨h1, h2⟩

/-! ## An obligation that lasts ends -/

/-- **An obliged thread's measure falls until its obligation ends**: in a fair run, thread `i`, awake while `Ob`
holds and then able to step with an empty buffer, whose own steps lower `μ` of its state while `Ob` holds before and
after, reaches a moment at which `Ob` fails (another thread's move or a flush leaves its state). -/
theorem falls {r : Run A} (hf : r.Fair) {i n : Nat} {Ob : Nat → Prop} (μ : L → Nat)
    (hob : ∀ k, n ≤ k → Ob k → ∃ t, (r.s k).thr i = some t ∧ ∀ a, t.mode ≠ .asleep a)
    (hen : ∀ k, n ≤ k → Ob k → (r.s k).buf i = [] → ∃ S', Step A i (r.s k) S')
    (hdec : ∀ k, n ≤ k → Ob k → Ob (k + 1) → r.who k = i → Step A i (r.s k) (r.s (k + 1)) →
      ∃ t t', (r.s k).thr i = some t ∧ (r.s (k + 1)).thr i = some t' ∧ μ t'.st < μ t.st) :
    ∃ k, n ≤ k ∧ ¬ Ob k := by
  apply Classical.byContradiction
  intro hno
  have hob' : ∀ k, n ≤ k → Ob k := fun k hk ↦ Classical.byContradiction fun h ↦ hno ⟨k, hk, h⟩
  let f : Nat → Nat × Nat × Nat × Nat := fun d ↦ (0, 0, 0, (((r.s (n + d)).thr i).map fun t ↦ μ t.st).getD 0)
  have hlt : ∀ d, r.who (n + d) = i → Step A i (r.s (n + d)) (r.s (n + d + 1)) → Lx (f (d + 1)) (f d) := by
    intro d hw hs
    obtain ⟨t, t', ht, ht', h⟩ := hdec (n + d) (by omega) (hob' _ (by omega)) (hob' _ (by omega)) hw hs
    refine lx_4 ?_
    simp only [show n + (d + 1) = n + d + 1 by omega, ht, ht', Option.map_some, Option.getD_some]
    exact h
  suffices hr : ∃ k, 0 ≤ k ∧ False by obtain ⟨_, -, h⟩ := hr; exact h
  refine reach f (fun _ ↦ False) (fun d ↦ r.who (n + d) = i ∧ Step A i (r.s (n + d)) (r.s (n + d + 1)))
    (fun d _ _ ↦ ?_) (fun d _ hb _ ↦ hlt d hb.1 hb.2) (fun d _ ↦ ?_) 0
  · obtain ⟨t, ht, -⟩ := hob (n + d) (by omega) (hob' _ (by omega))
    rcases r.next (n + d) with hs | hfl | ⟨-, -, he⟩
    · by_cases hw : r.who (n + d) = i
      · exact .inr (hlt d hw (hw ▸ hs))
      · obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hs (Ne.symm hw) ht
        refine .inl ?_
        simp only [f, show n + (d + 1) = n + d + 1 by omega, ht, ht', Option.map_some, Option.getD_some, hst]
    · refine .inl ?_
      simp only [f, show n + (d + 1) = n + d + 1 by omega, (flush_shape hfl).1]
    · refine .inl ?_
      simp only [f, show n + (d + 1) = n + d + 1 by omega, he]
  · obtain ⟨k, hk, hwk, hs⟩ := fair_steps hf (n := n + d) (fun k hk ↦ hob k (by omega) (hob' k (by omega)))
      fun k hk hb ↦ hen k (by omega) (hob' k (by omega)) hb
    exact ⟨k - n, by omega, by rw [show n + (k - n) = k by omega]; exact ⟨hwk, hs⟩⟩

/-! ## The invariant's threads in claims -/

section
variable {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph}
  {jc : Nat → Nat}

/-- A thread of the invariant at no phase is in a claim, when no worker is in its start (`hns`). -/
theorem none_prog (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hns : ∀ i < P.T, ∀ H, ¬ St i H S) {i : Nat}
    {t : Thr L} (ht : S.thr i = some t) (hn : C.ph t.st = none) :
    i < P.T ∧ ∃ c, Prog c t.tb (ls i) t.st (S.view A i) (Hb i) fl := by
  obtain ⟨hthr, -, hph, hms, hbody, -, -, -, hsts⟩ := hI
  obtain ⟨hi, -⟩ := thr_ls hthr ht
  rcases thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | hs | ⟨-, hph', -⟩
  · exact ⟨hi, c, hprog⟩
  · exact absurd (hsts i hi hs).1 (hns i hi _)
  · rw [hn] at hph'; cases hph'

/-- **A claimer holding a guarded byte or owing a wake is at no futex wait, and runs** (`Claims.wait`, `RunOk.wt`). -/
theorem busy_run (hC : Claims A R C P V Prog Post Lc Lo) (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc)
    {i : Nat} {t : Thr L} (ht : S.thr i = some t) (hn : C.ph t.st = none) {c : Nat}
    (hp : Prog c t.tb (ls i) t.st (S.view A i) (Hb i) fl)
    (hb : (∃ k < P.ns, ∃ x, (P.sh k).g x ∧ Hb i x) ∨ ∃ a, C.pw t.st a) : A.wait t.st = none ∧ t.mode = .run := by
  have hw : A.wait t.st = none := by
    cases h : A.wait t.st with
    | none => rfl
    | some av =>
      obtain ⟨-, -, hg, hpw⟩ := hC.wait _ _ _ _ _ _ _ hp (by rw [hn]; simp) av.1 av.2 h
      rcases hb with ⟨k, hk, x, hx, hH⟩ | ⟨a, ha⟩
      · exact absurd hH (hg k hk x hx)
      · exact absurd ha (hpw a)
  exact ⟨hw, Classical.byContradiction fun hr ↦
    (hI.2.2.2.2.2.2.2.1.run.wt i (thr_ls hI.1 ht).1 t ht hr).1 hw⟩

/-- **A wake owed is owed by a claimer at no phase, not waiting, running** (`Claims.pwPh`, `busy_run`). -/
theorem owe_busy (hC : Claims A R C P V Prog Post Lc Lo) (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc)
    (hns : ∀ i < P.T, ∀ H, ¬ St i H S) {p : Nat} {t : Thr L} {a : BitVec 64} (ht : S.thr p = some t) (hpw : C.pw t.st a) :
    C.ph t.st = none ∧ p < P.T ∧ (∃ c, Prog c t.tb (ls p) t.st (S.view A p) (Hb p) fl) ∧ A.wait t.st = none ∧
      t.mode = .run := by
  have hn : C.ph t.st = none := by
    cases h : C.ph t.st with
    | none => rfl
    | some q => exact absurd hpw (hC.pwPh _ _ _ h)
  obtain ⟨hp, c, hprog⟩ := none_prog hI hns ht hn
  exact ⟨hn, hp, ⟨c, hprog⟩, busy_run hC hI ht hn hprog (.inr ⟨a, hpw⟩)⟩

/-- **A claimer's step that `DecC` lets no escape lowers its measure**, to a state at no phase. -/
theorem busy_step (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw) {μ : L → Nat}
    (hdc : DecC A R C P Prog μ) (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib)
    (hns : ∀ i < P.T, ∀ H, ¬ St i H S) {i : Nat} {t : Thr L} (ht : S.thr i = some t) (hn : C.ph t.st = none) {c : Nat}
    (hp : Prog c t.tb (ls i) t.st (S.view A i) (Hb i) fl) (hw : A.wait t.st = none) (hr : t.mode = .run)
    {S' : Sys L M B G} (hs : Step A i S S')
    (hesc : ¬ ((∀ j < P.ns, ∀ x, (P.sh j).g x → ¬ Hb i x) ∧ (∀ a, ¬ C.pw t.st a) ∧
      ∃ j < P.ns, ¬ (P.sh j).inc ((P.sh j).v (R.byte (S.view A i))) ∧
        ¬ (P.sh j).done ((P.sh j).v (R.byte (S.view A i)))))
    {t' : Thr L} (ht' : S'.thr i = some t') (hn' : C.ph t'.st = none) : μ t'.st < μ t.st := by
  obtain ⟨hthr, -, hph, hms, hbody, -, -, -, hsts⟩ := hI
  obtain ⟨hi, -⟩ := thr_ls hthr ht
  have hsp := (thr_moves hC hcls hthr hph hms hbody hlc hi ht
    fun h ↦ absurd (hsts i hi h).1 (hns i hi _)).2 S.mem
  obtain ⟨g, l, es, hmv, -, hl⟩ := step_mv hs ht (fun a h ↦ by rw [hr] at h; cases h)
    (fun a v h ↦ by rw [hw] at h; cases h) hsp
  rw [ht', Option.map_some, Option.some.injEq] at hl
  subst hl
  exact (hdc _ _ _ _ _ _ _ _ _ _ _ hp (by rw [hn]; simp) hmv hn').resolve_right hesc

end

/-! ## Along the run -/

/-- The shared word `k` runs in `m`: begun, not complete. -/
def RunsAt (R : Rd M B) (P : Site) (k : Nat) (m : M) : Prop :=
  ¬ (P.sh k).inc ((P.sh k).v (R.byte m)) ∧ ¬ (P.sh k).done ((P.sh k).v (R.byte m))

open Classical in
/-- A shared word's rank: `2` not begun, `1` running, `0` complete. -/
noncomputable def rk (R : Rd M B) (P : Site) (k : Nat) (m : M) : Nat :=
  (if (P.sh k).inc ((P.sh k).v (R.byte m)) then 1 else 0) + if (P.sh k).done ((P.sh k).v (R.byte m)) then 0 else 1

theorem rk_le (hso : ShOk R C P) {k : Nat} (hk : k < P.ns) {m m' : M}
    (h : (P.sh k).Rl ((P.sh k).v (R.byte m)) ((P.sh k).v (R.byte m'))) : rk R P k m' ≤ rk R P k m := by
  have h1 : (P.sh k).inc ((P.sh k).v (R.byte m')) → (P.sh k).inc ((P.sh k).v (R.byte m)) := fun hi ↦
    Classical.byContradiction fun hn ↦ h.keep (p := fun a ↦ ¬ (P.sh k).inc a) (hso.inc k hk) hn hi
  have h2 := fun hd ↦ h.keep (hso.done k hk) hd
  unfold rk
  by_cases a : (P.sh k).inc ((P.sh k).v (R.byte m')) <;> by_cases b : (P.sh k).inc ((P.sh k).v (R.byte m)) <;>
    by_cases c : (P.sh k).done ((P.sh k).v (R.byte m')) <;> by_cases d : (P.sh k).done ((P.sh k).v (R.byte m)) <;>
    simp only [a, b, c, d, ite_true, ite_false] <;> first | omega | exact absurd (h1 a) b | exact absurd (h2 d) c

theorem rk_runs (hso : ShOk R C P) {k : Nat} (hk : k < P.ns) {m : M} : RunsAt R P k m ↔ rk R P k m = 1 := by
  unfold RunsAt rk
  by_cases a : (P.sh k).inc ((P.sh k).v (R.byte m)) <;> by_cases c : (P.sh k).done ((P.sh k).v (R.byte m)) <;>
    simp only [a, c, ite_true, ite_false, not_true_eq_false, not_false_eq_true, and_true, and_false,
      false_iff] <;> first | omega | exact absurd a (hso.di k hk _ c)

/-- A sequence that never grows is constant from some moment on. -/
theorem ev_const (f : Nat → Nat) (h : ∀ m, f (m + 1) ≤ f m) : ∃ K, ∀ m, K ≤ m → f m = f K := by
  have hle : ∀ a d, f (a + d) ≤ f a := fun a d ↦ by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (h _) ih
  suffices ∀ v n, f n = v → ∃ K, ∀ m, K ≤ m → f m = f K from this _ 0 rfl
  intro v
  refine Nat.strongRecOn v ?_
  intro v ih n hn
  by_cases hc : ∀ m, n ≤ m → f m = f n
  · exact ⟨n, hc⟩
  · obtain ⟨m, hm⟩ := Classical.not_forall.mp hc
    obtain ⟨hm, hne⟩ := Classical.not_imp.mp hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact ih (f (n + d)) (by have := hle n d; omega) _ rfl

theorem ev_const_all (g : Nat → Nat → Nat) {N : Nat} (h : ∀ k < N, ∀ m, g k (m + 1) ≤ g k m) :
    ∃ K, ∀ k < N, ∀ m, K ≤ m → g k m = g k K := by
  induction N with
  | zero => exact ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨K1, h1⟩ := ih fun k hk ↦ h k (by omega)
    obtain ⟨K2, h2⟩ := ev_const (g N) (h N (by omega))
    refine ⟨max K1 K2, fun k hk m hm ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
    · exact (h1 k hk m (by omega)).trans (h1 k hk _ (Nat.le_max_left _ _)).symm
    · exact (h2 m (by omega)).trans (h2 _ (Nat.le_max_right _ _)).symm

section
variable (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
  (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc) {μ : L → Nat} (hdc : DecC A R C P Prog μ)
  {r : Run A} (hf : r.Fair)
  (hinv : ∀ k, Inv A R C P V Prog Post Lo St (r.s k) ∧ Lc (r.s k).lib) (hnS : ∀ k i, i < P.T → ∀ H, ¬ St i H (r.s k))
  (hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out)
  (hen : ∀ k i t, (r.s k).thr i = some t → (∀ a, t.mode ≠ .asleep a) → (r.s k).buf i = [] →
    ∃ S', Step A i (r.s k) S')

include hL hC hok hcls hHC hSt hinv hno in
/-- **Each move of the run keeps the invariant's witnesses**, the held bytes of every thread but the mover's, and
moves the shared words along their protocols. -/
theorem inv_next {m : Nat} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {ls ms : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hI : InvW A R C P V Prog Post Hb fl Lo St (r.s m) ls ms ps jc) :
    ∃ (Hb' : Nat → BitVec 64 → Prop) (fl' : Prop) (ls' ms' : Nat → L) (ps' : Nat → Ph) (jc' : Nat → Nat),
      InvW A R C P V Prog Post Hb' fl' Lo St (r.s (m + 1)) ls' ms' ps' jc' ∧ (∀ j, j ≠ r.who m → Hb' j = Hb j) ∧
        ShR R P (r.s m).mem (r.s (m + 1)).mem := by
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · have hno' : ∀ t, (r.s m).thr (r.who m) = some t → C.ph t.st ≠ some .out := fun t ht ho ↦ by
      by_cases h0 : r.who m = 0
      · rw [h0] at ht; exact hno m t ht ho
      · exact inv_no_out hC hSt (hinv m).1 h0 ht ho
    obtain ⟨Hb', fl', ls', ms', ps', jc', hI', -, hk, hsh⟩ :=
      inv_move_w hL hC hok hcls hHC hSt hI (hinv m).2 (.inr ⟨hs, hno'⟩)
    exact ⟨Hb', fl', ls', ms', ps', jc', hI', fun j hj ↦ (hk j hj).2.2, hsh⟩
  · obtain ⟨Hb', fl', ls', ms', ps', jc', hI', -, hk, hsh⟩ :=
      inv_move_w hL hC hok hcls hHC hSt hI (hinv m).2 (.inl hfl)
    exact ⟨Hb', fl', ls', ms', ps', jc', hI', fun j hj ↦ (hk j hj).2.2, hsh⟩
  · rw [he]; exact ⟨Hb, fl, ls, ms, ps, jc, hI, fun _ _ ↦ rfl, fun _ _ ↦ ⟨.refl _, fun _ _ _ ↦ rfl⟩⟩

include hL hC hok hcls hHC hSt hdc hf hinv hnS hno hen in
/-- **A running word completes**: its winner, the thread holding its guarded bytes, keeps them while it runs (no
other thread takes a held byte, and the winner lets one go only by completing it), so it never waits and `DecC`
lets its claim's measure no escape; it is awake and steps again. -/
theorem word_done {n k : Nat} (hk : k < P.ns) (hr : RunsAt R P k (r.s n).mem) :
    ∃ m, n ≤ m ∧ ¬ RunsAt R P k (r.s m).mem := by
  obtain ⟨Hb, fl, ls, ms, ps, jc, hI⟩ := (hinv n).1
  obtain ⟨i, hi, -, -, -, hg⟩ := hI.2.2.2.2.2.2.2.1.run.rn k hk hr.1 hr.2
  obtain ⟨x, hx⟩ := hC.sh.gne k hk
  -- the winner holds `x` while the word runs
  have hold : ∀ d, (∀ m', n ≤ m' → m' ≤ n + d → RunsAt R P k (r.s m').mem) →
      ∃ (Hb : Nat → BitVec 64 → Prop) (fl : Prop) (ls ms : Nat → L) (ps : Nat → Ph) (jc : Nat → Nat),
        InvW A R C P V Prog Post Hb fl Lo St (r.s (n + d)) ls ms ps jc ∧ Hb i x := by
    intro d
    induction d with
    | zero => exact fun _ ↦ ⟨Hb, fl, ls, ms, ps, jc, hI, hg x hx⟩
    | succ d ih =>
      intro hob
      obtain ⟨Hb, fl, ls, ms, ps, jc, hI, hx'⟩ := ih fun m' h1 h2 ↦ hob m' h1 (by omega)
      obtain ⟨Hb', fl', ls', ms', ps', jc', hI', hk', -⟩ := inv_next hL hC hok hcls hHC hSt hinv hno hI
      refine ⟨Hb', fl', ls', ms', ps', jc', hI', ?_⟩
      by_cases hwi : i = r.who (n + d)
      · have hrun := hob (n + d + 1) (by omega) (by omega)
        obtain ⟨j, hj, -, -, -, hgj⟩ := hI'.2.2.2.2.2.2.2.1.run.rn k hk hrun.1 hrun.2
        by_cases hji : j = i
        · subst hji; exact hgj x hx
        · exact absurd (by rw [← hk' j (hwi ▸ hji)]; exact hgj x hx)
            (hI.2.2.2.2.2.2.2.1.apart i j hi hj (Ne.symm hji) x hx')
      · rw [hk' i hwi]; exact hx'
  -- while it runs, the winner is a claimer at no phase, holding `x`, not waiting, running
  have fact : ∀ m, n ≤ m → (∀ m', n ≤ m' → m' ≤ m → RunsAt R P k (r.s m').mem) →
      ∃ (t : Thr L) (Hb : Nat → BitVec 64 → Prop) (fl : Prop) (ls ms : Nat → L) (ps : Nat → Ph) (jc : Nat → Nat),
        InvW A R C P V Prog Post Hb fl Lo St (r.s m) ls ms ps jc ∧ (r.s m).thr i = some t ∧ C.ph t.st = none ∧
        (∃ c, Prog c t.tb (ls i) t.st ((r.s m).view A i) (Hb i) fl) ∧ Hb i x ∧ A.wait t.st = none ∧
        t.mode = .run := by
    intro m hm hob
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨Hb, fl, ls, ms, ps, jc, hI, hx'⟩ := hold d hob
    have hrun := hob (n + d) (by omega) (Nat.le_refl _)
    obtain ⟨j, hj, t, ht, hn, hgj⟩ := hI.2.2.2.2.2.2.2.1.run.rn k hk hrun.1 hrun.2
    have hji : j = i := Classical.byContradiction fun h ↦ hI.2.2.2.2.2.2.2.1.apart i j hi hj (Ne.symm h) x hx' (hgj x hx)
    subst hji
    obtain ⟨-, c, hprog⟩ := none_prog hI (hnS _) ht hn
    exact ⟨t, Hb, fl, ls, ms, ps, jc, hI, ht, hn, ⟨c, hprog⟩, hx',
      busy_run hC hI ht hn hprog (.inl ⟨k, hk, x, hx, hx'⟩)⟩
  obtain ⟨m, hm, hnob⟩ := falls hf (i := i) (n := n)
    (Ob := fun m ↦ ∀ m', n ≤ m' → m' ≤ m → RunsAt R P k (r.s m').mem) μ
    (fun m hm hob ↦ by
      obtain ⟨t, -, -, -, -, -, -, -, ht, -, -, -, -, hr⟩ := fact m hm hob
      exact ⟨t, ht, fun a h ↦ by rw [hr] at h; cases h⟩)
    (fun m hm hob hb ↦ by
      obtain ⟨t, -, -, -, -, -, -, -, ht, -, -, -, -, hr⟩ := fact m hm hob
      exact hen m i t ht (fun a h ↦ by rw [hr] at h; cases h) hb)
    (fun m hm hob hob' _ hs ↦ by
      obtain ⟨t, Hb, fl, ls, ms, ps, jc, hI, ht, hn, ⟨c, hprog⟩, hx', hw, hr⟩ := fact m hm hob
      obtain ⟨t', -, -, -, -, -, -, -, ht', hn', -⟩ := fact (m + 1) (by omega) hob'
      exact ⟨t, t', ht, ht', busy_step hC hcls hdc hI (hinv m).2 (hnS m) ht hn hprog hw hr hs
        (fun ⟨hg, _⟩ ↦ hg k hk x hx hx') ht' hn'⟩)
  exact Classical.byContradiction fun h ↦ hnob fun m' h1 _ ↦ Classical.byContradiction fun h' ↦ h ⟨m', h1, h'⟩

include hL hC hok hcls hHC hSt hdc hf hinv hnS hno hen in
/-- **From some moment on no shared word runs**, in memory and in any thread's view: each word's rank never grows,
so it is constant from some moment on, and a word that ran then would complete (`word_done`). -/
theorem no_run_after : ∃ K, ∀ m, K ≤ m → NoRunS A R P (r.s m) := by
  obtain ⟨K, hK⟩ := ev_const_all (N := P.ns) (fun k m ↦ rk R P k (r.s m).mem) fun k hk m ↦ by
    obtain ⟨_, _, _, _, _, _, hI⟩ := (hinv m).1
    obtain ⟨_, _, _, _, _, _, -, -, hsh⟩ := inv_next hL hC hok hcls hHC hSt hinv hno hI
    exact rk_le hC.sh hk (hsh k hk).1
  have hmem : ∀ m, K ≤ m → NoRun R P (r.s m).mem := fun m hm k hk ↦ by
    by_cases h : RunsAt R P k (r.s m).mem
    · obtain ⟨m', hm', hn⟩ := word_done hL hC hok hcls hHC hSt hdc hf hinv hnS hno hen hk h
      rw [rk_runs hC.sh hk] at h hn
      exact absurd ((hK k hk m' (by omega)).trans (hK k hk m hm).symm |>.trans h) hn
    · exact Classical.byContradiction fun h' ↦ h ⟨fun hi ↦ h' (.inl hi), fun hd ↦ h' (.inr hd)⟩
  refine ⟨K, fun m hm ↦ ⟨hmem m hm, fun i hi k hk ↦ ?_⟩⟩
  obtain ⟨_, _, _, _, _, _, hI⟩ := (hinv m).1
  rw [hI.2.2.2.2.2.2.2.1.wv_view hL hC.sh hi hk]
  exact hmem m hm k hk

include hC hcls hinv hnS in
/-- **No claim falls asleep while no word runs**: it sleeps only on a word's value one sleeps on, which is running;
a claimer asleep after a move was asleep before it. -/
theorem no_new_sleep {m : Nat} (hnr : NoRun R P (r.s m).mem) {j : Nat} {t' : Thr L} {a : BitVec 64}
    (ht' : (r.s (m + 1)).thr j = some t') (ha : t'.mode = .asleep a) (hn : C.ph t'.st = none) :
    (r.s m).thr j = some t' := by
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · obtain ⟨Hb, fl, ls, ms, ps, jc, hI⟩ := (hinv m).1
    have hsp : ∀ t, (r.s m).thr (r.who m) = some t → ∀ g l d o, ¬ A.spawn t.tb (r.s m).lib (t.st, (r.s m).mem) g (l, d) o :=
      fun t ht ↦ (thr_moves hC hcls hI.1 hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.1 (hinv m).2 (thr_ls hI.1 ht).1 ht
        fun h ↦ absurd (hI.2.2.2.2.2.2.2.2 _ (thr_ls hI.1 ht).1 h).1 (hnS m _ (thr_ls hI.1 ht).1 _)).2 _
    rcases asleep_step hs hsp ht' ha with ⟨-, h⟩ | ⟨rfl, -, t, v, ht, hst, hw, hv⟩
    · exact h
    · exfalso
      obtain ⟨-, c, hprog⟩ := none_prog hI (hnS m) ht (hst ▸ hn)
      obtain ⟨-, ⟨k, hk, rfl, hq⟩, -⟩ := hC.wait _ _ _ _ _ _ _ hprog (by rw [hst, hn]; simp) _ v hw
      rw [hC.word k hk] at hv
      obtain ⟨h1, h2⟩ := hC.sh.qr k hk v hq
      rw [← hv] at h1 h2
      exact (hnr k hk).elim h1 h2
  · rw [← (flush_shape hfl).1]; exact ht'
  · rw [← he]; exact ht'

include hC hcls hinv hnS in
/-- **A wake owed is kept while a thread sleeps on its word**: the owing thread's own step keeps it or is a wake of
all (`Claims.pw`), which leaves nobody asleep on the word (`wake_all`); another move leaves its state. -/
theorem pw_keep {m p : Nat} {tp : Thr L} {a : BitVec 64} (htp : (r.s m).thr p = some tp) (hpw : C.pw tp.st a)
    (hj : ∃ j, (r.s (m + 1)).Asleep a j) : ∃ tp', (r.s (m + 1)).thr p = some tp' ∧ C.pw tp'.st a := by
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · by_cases hwp : r.who m = p
    · obtain ⟨Hb, fl, ls, ms, ps, jc, hI⟩ := (hinv m).1
      obtain ⟨hn, hp, ⟨c, hprog⟩, hw, hr⟩ := owe_busy hC hI (hnS m) htp hpw
      rw [hwp] at hs
      obtain ⟨hthr, -, hph, hms, hbody, -, -, -, hsts⟩ := hI
      have hsp := (thr_moves hC hcls hthr hph hms hbody (hinv m).2 hp htp
        fun h ↦ absurd (hsts p hp h).1 (hnS m p hp _)).2 (r.s m).mem
      obtain ⟨g, l, es, hmv, -, hl⟩ := step_mv hs htp (fun a h ↦ by rw [hr] at h; cases h)
        (fun a v h ↦ by rw [hw] at h; cases h) hsp
      rcases (hC.pw _ _ _ _ _ _ _ _ _ _ _ hprog (by rw [hn]; simp) hmv).2 a hpw with h | ⟨n, hwk, hn'⟩
      · obtain ⟨tp', htp'⟩ := thr_some hl
        rw [htp', Option.map_some, Option.some.injEq] at hl
        exact ⟨tp', htp', hl ▸ h⟩
      · obtain ⟨j, hj⟩ := hj
        exact absurd hj (wake_all hs htp hr hwk hw hsp (fun j' hj' ↦
          Nat.lt_of_lt_of_le (thr_ls hthr hj'.choose_spec.1).1 hn') j)
    · obtain ⟨⟨tp', h1, h2, -⟩, -⟩ := step_other hs (Ne.symm hwp) htp
      exact ⟨tp', h1, h2 ▸ hpw⟩
  · exact ⟨tp, by rw [(flush_shape hfl).1]; exact htp, hpw⟩
  · exact ⟨tp, by rw [he]; exact htp, hpw⟩

include hC hcls hdc hf hinv hnS hen in
/-- **A claim asleep while no word runs leaves its sleep**: its word left the value it slept on (a value one sleeps on
is running), so some thread owes a wake on it (`RunOk.sl`); that thread keeps owing it while the claim sleeps
(`pw_keep`), never waits, and its measure falls at each of its steps (`DecC` lets a thread owing a wake no
escape), so the claim wakes. -/
theorem sleeper_wakes {K : Nat} (hK : ∀ m, K ≤ m → NoRunS A R P (r.s m)) {n j : Nat} {t : Thr L} {a : BitVec 64}
    (hn : K ≤ n) (ht : (r.s n).thr j = some t) (ha : t.mode = .asleep a) (hph : C.ph t.st = none) :
    ∃ m, n ≤ m ∧ ¬ (r.s m).Asleep a j := by
  obtain ⟨Hb, fl, ls, ms, ps, jc, hI⟩ := (hinv n).1
  obtain ⟨v, hw, hpd⟩ := hI.2.2.2.2.2.2.2.1.run.sl j t a ht ha
  obtain ⟨-, c, hprog⟩ := none_prog hI (hnS n) ht hph
  obtain ⟨-, ⟨k, hk, rfl, hq⟩, -⟩ := hC.wait _ _ _ _ _ _ _ hprog (by rw [hph]; simp) _ v hw
  obtain ⟨p, tp, htp, hpw⟩ : ∃ p tp, (r.s n).thr p = some tp ∧ C.pw tp.st (P.sh k).fa := by
    rcases hpd ⟨hph, k, hk, rfl, hq⟩ with hv | h
    · exfalso
      rw [hC.word k hk] at hv
      obtain ⟨h1, h2⟩ := hC.sh.qr k hk v hq
      rw [← hv] at h1 h2
      exact ((hK n hn).1 k hk).elim h1 h2
    · exact h
  have howe : ∀ m, n ≤ m → (∀ m', n ≤ m' → m' ≤ m → (r.s m').Asleep (P.sh k).fa j) →
      ∃ tp, (r.s m).thr p = some tp ∧ C.pw tp.st (P.sh k).fa := by
    intro m hm hob
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact ⟨tp, htp, hpw⟩
    | succ d ih =>
      obtain ⟨tp, htp, hpw⟩ := ih (by omega) fun m' h1 h2 ↦ hob m' h1 (by omega)
      exact pw_keep hC hcls hinv hnS htp hpw ⟨j, hob _ (by omega) (Nat.le_refl _)⟩
  have fact : ∀ m, n ≤ m → (∀ m', n ≤ m' → m' ≤ m → (r.s m').Asleep (P.sh k).fa j) →
      ∃ (tp : Thr L) (Hb : Nat → BitVec 64 → Prop) (fl : Prop) (ls ms : Nat → L) (ps : Nat → Ph) (jc : Nat → Nat),
        InvW A R C P V Prog Post Hb fl Lo St (r.s m) ls ms ps jc ∧ (r.s m).thr p = some tp ∧
        C.pw tp.st (P.sh k).fa ∧ C.ph tp.st = none ∧ (∃ c, Prog c tp.tb (ls p) tp.st ((r.s m).view A p) (Hb p) fl) ∧
        A.wait tp.st = none ∧ tp.mode = .run := fun m hm hob ↦ by
    obtain ⟨tp, htp, hpw⟩ := howe m hm hob
    obtain ⟨Hb, fl, ls, ms, ps, jc, hI⟩ := (hinv m).1
    obtain ⟨hn, -, hprog, hw, hr⟩ := owe_busy hC hI (hnS m) htp hpw
    exact ⟨tp, Hb, fl, ls, ms, ps, jc, hI, htp, hpw, hn, hprog, hw, hr⟩
  obtain ⟨m, hm, hnob⟩ := falls hf (i := p) (n := n)
    (Ob := fun m ↦ ∀ m', n ≤ m' → m' ≤ m → (r.s m').Asleep (P.sh k).fa j) μ
    (fun m hm hob ↦ by
      obtain ⟨tp, -, -, -, -, -, -, -, htp, -, -, -, -, hr⟩ := fact m hm hob
      exact ⟨tp, htp, fun a h ↦ by rw [hr] at h; cases h⟩)
    (fun m hm hob hb ↦ by
      obtain ⟨tp, -, -, -, -, -, -, -, htp, -, -, -, -, hr⟩ := fact m hm hob
      exact hen m p tp htp (fun a h ↦ by rw [hr] at h; cases h) hb)
    (fun m hm hob hob' _ hs ↦ by
      obtain ⟨tp, Hb, fl, ls, ms, ps, jc, hI, htp, hpw, hn, ⟨c, hprog⟩, hw, hr⟩ := fact m hm hob
      obtain ⟨tp', -, -, -, -, -, -, -, htp', -, hn', -⟩ := fact (m + 1) (by omega) hob'
      exact ⟨tp, tp', htp, htp', busy_step hC hcls hdc hI (hinv m).2 (hnS m) htp hn hprog hw hr hs
        (fun ⟨_, h, _⟩ ↦ h _ hpw) htp' hn'⟩)
  exact Classical.byContradiction fun h ↦ hnob fun m' h1 _ ↦ Classical.byContradiction fun h' ↦ h ⟨m', h1, h'⟩

/-- Thread `j` is a claim asleep. -/
def Bad (C : Cls L) (S : Sys L M B G) (j : Nat) : Prop :=
  ∃ t a, S.thr j = some t ∧ t.mode = .asleep a ∧ C.ph t.st = none

include hC hcls hdc hf hinv hnS hen in
/-- **From some moment on only free workers sleep** (`Modes`): a claim asleep then was asleep, as it is, since the
moment no word runs (`no_new_sleep`), and it wakes (`sleeper_wakes`); a thread at a phase sleeps only at a free
worker's (`hsl`). -/
theorem modes_after (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) {K : Nat}
    (hK : ∀ m, K ≤ m → NoRunS A R P (r.s m)) : ∃ K', K ≤ K' ∧ ∀ m, K' ≤ m → Modes C (r.s m) := by
  -- a claim asleep at `m + d` was so, the same, at `m`
  have hback : ∀ m, K ≤ m → ∀ d j, Bad C (r.s (m + d)) j → (r.s (m + d)).thr j = (r.s m).thr j := by
    intro m hm d j
    induction d with
    | zero => exact fun _ ↦ rfl
    | succ d ih =>
      rintro ⟨t, a, ht, ha, hn⟩
      have h := no_new_sleep hC hcls hinv hnS ((hK (m + d) (by omega)).1) ht ha hn
      rw [ht, ← ih ⟨t, a, h, ha, hn⟩, h]
  have hone : ∀ j, ∃ Kj, K ≤ Kj ∧ ∀ m, Kj ≤ m → ¬ Bad C (r.s m) j := by
    intro j
    by_cases hb : Bad C (r.s K) j
    · obtain ⟨t, a, ht, ha, hn⟩ := hb
      obtain ⟨m0, hm0, hw⟩ := sleeper_wakes hC hcls hdc hf hinv hnS hen hK (Nat.le_refl _) ht ha hn
      refine ⟨m0, hm0, fun m hm hbm ↦ hw ⟨t, ?_, ha⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm0
      have h1 := hback K (Nat.le_refl _) (e + d) j (by rwa [← Nat.add_assoc])
      have h2 := hback (K + e) (by omega) d j hbm
      rw [← h2, Nat.add_assoc, h1, ht]
    · refine ⟨K, Nat.le_refl _, fun m hm hbm ↦ hb ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨t, a, ht, ha, hn⟩ := hbm
      exact ⟨t, a, by rw [← hback K (Nat.le_refl _) d j ⟨t, a, ht, ha, hn⟩, ht], ha, hn⟩
  have hall : ∀ N, ∃ K', K ≤ K' ∧ ∀ m, K' ≤ m → ∀ j < N, ¬ Bad C (r.s m) j := by
    intro N
    induction N with
    | zero => exact ⟨K, Nat.le_refl _, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨K1, hK1, h1⟩ := ih
      obtain ⟨K2, hK2, h2⟩ := hone N
      refine ⟨max K1 K2, by omega, fun m hm j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact h1 m (by omega) j hj
      · exact h2 m (by omega)
  obtain ⟨K', hK', h⟩ := hall P.T
  refine ⟨K', hK', fun m hm j t a ht ha ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, hI⟩ := (hinv m).1
  have hj := (thr_ls hI.1 ht).1
  cases hp : C.ph t.st with
  | none => exact absurd ⟨t, a, ht, ha, hp⟩ (h m hm j hj)
  | some p => exact ⟨p, rfl, hsl _ _ hp (hI.2.2.2.2.2.2.2.1.run.wt j hj t ht (by rw [ha]; simp)).1⟩

end

/-- **Thread 0 reaches `out`, or a thread stops**: in a fair run from a state of the invariant, for an instance
whose moves that stay at a phase lower `μ` (`Dec`), as do its claims' steps but a shared word's waiter's (`DecC`),
where only a free worker's state waits on a futex, and at whose invariant's states a running thread with an empty
buffer steps or stands at a stop and a woken one returns from its wait, along which every worker's start ends for
good (`hse`: owed to the start's liveness, no landed theorem gives it yet). From some moment on no worker is in its
start, no shared word runs and only free workers sleep (`no_run_after`, `modes_after`); `live_from` runs from
there. -/
theorem live_out (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc)
    {μ : L → Nat} (hdec : Dec A R C P μ) (hdc : DecC A R C P Prog μ)
    (hsl : ∀ l p, C.ph l = some p → A.wait l ≠ none → p.free) (hT : 0 < P.T)
    {Stp : L → Prop}
    (hsafe : ∀ S, Inv A R C P V Prog Post Lo St S → ∀ i t, S.thr i = some t → t.mode = .run → S.buf i = [] →
      (∃ S', Step A i S S') ∨ Stp t.st)
    (hwoke : ∀ S, Inv A R C P V Prog Post Lo St S → ∀ i t, S.thr i = some t → t.mode = .woken →
      ∃ S', Step A i S S')
    {r : Run A} (hf : r.Fair) (h0 : Inv A R C P V Prog Post Lo St (r.s 0)) (hl0 : Lc (r.s 0).lib)
    (hse : ∀ i, i < P.T → ∀ n, ∃ m, n ≤ m ∧ ∀ d H, ¬ St i H (r.s (m + d))) :
    ∃ n, (∃ t, (r.s n).thr 0 = some t ∧ C.ph t.st = some .out) ∨ ∃ i t, (r.s n).thr i = some t ∧ Stp t.st := by
  apply Classical.byContradiction
  intro hH
  have hno : ∀ k t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out := fun k t ht ho ↦ hH ⟨k, .inl ⟨t, ht, ho⟩⟩
  have hns : ∀ k i t, (r.s k).thr i = some t → ¬ Stp t.st := fun k i t ht hs ↦ hH ⟨k, .inr ⟨i, t, ht, hs⟩⟩
  have hinv : ∀ k, Inv A R C P V Prog Post Lo St (r.s k) ∧ Lc (r.s k).lib := fun k ↦
    inv_upto hL hC hok hcls hHC hSt h0 hl0 (n := k) (fun k' _ t ht ↦ hno k' t ht) k (Nat.le_refl _)
  -- from some moment `K0` on no worker is in its start
  have hK0 : ∀ N, N ≤ P.T → ∃ K0, ∀ m, K0 ≤ m → ∀ i < N, ∀ H, ¬ St i H (r.s m) := by
    intro N
    induction N with
    | zero => exact fun _ ↦ ⟨0, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro hN
      obtain ⟨K1, h1⟩ := ih (by omega)
      obtain ⟨K2, -, h2⟩ := hse N (by omega) 0
      refine ⟨max K1 K2, fun m hm i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact h1 m (by omega) i hi
      · intro H; have := h2 (m - K2) H; rwa [show K2 + (m - K2) = m by omega] at this
  obtain ⟨K0, hK0⟩ := hK0 P.T (Nat.le_refl _)
  let r0 := runAfter r K0
  have hinv0 : ∀ k, Inv A R C P V Prog Post Lo St (r0.s k) ∧ Lc (r0.s k).lib := fun k ↦ hinv (K0 + k)
  have hnS : ∀ k i, i < P.T → ∀ H, ¬ St i H (r0.s k) := fun k i hi ↦ hK0 (K0 + k) (by omega) i hi
  have hno0 : ∀ k t, (r0.s k).thr 0 = some t → C.ph t.st ≠ some .out := fun k ↦ hno (K0 + k)
  have hen : ∀ k i t, (r.s k).thr i = some t → (∀ a, t.mode ≠ .asleep a) → (r.s k).buf i = [] →
      ∃ S', Step A i (r.s k) S' := fun k i t ht ha hb ↦ by
    cases hm : t.mode with
    | run => exact (hsafe _ (hinv k).1 i t ht hm hb).resolve_right (hns k i t ht)
    | woken => exact hwoke _ (hinv k).1 i t ht hm
    | asleep a => exact absurd hm (ha a)
  have hen0 : ∀ k i t, (r0.s k).thr i = some t → (∀ a, t.mode ≠ .asleep a) → (r0.s k).buf i = [] →
      ∃ S', Step A i (r0.s k) S' := fun k ↦ hen (K0 + k)
  have hf0 := fair_after hf K0
  obtain ⟨K, hK⟩ := no_run_after hL hC hok hcls hHC hSt hdc hf0 hinv0 hnS hno0 hen0
  obtain ⟨K', hK', hmo⟩ := modes_after hC hcls hdc hf0 hinv0 hnS hen0 hsl hK
  exact live_from hL hC hok hcls hSt hdec hdc hsl hT (r := runAfter r0 K') (fair_after hf0 K')
    (fun k ↦ hinv0 (K' + k)) (fun k ↦ hmo (K' + k) (by omega)) (fun k ↦ hK (K' + k) (by omega))
    (fun k ↦ hen0 (K' + k)) (fun k ↦ hno0 (K' + k)) fun i hi n ↦ ⟨n, (Nat.le_refl _), fun d ↦ hnS (K' + (n + d)) i hi⟩

end ProverAsm.Threads.Inv.Gen
