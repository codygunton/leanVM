import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Out

/-!
# WINDOW's general half: before `out` by the invariant, after it by the pool's legal state

For any `Arch` read faithfully whose steps are classified:

- `inv_reachPre`: the invariant at every state reached from one of its states before a stop or thread 0's arrival at
  `out` (`ReachPre` with `out` among the stops), so a safety fact of the invariant's states holds there;
- `PoolOk`: the pool's legal state (`Legal`) with the workers there at their phases; `inv_poolOk`: it holds at `out`;
- `pool_move`: a move keeps it when it is a worker's, or another thread's leaving the generation and the entry word in
  memory (thread 0 after `out`, keeping its discipline); `pool_run`: so along a run;
- `pool_safe`, `pool_keep`: at each such state each worker, free, steps as a free worker does, and no worker's
  buffer holds a byte apart from the free workers' own (thread 0's, with the layout's `Cls.own` apart from them).
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc : G → Prop}

/-! ## Before `out` -/

/-- `ReachPre` with fewer stops is `ReachPre` with more. -/
theorem reachPre_mono {Stp Stp' : L → Prop} (hs : ∀ l, Stp' l → Stp l) {S0 S : Sys L M B G}
    (h : ReachPre A Stp S0 S) : ReachPre A Stp' S0 S := by
  induction h with
  | refl => exact .refl _
  | tail i _ hns hs' ih => exact .tail i ih (fun j t ht h' ↦ hns j t ht (hs _ h')) hs'
  | flush i _ hns hf ih => exact .flush i ih (fun j t ht h' ↦ hns j t ht (hs _ h')) hf

/-- **The invariant at every state reached before a stop or thread 0's arrival at `out`.** -/
theorem inv_reachPre (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P)
    (hHC : HeldCls A R C P Lo) {Stp : L → Prop} {S0 S : Sys L M B G} (h0 : Inv A R C P V Prog Post Lo S0) (hl0 : Lc S0.lib)
    (h : ReachPre A (fun l ↦ Stp l ∨ C.ph l = some .out) S0 S) : Inv A R C P V Prog Post Lo S ∧ Lc S.lib := by
  induction h with
  | refl => exact ⟨h0, hl0⟩
  | tail i _ hns hs ih =>
    exact ⟨inv_move hL hC hok hcls hHC ih.1 ih.2 (.inr ⟨hs, fun t ht ho ↦ hns i t ht (.inr ho)⟩),
      lc_move hC hcls ih.1 ih.2 (.inl hs)⟩
  | flush i _ _ hf ih => exact ⟨inv_move hL hC hok hcls hHC ih.1 ih.2 (.inl hf), lc_move hC hcls ih.1 ih.2 (.inr hf)⟩

/-! ## After `out` -/

/-- **Another thread's step leaves thread `j`**: its state, its pointer and its buffer (a wake changes a mode). -/
theorem step_other {S S' : Sys L M B G} {i j : Nat} (h : Step A i S S') (hji : j ≠ i) {t : Thr L}
    (ht : S.thr j = some t) : (∃ t', S'.thr j = some t' ∧ t'.st = t.st ∧ t'.tb = t.tb) ∧ S'.buf j = S.buf j := by
  cases h with
  | exec => ?_
  | execD => ?_
  | sleep => ?_
  | spurious => ?_
  | resume => ?_
  | wake W R =>
    refine ⟨?_, rfl⟩
    simp only [hji, ↓reduceIte, ht, Option.map_some]
    split <;> (try split) <;> exact ⟨_, rfl, rfl, rfl⟩
  | spawn k _ _ _ hk =>
    have hjk : j ≠ k := fun h ↦ by subst h; rw [hk] at ht; cases ht
    exact ⟨⟨t, by simp [hji, hjk, ht], rfl, rfl⟩, by simp [hjk]⟩
  all_goals exact ⟨⟨t, by simp [Sys.set, hji, ht], rfl, rfl⟩, by simp [Sys.set, hji]⟩

/-- **The pool's legal state at `S`**: the workers there at their phases, `Legal`. -/
def PoolOk (R : Rd M B) (C : Cls L) (P : Site) (S : Sys L M B G) : Prop :=
  ∃ (ps : Nat → Ph) (ls : Nat → L),
    (∀ j, 1 ≤ j → j < P.T → (S.thr j).map Thr.st = some (ls j) ∧ C.ph (ls j) = some (ps j)) ∧ Legal R C P S ps ls

/-- **At thread 0's arrival at `out`, the pool is legal.** -/
theorem inv_poolOk (hC : Claims A R C P V Prog Post Lc Lo) (hL : Laws A R) {S : Sys L M B G}
    (hI : Inv A R C P V Prog Post Lo S) {t : Thr L} (ht : S.thr 0 = some t) (ho : C.ph t.st = some .out) :
    PoolOk R C P S := by
  obtain ⟨ls, ps, hthr, hph, -, hlg, -⟩ := inv_out hC hL hI ht ho
  exact ⟨ps, ls, fun j _ hj ↦ ⟨by rw [hthr j]; simp [hj], (hph j hj).1⟩, hlg⟩

/-- The pool's legal state reads the workers' states and buffers, and memory at the generation and the entry word. -/
theorem legal_same {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} (hlg : Legal R C P S ps ls)
    (hthr : ∀ j t, 1 ≤ j → j < P.T → S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hbuf : ∀ j, 1 ≤ j → j < P.T → ∀ e ∈ (S'.buf j).flatten, e ∈ (S.buf j).flatten)
    (hm : Agree R (fun x ↦ In8 P.gen x ∨ In8 P.ent x) S'.mem S.mem) : Legal R C P S' ps ls where
  free := hlg.free
  rem i h1 hi hs := by rw [W_congr fun x hx ↦ hm x (.inl hx)]; exact hlg.rem i h1 hi hs
  off i h1 hi e he := hlg.off i h1 hi e (hbuf i h1 hi e he)
  own i h1 hi := by
    obtain ⟨t, ht, ho⟩ := hlg.own i h1 hi
    obtain ⟨t', ht', he⟩ := hthr i t h1 hi ht
    exact ⟨t', ht', fun e hb ↦ by rw [he]; exact ho e (hbuf i h1 hi e hb)⟩
  closed := by rw [W_congr fun x hx ↦ hm x (.inr hx)]; exact hlg.closed

/-- **A move keeps the pool's legal state**: a worker's (a flush lands an entry off the tracked bytes; a step is
classified), or another thread's that leaves the generation and the entry word in memory. -/
theorem pool_move (hL : Laws A R) (hcls : Classified A R C P) {S S' : Sys L M B G} {i : Nat}
    (hp : PoolOk R C P S) (h : Step A i S S' ∨ Flush A i S S')
    (hq : (i = 0 ∨ P.T ≤ i) → Agree R (fun x ↦ In8 P.gen x ∨ In8 P.ent x) S'.mem S.mem) : PoolOk R C P S' := by
  obtain ⟨ps, ls, hth, hlg⟩ := hp
  have hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t ∧ t.st = ls j := fun j h1 hj ↦ by
    have := (hth j h1 hj).1
    obtain ⟨t, ht⟩ := thr_some this
    rw [ht] at this; exact ⟨t, ht, Option.some.inj this⟩
  by_cases hw : i = 0 ∨ P.T ≤ i
  · -- another thread's move: the workers' states and buffers stay
    have hoth : ∀ j, 1 ≤ j → j < P.T → ∀ t, S.thr j = some t →
        (∃ t', S'.thr j = some t' ∧ t'.st = t.st ∧ t'.tb = t.tb) ∧ S'.buf j = S.buf j := fun j h1 hj t ht ↦ by
      have hji : j ≠ i := by omega
      rcases h with hs | hf
      · exact step_other hs hji ht
      · obtain ⟨hthr', -, hbj, -⟩ := flush_shape hf
        exact ⟨⟨t, by rw [hthr']; exact ht, rfl, rfl⟩, hbj j hji⟩
    refine ⟨ps, ls, fun j h1 hj ↦ ⟨?_, (hth j h1 hj).2⟩,
      legal_same hlg (fun j t h1 hj ht ↦ (hoth j h1 hj t ht).1.imp fun _ h ↦ ⟨h.1, h.2.2⟩)
        (fun j h1 hj e he ↦ let ⟨t, ht, _⟩ := hex j h1 hj; by rwa [(hoth j h1 hj t ht).2] at he) (hq hw)⟩
    obtain ⟨t, ht, hst⟩ := hex j h1 hj
    obtain ⟨⟨t', ht', hs', -⟩, -⟩ := hoth j h1 hj t ht
    rw [ht', Option.map_some, hs', hst]
  · have h1 : 1 ≤ i := by omega
    have hi : i < P.T := by omega
    obtain ⟨t, ht, hst⟩ := hex i h1 hi
    have hph : C.ph t.st = some (ps i) := by rw [hst]; exact (hth i h1 hi).2
    rcases h with hs | hf
    · rcases step_shape hs ht with ⟨hm, hb, hthm⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, hlj⟩ |
          ⟨g, l, es, hb0, hmv, hm, hb, hbj, hli, hlj⟩ | ⟨g, l, m, o, hsp⟩
      · refine ⟨ps, ls, fun j h1 hj ↦ ⟨by rw [hthm]; exact (hth j h1 hj).1, (hth j h1 hj).2⟩,
          legal_same hlg (fun j t h1 hj ht ↦ step_tb hs ht) (fun j _ _ e he ↦ by rwa [hb] at he)
            (fun x _ ↦ by rw [hm])⟩
      · rw [hst] at hd hmv hm hb hph
        obtain ⟨p', hl, hlg', -⟩ := legal_step hL hcls hlg h1 hi hph ht ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv
          fun _ _ ↦ step_tb hs
        refine ⟨upd ps i p', upd ls i l, fun j h1 hj ↦ ?_, hlg'⟩
        by_cases hji : j = i
        · subst hji; simp [hli, hl]
        · rw [hlj j hji, upd_ne ls l hji, upd_ne ps p' hji]; exact hth j h1 hj
      · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
        rw [hst, ← hv] at hmv
        rw [hst] at hph
        obtain ⟨p', hl, hlg', -⟩ := legal_step hL hcls hlg h1 hi hph ht ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv
          fun _ _ ↦ step_tb hs
        refine ⟨upd ps i p', upd ls i l, fun j h1 hj ↦ ?_, hlg'⟩
        by_cases hji : j = i
        · subst hji; simp [hli, hl]
        · rw [hlj j hji, upd_ne ls l hji, upd_ne ps p' hji]; exact hth j h1 hj
      · exact absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hph]; simp)
    · -- a worker's flush lands an entry off the tracked bytes
      obtain ⟨hthr', -, -, hc | ⟨b, g1, e, g2, c, hb, -, hm, -⟩⟩ := flush_shape hf
      all_goals refine ⟨ps, ls, fun j h1 hj ↦ by rw [hthr']; exact hth j h1 hj,
        legal_same hlg (fun j t _ _ ht ↦ ⟨t, by rw [hthr']; exact ht, rfl⟩) (fun j _ _ ↦ flush_sub hf j) ?_⟩
      · obtain ⟨c, -, -, hm⟩ := hc
        exact fun x _ ↦ by rw [hm]
      · have he : e ∈ (S.buf i).flatten := by rw [hb]; simp
        intro x hx
        rw [hm, hL.apply, lastV_nn fun hn ↦ hlg.off i h1 hi e he x hn
          (hx.elim Site.trk_gen Site.trk_ent)]

/-- **Along a run, the pool stays legal** from a moment `n` at which it is, up to `k`, while every move of a thread
that is no worker (thread 0, or a thread the pool does not count) leaves the generation and the entry word in
memory. -/
theorem pool_run (hL : Laws A R) (hcls : Classified A R C P) {r : Run A} {n : Nat} (hn : PoolOk R C P (r.s n))
    (hq : ∀ j, n ≤ j → (r.who j = 0 ∨ P.T ≤ r.who j) →
      Agree R (fun x ↦ In8 P.gen x ∨ In8 P.ent x) (r.s (j + 1)).mem (r.s j).mem) :
    ∀ k, n ≤ k → PoolOk R C P (r.s k)
  | k, hk => by
    induction k with
    | zero => rw [show n = 0 by omega] at hn; exact hn
    | succ k ih =>
      by_cases hnk : n = k + 1
      · rw [← hnk]; exact hn
      · have ih := ih (by omega)
        rcases r.next k with hs | hf | ⟨-, -, he⟩
        · exact pool_move hL hcls ih (.inl hs) (hq k (by omega))
        · exact pool_move hL hcls ih (.inr hf) (hq k (by omega))
        · rw [he]; exact ih

/-- **Each free worker steps as a free worker does**: at the pool's legal state, a worker running with an empty
buffer steps or stands at a stop, given that of every free phase's state. -/
theorem pool_safe {Stp : L → Prop}
    (hfs : ∀ (S : Sys L M B G) i t p, S.thr i = some t → t.mode = .run → S.buf i = [] → C.ph t.st = some p →
      p.free → (∃ S', Step A i S S') ∨ Stp t.st)
    {S : Sys L M B G} (hp : PoolOk R C P S) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) {t : Thr L}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hb : S.buf i = []) : (∃ S', Step A i S S') ∨ Stp t.st := by
  obtain ⟨ps, ls, hth, hlg⟩ := hp
  have h := (hth i h1 hi).1
  rw [ht, Option.map_some, Option.some.injEq] at h
  exact hfs S i t (ps i) ht hr hb (by rw [h]; exact (hth i h1 hi).2) (hlg.free i h1 hi)

/-- **No worker's buffer holds a byte of `Mine`** at the pool's legal state, when no byte a free worker may write
(`Cls.own`) is one. -/
theorem pool_keep {Mine : BitVec 64 → Prop} (hap : ∀ tb x, C.own tb x → ¬ Mine x) {S : Sys L M B G}
    (hp : PoolOk R C P S) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) : Off R Mine (S.buf i).flatten := by
  obtain ⟨_, _, -, hlg⟩ := hp
  obtain ⟨t, -, ho⟩ := hlg.own i h1 hi
  exact fun e he x hn ↦ hap t.tb x (ho e he x hn)

end ProverAsm.Threads.Inv.Gen
