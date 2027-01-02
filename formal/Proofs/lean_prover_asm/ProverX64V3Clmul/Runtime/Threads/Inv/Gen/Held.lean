import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Flush

/-!
# The bytes the threads hold, kept by every move

`HeldOk` (the ghost `Hb`: the blocks each thread took from the library in its claims) along one move:

- `held_flush`: a flush keeps it, and every thread's view of the bytes it holds (its own group-mates by `HeldOk.td`);
- `run_step`: a step keeps "a thread that is not running is at a futex wait" (`HeldOk.run`);
- `held_phase`: a move of a thread at a phase (`HeldCls`) keeps it, the held bytes as they were;
- `held_claim`: a claim's step (`HStep`) keeps it, the claimer holding `H'` after it, when no other thread's buffer
  holds an entry on a region the step takes from the library (`Step.exec`'s `gives`, `step_shape_lib`);
- `others_free_apart`: so a move of a thread other than `i` gives back to the library no byte that `i` holds.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {Lc Lw : G → Prop}
  {Hb : Nat → BitVec 64 → Prop} {Lo : G → BitVec 64 → Prop}

theorem step_thr {S S' : Sys L M B G} {i : Nat} (h : Step A i S S') : ∃ t, S.thr i = some t := by
  cases h <;> exact ⟨_, by assumption⟩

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

/-- **A wake of a count above the number of every sleeper on its word leaves none asleep on it** (`Step.wake`'s count
form): each is woken or found off the queue. -/
theorem wake_all {S S' : Sys L M B G} {i : Nat} {t : Thr L} {a : BitVec 64} {n : Nat} (h : Step A i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hwk : A.wake t.st = some (a, n)) (hwt : A.wait t.st = none)
    (hsp : ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) (hlt : ∀ j, S.Asleep a j → j < n) :
    ∀ j, ¬ S'.Asleep a j := by
  rintro j ⟨tj, htj, hja⟩
  cases h with
  | exec ht' _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | execD ht' _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact hsp _ _ _ _ hs
  | wake W Rq ht' _ _ hk _ _ hW hR hne =>
    rw [ht] at ht'; cases ht'
    rw [hwk] at hk; cases hk
    simp only at htj
    split at htj
    · cases htj; simp [hr] at hja
    · split at htj
      · next hWj => obtain ⟨t0, h0, -⟩ := hW j hWj; simp [h0] at htj; subst htj; cases hja
      · next hnW =>
        split at htj
        · next hRj => obtain ⟨⟨t0, h0, -⟩, -⟩ := hR j hRj; simp [h0] at htj; subst htj; cases hja
        · next hnR =>
          rcases hne with hall | ⟨ws, hnd, -, hn, hws⟩
          · exact hnW (hall j ⟨tj, htj, hja⟩ hnR)
          · exact hnW (hws j (mem_of_nodup_lt hnd (fun x hx ↦ hlt x (hW x (hws x hx))) hn (hlt j ⟨tj, htj, hja⟩)))

/-- **A sleeper after a step slept before it, or is the mover, which slept on its value in unchanged memory.** -/
theorem asleep_step {S S' : Sys L M B G} {i j : Nat} {t' : Thr L} {a : BitVec 64} (h : Step A i S S')
    (hsp : ∀ t, S.thr i = some t → ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o)
    (ht' : S'.thr j = some t') (ha : t'.mode = .asleep a) : (j ≠ i ∧ S.thr j = some t') ∨
      (j = i ∧ S'.mem = S.mem ∧ ∃ t v, S.thr i = some t ∧ t.st = t'.st ∧ A.wait t.st = some (a, v) ∧
        A.word S.mem a = v) := by
  cases h with
  | sleep hti _ _ hw0 hv0 =>
    simp only [Sys.set] at ht'
    split at ht'
    · next hji => subst hji; cases ht'; cases ha; exact .inr ⟨rfl, rfl, _, _, hti, rfl, hw0, hv0⟩
    · next hji => exact .inl ⟨hji, ht'⟩
  | wake W Rq hti hr _ _ _ _ hW hR _ =>
    simp only at ht'
    split at ht'
    · cases ht'; simp [hr] at ha
    · next hji =>
      split at ht'
      · next hWj => obtain ⟨t0, h0, -⟩ := hW j hWj; simp [h0] at ht'; subst ht'; cases ha
      · split at ht'
        · next hRj => obtain ⟨⟨t0, h0, -⟩, -⟩ := hR j hRj; simp [h0] at ht'; subst ht'; cases ha
        · exact .inl ⟨hji, ht'⟩
  | spawn k hti _ _ _ hs => exact absurd hs (hsp _ hti _ _ _ _)
  | exec _ hr =>
    simp only [Sys.set] at ht'
    split at ht'
    · cases ht'; simp [hr] at ha
    · next hji => exact .inl ⟨hji, ht'⟩
  | execD _ hr =>
    simp only [Sys.set] at ht'
    split at ht'
    · cases ht'; simp [hr] at ha
    · next hji => exact .inl ⟨hji, ht'⟩
  | spurious =>
    simp only [Sys.set] at ht'
    split at ht'
    · cases ht'; simp at ha
    · next hji => exact .inl ⟨hji, ht'⟩
  | resume =>
    simp only [Sys.set] at ht'
    split at ht'
    · cases ht'; simp at ha
    · next hji => exact .inl ⟨hji, ht'⟩

/-- **The one lemma: a sleeper whose word left the value it slept on has a wake pending, by the mover** (`Pend`, for
any sleepers `Tr` and any record `Pw` of the wakes owed: the `Once` words' and the pool's). A step of thread `i`, which
spawns nothing, keeps it when the mover owes a wake on the word of a sleeper of `Tr` whose value it changes (`hw`) and
keeps each wake it owes or leaves no sleeper on its word (`hk`): a new sleeper slept on its value, another thread's
state and owed wakes stay. The `Once` words use it with `wake_all` (count `i32::MAX`, `OnceCallWalk.wake_count`), the
pool's parker words with `wake_single` (count `1`): `pend_one`. -/
theorem pend_step {Tr : L → BitVec 64 → Nat → Prop} {Pw : L → BitVec 64 → Prop} {S S' : Sys L M B G} {i : Nat}
    (hp : Pend A Tr Pw S) (h : Step A i S S')
    (hsp : ∀ t, S.thr i = some t → ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o)
    (hw : ∀ j tj a v, j ≠ i → S.thr j = some tj → tj.mode = .asleep a → A.wait tj.st = some (a, v) →
      Tr tj.st a v → A.word S.mem a = v → A.word S'.mem a ≠ v → ∃ t', S'.thr i = some t' ∧ Pw t'.st a)
    (hk : ∀ t a, S.thr i = some t → Pw t.st a → (∃ t', S'.thr i = some t' ∧ Pw t'.st a) ∨ ∀ j, ¬ S'.Asleep a j) :
    Pend A Tr Pw S' := by
  intro j t' a ht' ha
  obtain ⟨hji, htj⟩ | ⟨rfl, hm, t, v, hti, hst, hwt, hv⟩ := asleep_step h hsp ht' ha
  · obtain ⟨v, hwt, hpd⟩ := hp j t' a htj ha
    refine ⟨v, hwt, fun htr ↦ ?_⟩
    rcases hpd htr with hv | ⟨p, tp, htp, hpw⟩
    · by_cases hv' : A.word S'.mem a = v
      · exact .inl hv'
      · obtain ⟨t'', h1, h2⟩ := hw j t' a v hji htj ha hwt htr hv hv'
        exact .inr ⟨i, t'', h1, h2⟩
    · by_cases hpi : p = i
      · subst hpi
        rcases hk tp a htp hpw with ⟨t'', h1, h2⟩ | hno
        · exact .inr ⟨p, t'', h1, h2⟩
        · exact absurd ⟨t', ht', ha⟩ (hno j)
      · obtain ⟨⟨t'', h1, h2, -⟩, -⟩ := step_other h hpi htp
        exact .inr ⟨p, t'', h1, h2 ▸ hpw⟩
  · exact ⟨v, hst ▸ hwt, fun _ ↦ .inl (hm ▸ hv)⟩

/-- **A wake of count at least one leaves none asleep on a word with at most one sleeper** (`Step.wake`'s count form:
the queue's first is the one sleeper). The pool's parker words: only the worker that owns one parks on it, and the
dispatcher wakes it with count `1` (`eoW_count`, `xwakeW_count`, `skipW_count`). -/
theorem wake_single {S S' : Sys L M B G} {i : Nat} {t : Thr L} {a : BitVec 64} {n : Nat} (h : Step A i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hwk : A.wake t.st = some (a, n)) (hwt : A.wait t.st = none)
    (hsp : ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) (hn : 1 ≤ n)
    (hone : ∀ j j', S.Asleep a j → S.Asleep a j' → j = j') : ∀ j, ¬ S'.Asleep a j := by
  rintro j ⟨tj, htj, hja⟩
  cases h with
  | exec ht' _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | execD ht' _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact hsp _ _ _ _ hs
  | wake W Rq ht' _ _ hk _ _ hW hR hne =>
    rw [ht] at ht'; cases ht'
    rw [hwk] at hk; cases hk
    simp only at htj
    split at htj
    · cases htj; simp [hr] at hja
    · split at htj
      · next hWj => obtain ⟨t0, h0, -⟩ := hW j hWj; simp [h0] at htj; subst htj; cases hja
      · next hnW =>
        split at htj
        · next hRj => obtain ⟨⟨t0, h0, -⟩, -⟩ := hR j hRj; simp [h0] at htj; subst htj; cases hja
        · next hnR =>
          rcases hne with hall | ⟨ws, -, -, hlen, hws⟩
          · exact hnW (hall j ⟨tj, htj, hja⟩ hnR)
          · have hx := List.head_mem (List.ne_nil_of_length_pos (by omega : 0 < ws.length))
            have hj := hone _ j (hW _ (hws _ hx)) ⟨tj, htj, hja⟩
            exact hnW (hj ▸ hws _ hx)

/-- **`pend_step` with a wake of one** (the pool's parker words): the mover's owed wake on `a` is kept, or done by a
wake of count at least one while at most one thread sleeps on `a` (`wake_single`). -/
theorem pend_one {Tr : L → BitVec 64 → Nat → Prop} {Pw : L → BitVec 64 → Prop} {S S' : Sys L M B G} {i : Nat}
    (hp : Pend A Tr Pw S) (h : Step A i S S')
    (hsp : ∀ t, S.thr i = some t → ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o)
    (hw : ∀ j tj a v, j ≠ i → S.thr j = some tj → tj.mode = .asleep a → A.wait tj.st = some (a, v) →
      Tr tj.st a v → A.word S.mem a = v → A.word S'.mem a ≠ v → ∃ t', S'.thr i = some t' ∧ Pw t'.st a)
    (hone : ∀ t a, S.thr i = some t → Pw t.st a → ∀ j j', S.Asleep a j → S.Asleep a j' → j = j')
    (hk : ∀ t a, S.thr i = some t → Pw t.st a → (∃ t', S'.thr i = some t' ∧ Pw t'.st a) ∨
      (t.mode = .run ∧ A.wait t.st = none ∧ ∃ n, A.wake t.st = some (a, n) ∧ 1 ≤ n)) :
    Pend A Tr Pw S' :=
  pend_step hp h hsp hw fun t a ht hpw ↦ (hk t a ht hpw).imp id fun ⟨hr, hwt, _, hwk, hn⟩ ↦
    wake_single h ht hr hwk hwt (hsp t ht) hn (hone t a ht hpw)

/-- **`RunOk` stays when the threads and the shared words do, and a buffer changes only if it held an entry** (a
flush). -/
theorem RunOk.same {S S' : Sys L M B G} (h : RunOk A R C P Hb S) (ht : S'.thr = S.thr)
    (hb : ∀ j, S'.buf j ≠ S.buf j → S.buf j ≠ [])
    (hv : ∀ k < P.ns, (P.sh k).v (R.byte S'.mem) = (P.sh k).v (R.byte S.mem))
    (hwd : ∀ k < P.ns, ∀ m, A.word m (P.sh k).fa = (P.sh k).v (R.byte m)) : RunOk A R C P Hb S' := by
  refine ⟨fun i hi t h' hm ↦ ?_, fun j t a hj ha ↦ ?_, fun k hk hi hd ↦ ?_⟩
  · obtain ⟨hw, hb0⟩ := h.wt i hi t (ht ▸ h') hm
    exact ⟨hw, Classical.byContradiction fun hne ↦ hb i (fun he ↦ hne (he.trans hb0)) hb0⟩
  · rw [ht] at hj
    obtain ⟨v, hw, hp⟩ := h.sl j t a hj ha
    refine ⟨v, hw, fun htr ↦ ?_⟩
    have h1 := hp htr
    obtain ⟨-, k, hk, rfl, -⟩ := htr
    rw [hwd k hk, hv k hk, ← hwd k hk, ht]; exact h1
  · rw [hv k hk] at hi hd; rw [ht]; exact h.rn k hk hi hd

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

/-- `TD` on fewer bytes: those of `X'` that an entry of the group names are in `X`. -/
theorem td_mono {X X' : BitVec 64 → Prop} {g : List B} (h : TD R X g)
    (hx : ∀ e ∈ g, ∀ x, R.Names e x → X' x → X x) : TD R X' g :=
  h.imp_of_mem fun ha _ hab x hx' hn ↦ hab x (hx _ ha x hn hx') hn

/-- **The mover's buffer after a moving step**: its old entries and groups, and the step's held ones. -/
theorem sd_buf {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B} (hsd : SD A S S' i s g es) :
    (∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ e ∈ A.held s g es) ∧
      ∀ g' ∈ S'.buf i, g' ∈ S.buf i ∨ g' = A.held s g es := by
  rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
  · exact ⟨fun e he ↦ by rw [(held_flat hb).1] at he; exact List.mem_append.mp he, (held_flat hb).2⟩
  · rw [hb']; simp

/-- A moving step changes memory only at the bytes its entries name. -/
theorem sd_mem (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B}
    (hsd : SD A S S' i s g es) {x : BitVec 64} (hn : ∀ e ∈ es, ¬ R.Names e x) : R.byte S'.mem x = R.byte S.mem x := by
  rcases hsd.2 with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
  · rw [hm, byte_view hL]; exact lv_off (fun e he ↦ hn e (List.mem_filter.mp he).1) _
  · rw [hm, byte_view hL, lv_off hn]

/-- A moving step adds no entry naming a byte its entries do not name. -/
theorem sd_bufx {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B} (hsd : SD A S S' i s g es)
    {x : BitVec 64} (hn : ∀ e ∈ es, ¬ R.Names e x) (j : Nat) :
    ∀ e ∈ (S'.buf j).flatten, R.Names e x → e ∈ (S.buf j).flatten := fun e he hne ↦ by
  by_cases hji : j = i
  · subst hji
    exact ((sd_buf hsd).1 e he).resolve_right fun h ↦ hn e (held_mem h) hne
  · rwa [hsd.1 j hji] at he

/-- **A free byte stays free** when the library does not take it, no thread newly holds it and no buffer gains an
entry naming it. -/
theorem Free.mv {S S' : Sys L M B G} {Hb' : Nat → BitVec 64 → Prop} {x : BitVec 64} (h : Free R P Hb Lo S x)
    (hlo : Lo S'.lib x → Lo S.lib x) (hhb : ∀ i < P.T, Hb' i x → Hb i x)
    (hbuf : ∀ j, ∀ e ∈ (S'.buf j).flatten, R.Names e x → e ∈ (S.buf j).flatten) : Free R P Hb' Lo S' x :=
  ⟨fun hl ↦ h.1 (hlo hl), fun i hi hb ↦ h.2.1 i hi (hhb i hi hb), fun j hj e he hn ↦ h.2.2 j hj e (hbuf j e he hn) hn⟩

variable (R C P Lo) in
/-- **`HeldOk.rq` and `HeldOk.rg` at `S'`**. -/
def RqOk (S' : Sys L M B G) : Prop :=
  (∀ x, C.rq x → ¬ Lo S'.lib x ∧
    (C.rd (R.byte S'.mem) x → R.byte S'.mem x = C.rv x ∧ ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, ¬ R.Names e x) ∧
    ∀ j < P.T, tbOf S' j ≠ C.rqo x → ∀ e ∈ (S'.buf j).flatten, ¬ R.Names e x) ∧
  ∀ x y, C.rq x → C.rgb x y → ¬ Lo S'.lib y ∧ ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, ¬ R.Names e y

section
variable {S : Sys L M B G} (hh : HeldOk A R C P Hb Lo S)
include hh

/-- **A byte a thread may touch is held by no other thread**: a tracked byte, a private one, one a free worker may
write, one the thread holds, or one of the library's. -/
theorem HeldOk.not_other {i j : Nat} (hi : i < P.T) (hj : j < P.T) (hji : j ≠ i) {x : BitVec 64}
    (hx : P.Trk x ∨ (∃ tb, C.pv tb x) ∨ (∃ tb, C.own tb x) ∨ Hb i x ∨ Lo S.lib x) : ¬ Hb j x := fun hb ↦ by
  obtain ⟨h1, h2, h3, -⟩ := hh.off j hj x hb
  rcases hx with hx | ⟨tb, hx⟩ | ⟨tb, hx⟩ | hx | hx
  · exact h1 hx
  · exact h2 tb hx
  · exact h3 tb hx
  · exact hh.apart i j hi hj (Ne.symm hji) x hx hb
  · exact hh.lib j hj x hb hx

/-- **Each thread's held bytes are `HOk`.** -/
theorem HeldOk.hok {i : Nat} (hi : i < P.T) : HOk C P Lo S.lib (Hb i) := fun x hx ↦ ⟨hh.lib i hi x hx, hh.off i hi x hx⟩

/-- **A move of a thread at a phase names no held byte** (`HeldCls.wr`; the library takes back nothing). -/
theorem HeldOk.phase_names (hHC : HeldCls A R C P Lo) {tb : BitVec 64} {s : L} {p : Ph} {m : M} {g' : G} {l : L}
    {es : List B} (hp : C.ph s = some p) (hsm : SmAg R C tb m s) (hro : RoAg R C (C.roOf p) m)
    (hmv : Moves A tb S.lib (s, m) g' (l, es)) :
    ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, ¬ Hb j x := fun e he x hn j hj hb ↦ by
  obtain ⟨h1, h2, h3, -⟩ := hh.off j hj x hb
  rcases hHC.wr _ _ _ _ _ _ _ _ hp hsm hro hmv e he x hn with h | h | h | h | h
  · exact h1 h
  · exact h2 _ h
  · exact h3 _ h
  · exact hh.lib j hj x hb h
  · exact hh.lib j hj x hb (hHC.lo _ _ _ _ _ _ _ _ hp hsm hro hmv x h)

/-- **Each thread's view of a guard is memory's**: no buffer names a guard's byte. -/
theorem HeldOk.rd_view (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {j : Nat} (hj : j < P.T) {x : BitVec 64}
    (hx : C.rq x) : C.rd (R.byte (S.view A j)) x ↔ C.rd (R.byte S.mem) x :=
  hcls.rdc x _ _ hx fun y hy ↦ by rw [byte_sview hL, lv_off fun e he ↦ (hh.rg x y hx hy).2 j hj e he]

/-- **Each thread's view has the read-only values**: memory has them and no buffer names a read-only byte, nor a
guarded one whose guard reads complete (in the view: memory's). -/
theorem HeldOk.ro_view (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {j : Nat} (hj : j < P.T) :
    RoAg R C C.roA (S.view A j) := fun x hx ↦ by
  rcases hx with hx | ⟨hq, hd⟩
  · rw [byte_sview hL, lv_off fun e he ↦ (hh.ro x hx).1.2.2 j hj e he]; exact (hh.ro x hx).2
  · obtain ⟨hv, hb⟩ := (hh.rq x hq).2.1 ((hh.rd_view hL hcls hj hq).1 hd)
    rw [byte_sview hL, lv_off fun e he ↦ hb j hj e he]; exact hv

/-- **Each thread's view of a read-only byte is its value** (`Cls.ro`): memory has it, and no buffer names it. -/
theorem HeldOk.ro_byte (hL : Laws A R) {j : Nat} (hj : j < P.T) {x : BitVec 64} (hx : C.ro x) :
    R.byte (S.view A j) x = C.rv x := by
  rw [byte_sview hL, lv_off fun e he ↦ (hh.ro x hx).1.2.2 j hj e he]; exact (hh.ro x hx).2

/-- **Two states of the invariant: every thread's views agree on the read-only bytes.** -/
theorem HeldOk.ro_agree (hL : Laws A R) {Hb' : Nat → BitVec 64 → Prop} {S' : Sys L M B G}
    (hh' : HeldOk A R C P Hb' Lo S') {j : Nat} (hj : j < P.T) : Agree R C.ro (S'.view A j) (S.view A j) :=
  fun _ hx ↦ (hh'.ro_byte hL hj hx).trans (hh.ro_byte hL hj hx).symm

/-- **The mover's view after its move agrees on the read-only bytes with the view its step left**, when both states
meet the invariant (U5, read off the new state: no entry of the new buffer names a read-only byte, so each entry
that names one landed, and memory has its value). -/
theorem HeldOk.ro_mover (hL : Laws A R) {Hb' : Nat → BitVec 64 → Prop} {S' : Sys L M B G}
    (hh' : HeldOk A R C P Hb' Lo S') {i : Nat} (hi : i < P.T) {s : L} {g : G} {es : List B}
    (hsd : SD A S S' i s g es) : Agree R C.ro (S'.view A i) (A.view (S.view A i) es) := fun x hx ↦ by
  have hb' : ∀ e ∈ (S'.buf i).flatten, ¬ R.Names e x := fun e he ↦ (hh'.ro x hx).1.2.2 i hi e he
  rw [byte_sview hL S' i x, lv_off hb', byte_view hL x es (S.view A i), byte_sview hL S i x,
    lv_off fun e he ↦ (hh.ro x hx).1.2.2 i hi e he]
  rcases hsd.2 with ⟨-, hm, hbuf⟩ | ⟨-, hm, -⟩
  · rw [hm, byte_view hL x]
    exact lv_filter _ (fun e he hp ↦ hb' e (by
      rw [(held_flat hbuf).1]
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨he, by simp [hp]⟩))) _
  · rw [hm, byte_view hL x]

/-- **Each thread's view has the read-only values of any phase** (`Cls.roOf`). -/
theorem HeldOk.roOf_view (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {j : Nat} (hj : j < P.T) (p : Ph) :
    RoAg R C (C.roOf p) (S.view A j) := hcls.roAg (hh.ro_view hL hcls hj)

/-- **A move that names no guarded read-only byte and no guard's byte keeps `HeldOk.rq`, `HeldOk.rg`**, when memory
keeps those bytes, no buffer gains an entry naming one, the library takes none and the threads keep their pointers. -/
theorem HeldOk.rq_keep (hcls : Classified A R C P Lc Lw) {S' : Sys L M B G}
    (hm : ∀ x, RqB C x → R.byte S'.mem x = R.byte S.mem x)
    (hb : ∀ x, RqB C x → ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, R.Names e x → e ∈ (S.buf j).flatten)
    (hlo : ∀ x, RqB C x → Lo S'.lib x → Lo S.lib x) (htb : ∀ j < P.T, tbOf S' j = tbOf S j) :
    RqOk R C P Lo S' := by
  refine ⟨fun x hx ↦ ?_, fun x y hx hy ↦ ?_⟩
  · have hrd : C.rd (R.byte S'.mem) x ↔ C.rd (R.byte S.mem) x :=
      hcls.rdc x _ _ hx fun y hy ↦ hm y (.inr ⟨x, hx, hy⟩)
    refine ⟨fun hl ↦ (hh.rq x hx).1 (hlo x (.inl hx) hl), fun hd ↦ ?_, fun j hj hne e he hn ↦ ?_⟩
    · obtain ⟨hv, hbb⟩ := (hh.rq x hx).2.1 (hrd.1 hd)
      exact ⟨(hm x (.inl hx)).trans hv, fun j hj e he hn ↦ hbb j hj e (hb x (.inl hx) j hj e he hn) hn⟩
    · exact (hh.rq x hx).2.2 j hj (by rwa [← htb j hj]) e (hb x (.inl hx) j hj e he hn) hn
  · exact ⟨fun hl ↦ (hh.rg x y hx hy).1 (hlo y (.inr ⟨x, hx, hy⟩) hl),
      fun j hj e he hn ↦ (hh.rg x y hx hy).2 j hj e (hb y (.inr ⟨x, hx, hy⟩) j hj e he hn) hn⟩

/-- **A start's move keeps `HeldOk.rq`, `HeldOk.rg`** (`RqSt`): it names a guarded byte only as its owner before the
guard reads complete, a guard's byte only as a locked step; the locked move that completes a guard leaves the byte
its value in memory and the owner's buffer empty, and no other buffer names it (only the owner's could). -/
theorem HeldOk.rq_start (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {S' : Sys L M B G} {i : Nat} (hi : i < P.T)
    {tb : BitVec 64} {s : L} {g' : G} {es : List B} (hsd : SD A S S' i s g' es) (hst : RqSt A R C tb s (S.view A i) es)
    (hlo : ∀ x, RqB C x → Lo S'.lib x → Lo S.lib x) (htbS : ∀ j < P.T, tbOf S' j = tbOf S j) (hti : tbOf S i = tb)
    (hdtb : ∀ j < P.T, j ≠ i → tbOf S j ≠ tb) :
    RqOk R C P Lo S' := by
  obtain ⟨ha, hb, -, hd⟩ := hst
  have hdir : A.direct s → S.view A i = S.mem ∧ S'.mem = A.view S.mem es ∧ S'.buf i = [] := fun h ↦ by
    rcases hsd.2 with ⟨h', -⟩ | ⟨hb0, hm, hb'⟩
    · exact absurd h h'
    · exact ⟨by simp [Sys.view, hb0, Arch.view], hm, hb'⟩
  have hbuf : ∀ j, ∀ e ∈ (S'.buf j).flatten, e ∈ (S.buf j).flatten ∨ (j = i ∧ e ∈ es) := fun j e he ↦ by
    by_cases hji : j = i
    · subst hji
      exact ((sd_buf hsd).1 e he).imp id fun h ↦ ⟨rfl, held_mem h⟩
    · rw [hsd.1 j hji] at he; exact .inl he
  refine ⟨fun x hx ↦ ⟨fun hl ↦ (hh.rq x hx).1 (hlo x (.inl hx) hl), fun hd' ↦ ?_, fun j hj hne e he hn ↦ ?_⟩,
    fun x y hx hy ↦ ⟨fun hl ↦ (hh.rg x y hx hy).1 (hlo y (.inr ⟨x, hx, hy⟩) hl), fun j hj e he hn ↦ ?_⟩⟩
  · have hrdv := hh.rd_view hL hcls hi hx
    -- a move that names `x` does so before its guard reads complete
    have hnx : C.rd (R.byte S.mem) x → ∀ e ∈ es, ¬ R.Names e x := fun h e he hn ↦
      (ha e he x hn hx).2 (hrdv.2 h)
    have hkeep : C.rd (R.byte S.mem) x → ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, ¬ R.Names e x :=
      fun h j hj e he hn ↦ (hbuf j e he).elim (fun h' ↦ ((hh.rq x hx).2.1 h).2 j hj e h' hn)
        fun ⟨_, he'⟩ ↦ hnx h e he' hn
    by_cases hdr : A.direct s
    · obtain ⟨hv, hm, hb'⟩ := hdir hdr
      rw [hm] at hd' ⊢
      by_cases hd0 : C.rd (R.byte S.mem) x
      · rw [byte_view hL, lv_off (hnx hd0)]
        exact ⟨((hh.rq x hx).2.1 hd0).1, hkeep hd0⟩
      · rw [hv] at hd
        obtain ⟨-, htq, hval⟩ := hd x hx hd0 hd'
        refine ⟨hval, fun j hj e he hn ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; rw [hb'] at he; simp at he
        · rw [hsd.1 j hji] at he
          exact (hh.rq x hx).2.2 j hj (htq ▸ hdtb j hj hji) e he hn
    · have hg : ∀ y, C.rgb x y → R.byte S'.mem y = R.byte S.mem y := fun y hy ↦
        sd_mem hL hsd fun e he hn ↦ hdr (hb e he y hn x hx hy).1
      have hd0 : C.rd (R.byte S.mem) x := (hcls.rdc x _ _ hx hg).1 hd'
      rw [sd_mem hL hsd (hnx hd0)]
      exact ⟨((hh.rq x hx).2.1 hd0).1, hkeep hd0⟩
  · rcases hbuf j e he with h | ⟨rfl, he'⟩
    · exact (hh.rq x hx).2.2 j hj (by rwa [← htbS j hj]) e h hn
    · exact hne (by rw [htbS j hj, hti]; exact (ha e he' x hn hx).1)
  · rcases hbuf j e he with h | ⟨rfl, he'⟩
    · exact (hh.rg x y hx hy).2 j hj e h hn
    · rw [(hdir (hb e he' y hn x hx hy).1).2.2] at he; simp at he

/-- **A thread's view of a shared word is memory's**: no buffer names a word's byte. -/
theorem HeldOk.wv_view (hL : Laws A R) (hso : ShOk R C P) {i k : Nat} (hi : i < P.T) (hk : k < P.ns) :
    (P.sh k).v (R.byte (S.view A i)) = wv R P S k :=
  hso.vc k hk _ _ fun x hb ↦ by rw [byte_sview hL]; exact lv_off (fun e he ↦ (hh.sw x ⟨k, hk, hb⟩).2.2 i hi e he) _

/-- **A move of a thread at a phase keeps the shared words**: it names no word's byte (`HeldCls.wr`). -/
theorem HeldOk.phase_wv (hL : Laws A R) (hso : ShOk R C P) (hHC : HeldCls A R C P Lo) {S' : Sys L M B G} {i : Nat}
    {tb : BitVec 64} {s : L} {p : Ph} {m : M} {l : L} {es : List B} (hp : C.ph s = some p) (hsm : SmAg R C tb m s)
    (hro : RoAg R C (C.roOf p) m) (hmv : Moves A tb S.lib (s, m) S'.lib (l, es)) (hsd : SD A S S' i s S'.lib es) :
    ∀ k < P.ns, (P.sh k).v (R.byte S'.mem) = (P.sh k).v (R.byte S.mem) := fun k hk ↦
  hso.vc k hk _ _ fun x hb ↦ sd_mem hL hsd fun e he hn ↦ by
    have hf := hh.sw x ⟨k, hk, hb⟩
    obtain ⟨o1, o2, o3⟩ := hso.off k hk x (.inl hb)
    rcases hHC.wr _ _ _ _ _ _ _ _ hp hsm hro hmv e he x hn with h | h | h | h | h
    · exact o1 h
    · exact o2 _ h
    · exact o3 _ h
    · exact hf.1 h
    · exact hf.1 (hHC.lo _ _ _ _ _ _ _ _ hp hsm hro hmv x h)

/-- **Memory's shared words after a claim's step are those of the view it leaves**: a locked step writes memory as its
view; another names no word's byte (`HStep`: a word's bytes are no thread's and not the library's). -/
theorem HeldOk.claim_wv (hL : Laws A R) (hso : ShOk R C P) {S' : Sys L M B G} {i : Nat} (hi : i < P.T)
    {tb : BitVec 64} {s : L} {es : List B} {H' : BitVec 64 → Prop} (hsd : SD A S S' i s S'.lib es)
    (hhs : HStep A R C P Lo tb s (S.view A i) S.lib S'.lib es (Hb i) H') :
    ∀ k < P.ns, (P.sh k).v (R.byte S'.mem) = (P.sh k).v (R.byte (A.view (S.view A i) es)) := fun k hk ↦ by
  rcases hsd.2 with ⟨hdr, -, -⟩ | ⟨hb, hm, -⟩
  · refine hso.vc k hk _ _ fun x hx ↦ ?_
    have hf := hh.sw x ⟨k, hk, hx⟩
    obtain ⟨o1, o2, -⟩ := hso.off k hk x (.inl hx)
    have hn : ∀ e ∈ es, ¬ R.Names e x := fun e he hn ↦ by
      rcases hhs.1 e he x hn with h | h | h | h | h | h | ⟨h, -⟩
      · exact o1 h
      · exact o2 _ h
      · exact hf.2.1 i hi h
      · rcases hhs.2.1 x h with h | ⟨h, -⟩ | ⟨k', hk', hg, -⟩
        · exact hf.2.1 i hi h
        · exact hf.1 h
        · exact (hso.gro k' hk' x hg).2 ⟨k, hk, hx⟩
      · exact hf.1 h
      · exact (hhs.2.2.2.1 x h).elim hf.1 (hf.2.1 i hi)
      · exact hdr h
    rw [sd_mem hL hsd hn, byte_view hL, lv_off hn, byte_sview hL, lv_off fun e he ↦ hf.2.2 i hi e he]
  · rw [hm]; simp [Sys.view, hb, Arch.view]

/-- **A byte a claim's step newly holds is held by no other thread**: it was the claimer's, the library's, or a
guarded byte of a word not begun (`HeldOk.inc`). -/
theorem HeldOk.new_not (hL : Laws A R) (hso : ShOk R C P) {i : Nat} (hi : i < P.T) {tb : BitVec 64} {s : L} {g' : G}
    {es : List B} {H' : BitVec 64 → Prop} (hhs : HStep A R C P Lo tb s (S.view A i) S.lib g' es (Hb i) H')
    {j : Nat} (hj : j < P.T) (hji : j ≠ i) {x : BitVec 64} (hx : H' x) : ¬ Hb j x := by
  rcases hhs.2.1 x hx with h | ⟨h, -⟩ | ⟨k, hk, hg, -, hinc, -⟩
  · exact hh.not_other hi hj hji (.inr (.inr (.inr (.inl h))))
  · exact hh.not_other hi hj hji (.inr (.inr (.inr (.inr h))))
  · exact (hh.inc k hk (by rw [← hh.wv_view hL hso hi hk]; exact hinc) x hg).2.1 j hj

/-- **A claim's step names no byte another thread holds** (`HStep`: a byte the claimer newly holds or gives back is
its own, the library's or a guarded byte of a word not begun; a word's byte is no thread's). -/
theorem HeldOk.claim_names (hL : Laws A R) (hso : ShOk R C P) {i : Nat} (hi : i < P.T) {tb : BitVec 64} {s : L}
    {g' : G} {es : List B} {H' : BitVec 64 → Prop} (hhs : HStep A R C P Lo tb s (S.view A i) S.lib g' es (Hb i) H') :
    ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, j ≠ i → ¬ Hb j x := fun e he x hn j hj hji ↦ by
  rcases hhs.1 e he x hn with h | h | h | h | h | h | ⟨-, h⟩
  · exact hh.not_other hi hj hji (.inl h)
  · exact hh.not_other hi hj hji (.inr (.inl ⟨tb, h⟩))
  · exact hh.not_other hi hj hji (.inr (.inr (.inr (.inl h))))
  · exact hh.new_not hL hso hi hhs hj hji h
  · exact hh.not_other hi hj hji (.inr (.inr (.inr (.inr h))))
  · exact (hhs.2.2.2.1 x h).elim (fun h ↦ hh.not_other hi hj hji (.inr (.inr (.inr (.inr h)))))
      fun h ↦ hh.not_other hi hj hji (.inr (.inr (.inr (.inl h))))
  · exact (hh.sw x h).2.1 j hj

/-- **The shared words' clauses after a move that keeps every free byte off the tracked, private and free workers'
bytes**, its memory and its freedom (a flush, a move at a phase): each word keeps its value, and a complete one what it
published (`ShR` of memory). -/
theorem HeldOk.sh_quiet (hso : ShOk R C P) {S' : Sys L M B G} {Hb' : Nat → BitVec 64 → Prop}
    (hq : ∀ x, Free R P Hb Lo S x → ¬ P.Trk x → (∀ tb, ¬ C.pv tb x) → (∀ tb, ¬ C.own tb x) → ShB R P S x →
      R.byte S'.mem x = R.byte S.mem x ∧ Free R P Hb' Lo S' x) :
    (∀ x, P.Sw x → Free R P Hb' Lo S' x) ∧
    (∀ k < P.ns, (P.sh k).inc (wv R P S' k) → ∀ x, (P.sh k).g x → Free R P Hb' Lo S' x) ∧
    (∀ k < P.ns, (P.sh k).done (wv R P S' k) → ∀ x, (P.sh k).pub (R.byte S'.mem) x →
      Free R P Hb' Lo S' x ∧ ¬ P.Trk x ∧ (∀ tb, ¬ C.pv tb x) ∧ (∀ tb, ¬ C.own tb x) ∧ ¬ P.Sw x) ∧
    ShR R P S.mem S'.mem ∧ ∀ k < P.ns, wv R P S' k = wv R P S k := by
  have hg : ∀ k < P.ns, ∀ x, (P.sh k).b x ∨ (P.sh k).g x → Free R P Hb Lo S x →
      R.byte S'.mem x = R.byte S.mem x ∧ Free R P Hb' Lo S' x := fun k hk x hx hf ↦
    let ⟨h1, h2, h3⟩ := hso.off k hk x hx
    hq x hf h1 h2 h3 (hx.elim (fun hb ↦ .inl ⟨k, hk, hb⟩) fun hg ↦ .inr ⟨k, hk, .inl hg⟩)
  have hv : ∀ k < P.ns, wv R P S' k = wv R P S k := fun k hk ↦
    hso.vc k hk _ _ fun x hb ↦ (hg k hk x (.inl hb) (hh.sw x ⟨k, hk, hb⟩)).1
  have hd : ∀ k < P.ns, (P.sh k).done (wv R P S k) → ∀ x, (P.sh k).pub (R.byte S.mem) x →
      R.byte S'.mem x = R.byte S.mem x ∧ Free R P Hb' Lo S' x := fun k hk h x hx ↦
    let ⟨hf, h1, h2, h3, _⟩ := hh.done k hk h x hx; hq x hf h1 h2 h3 (.inr ⟨k, hk, .inr hx⟩)
  refine ⟨fun x ⟨k, hk, hb⟩ ↦ (hg k hk x (.inl hb) (hh.sw x ⟨k, hk, hb⟩)).2, fun k hk h x hx ↦ ?_,
    fun k hk h x hx ↦ ?_, fun k hk ↦ ⟨?_, fun h x hx ↦ ((hd k hk h x hx).1).symm⟩, hv⟩
  · rw [hv k hk] at h; exact (hg k hk x (.inr hx) (hh.inc k hk h x hx)).2
  · rw [hv k hk] at h
    rw [← hso.pc k hk _ _ fun x hx ↦ ((hd k hk h x hx).1).symm] at hx
    obtain ⟨-, h1, h2, h3, h4⟩ := hh.done k hk h x hx
    exact ⟨(hd k hk h x hx).2, h1, h2, h3, h4⟩
  · show (P.sh k).Rl (wv R P S k) (wv R P S' k)
    rw [hv k hk]; exact .refl _

/-- **A byte a complete word published reads the same in every thread's view as in memory**: no buffer names it. With
`held_claim` (the step completing the word is locked: memory after it is the winner's view) and `ShR` (memory keeps
it), a byte read after COMPLETE is the winner's value. -/
theorem HeldOk.pub_view (hL : Laws A R) {k j : Nat} (hk : k < P.ns) (hj : j < P.T)
    (hd : (P.sh k).done (wv R P S k)) {x : BitVec 64} (hx : (P.sh k).pub (R.byte S.mem) x) :
    R.byte (S.view A j) x = R.byte S.mem x := by
  rw [byte_sview hL]; exact lv_off (fun e he ↦ (hh.done k hk hd x hx).1.2.2 j hj e he) _

/-- **A thread's view moves within the shared words' rely when memory does**, the held bytes kept before and after:
no buffer names a word's byte or a byte a complete word published. -/
theorem HeldOk.shr_view (hL : Laws A R) (hso : ShOk R C P) {S' : Sys L M B G} {Hb' : Nat → BitVec 64 → Prop}
    (hh' : HeldOk A R C P Hb' Lo S') (h : ShR R P S.mem S'.mem) {j : Nat} (hj : j < P.T) :
    ShR R P (S.view A j) (S'.view A j) := fun k hk ↦ by
  rw [hh.wv_view hL hso hj hk, hh'.wv_view hL hso hj hk]
  refine ⟨(h k hk).1, fun hd x hx ↦ ?_⟩
  have hfr := fun x (hx : (P.sh k).pub (R.byte S.mem) x) ↦ (hh.done k hk hd x hx).1
  rw [← hso.pc k hk S.mem (S.view A j) fun x hx ↦ by
    rw [byte_sview hL]; exact (lv_off (fun e he ↦ (hfr x hx).2.2 j hj e he) _).symm] at hx
  have hd' : (P.sh k).done (wv R P S' k) := (h k hk).1.keep (hso.done k hk) hd
  have hx' : (P.sh k).pub (R.byte S'.mem) x := by
    rw [← hso.pc k hk _ _ fun x hx ↦ (h k hk).2 hd x hx]; exact hx
  rw [byte_sview hL, byte_sview hL, lv_off (fun e he ↦ (hfr x hx).2.2 j hj e he),
    lv_off (fun e he ↦ (hh'.done k hk hd' x hx').1.2.2 j hj e he)]
  exact (h k hk).2 hd x hx

/-- **The mover's view after a moving step is within the rely from the view its step left** (`Claims.frame` for the
mover itself): a locked step on memory leaves it so; another step names no word's byte and no byte a complete word
published (`hn`), so the view it left agrees there with the one it read. -/
theorem HeldOk.sd_shr (hL : Laws A R) (hso : ShOk R C P) {S' : Sys L M B G} {Hb' : Nat → BitVec 64 → Prop}
    (hh' : HeldOk A R C P Hb' Lo S') (hsh : ShR R P S.mem S'.mem) {i : Nat} (hi : i < P.T) {s : L} {g : G}
    {es : List B} (hsd : SD A S S' i s g es)
    (hn : ¬ A.direct s → ∀ x, (P.Sw x ∨ ∃ k < P.ns, (P.sh k).done (wv R P S k) ∧ (P.sh k).pub (R.byte S.mem) x) →
      ∀ e ∈ es, ¬ R.Names e x) :
    ShR R P (A.view (S.view A i) es) (S'.view A i) := by
  by_cases hdr : A.direct s
  · rcases hsd.2 with ⟨hd', -⟩ | ⟨hb, hm, hb'⟩
    · exact absurd hdr hd'
    · have hv : S'.view A i = A.view (S.view A i) es := by simp [Sys.view, hb, hb', hm, Arch.view]
      rw [hv]; exact fun k _ ↦ ⟨.refl _, fun _ _ _ ↦ rfl⟩
  · refine ShR.agree_left hso (fun x hx ↦ ?_) (fun k hk hd x hx ↦ ?_) (hh.shr_view hL hso hh' hsh hi)
    · rw [byte_view hL, lv_off (hn hdr x (.inl hx))]
    · rw [hh.wv_view hL hso hi hk] at hd
      rw [← hso.pc k hk S.mem (S.view A i) fun x hx ↦ by
        rw [byte_sview hL]; exact (lv_off (fun e he ↦ (hh.done k hk hd x hx).1.2.2 i hi e he) _).symm] at hx
      rw [byte_view hL, lv_off (hn hdr x (.inr ⟨k, hk, hd, hx⟩))]

/-- **A flush keeps the held bytes**, every thread's view of those it holds, and the shared words (the entry that
lands names no free byte). -/
theorem held_flush (hL : Laws A R) (hso : ShOk R C P) (hcls : Classified A R C P Lc Lw)
    (hwd : ∀ k < P.ns, ∀ m, A.word m (P.sh k).fa = (P.sh k).v (R.byte m)) {S' : Sys L M B G} {i : Nat}
    (hi : i < P.T) (hf : Flush A i S S') :
    HeldOk A R C P Hb Lo S' ∧ (∀ k < P.T, Agree R (Hb k) (S'.view A k) (S.view A k)) ∧ ShR R P S.mem S'.mem := by
  obtain ⟨hthr, hlib, hbj, -⟩ := flush_shape hf
  have hsub := flush_sub hf
  have hfm : ∀ x, Free R P Hb Lo S x → R.byte S'.mem x = R.byte S.mem x := fun x hx ↦ by
    obtain ⟨-, hc | ⟨Pe, e, Qe, hb, -, hm, -⟩⟩ := flush_flat hL hf (hh.td i hi)
    · rw [hc.2.1]
    · rw [hm, hL.apply, lastV_nn fun hn ↦ hx.2.2 i hi e (by rw [hb]; simp) hn]
  obtain ⟨hsw, hinc, hdone, hshr, hv⟩ := hh.sh_quiet hso (S' := S') (Hb' := Hb) fun x hx _ _ _ _ ↦
    ⟨hfm x hx, hx.mv (by rw [hlib]; exact id) (fun _ _ h ↦ h) fun j e he _ ↦ hsub j e he⟩
  -- the guarded read-only bytes: the guards stay (no buffer names them), a complete one's byte is named by none
  have hmem : ∀ x, (∀ e ∈ (S.buf i).flatten, ¬ R.Names e x) → R.byte S'.mem x = R.byte S.mem x := fun x hx ↦ by
    obtain ⟨-, hc | ⟨Pe, e, Qe, hb, -, hm, -⟩⟩ := flush_flat hL hf (hh.td i hi)
    · rw [hc.2.1]
    · rw [hm, hL.apply, lastV_nn fun hn ↦ hx e (by rw [hb]; simp) hn]
  have htb' : ∀ j < P.T, tbOf S' j = tbOf S j := fun j _ ↦ by simp [tbOf, hthr]
  have hrq : ∀ x, C.rq x → ¬ Lo S'.lib x ∧
      (C.rd (R.byte S'.mem) x → R.byte S'.mem x = C.rv x ∧ ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, ¬ R.Names e x) ∧
      ∀ j < P.T, tbOf S' j ≠ C.rqo x → ∀ e ∈ (S'.buf j).flatten, ¬ R.Names e x := fun x hx ↦ by
    refine ⟨by rw [hlib]; exact (hh.rq x hx).1, fun hd ↦ ?_,
      fun j hj hne e he ↦ (hh.rq x hx).2.2 j hj (by rwa [← htb' j hj]) e (hsub j e he)⟩
    have hrd := hcls.rdc x _ _ hx fun y hy ↦ hmem y fun e he ↦ (hh.rg x y hx hy).2 i hi e he
    obtain ⟨hv, hb⟩ := (hh.rq x hx).2.1 (hrd.1 hd)
    exact ⟨(hmem x fun e he ↦ hb i hi e he).trans hv, fun j hj e he ↦ hb j hj e (hsub j e he)⟩
  have hgs : ∀ j, ∀ g' ∈ S'.buf j, ∃ g ∈ S.buf j, g'.Sublist g := fun j g' hg' ↦ by
    by_cases hji : j = i
    · subst hji; exact (flush_flat hL hf (hh.td j hi)).1 g' hg'
    · rw [hbj j hji] at hg'; exact ⟨g', hg', List.Sublist.refl _⟩
  refine ⟨⟨hh.apart, hh.off, fun j hj x hx ↦ by rw [hlib]; exact hh.lib j hj x hx,
    fun j hj e he x hn k hk hkj ↦ hh.buf j hj e (hsub j e he) x hn k hk hkj, fun j hj g' hg' ↦ ?_,
    hh.run.same hthr (fun j hne ↦ ?_) hv hwd, hsw, hinc, hdone, fun x hx ↦
      ⟨(hh.ro x hx).1.mv (by rw [hlib]; exact id) (fun _ _ h ↦ h) fun j e he _ ↦ hsub j e he,
        (hfm x (hh.ro x hx).1).trans (hh.ro x hx).2⟩, hrq, fun x y hx hy ↦
      ⟨by rw [hlib]; exact (hh.rg x y hx hy).1, fun j hj e he ↦ (hh.rg x y hx hy).2 j hj e (hsub j e he)⟩⟩,
    fun k hk x hx ↦ ?_, hshr⟩
  · obtain ⟨g, hg, hs⟩ := hgs j g' hg'
    rw [hlib]; exact (hh.td j hj g hg).sublist hs
  · by_cases hji : j = i
    · subst hji
      rcases (flush_shape hf).2.2.2 with ⟨c, hb, -⟩ | ⟨b, g1, e, g2, c, hb, -⟩ <;> rw [hb] <;> simp
    · exact absurd (hbj j hji) hne
  · obtain ⟨-, hc | ⟨Pe, e, Qe, hb, hb', hm, hd⟩⟩ := flush_flat hL hf (hh.td i hi)
    · obtain ⟨hfl, hm, -⟩ := hc
      rw [byte_sview hL, byte_sview hL, hm]
      by_cases hki : k = i
      · subst hki; rw [hfl]
      · rw [hbj k hki]
    · rw [byte_sview hL, byte_sview hL]
      by_cases hki : k = i
      · subst hki; rw [hb, hb', hm, hL.apply]; exact lv_flush hd (.inl hx) _
      · have he : e ∈ (S.buf i).flatten := by rw [hb]; simp
        rw [hbj k hki, hm, hL.apply, lastV_nn fun hn ↦ hh.buf i hi e he x hn k hk hki hx]

omit hh in
/-- **A step keeps "a thread that is not running is at a futex wait, its buffer empty"**: a thread that sleeps does
so at its wait with an empty buffer, a woken one or one the wake finds off the queue was asleep, a spurious wake is a
sleeper's, the others run; no step but the mover's changes another thread's buffer, but a spawn's new one, empty. -/
theorem run_step {S' : Sys L M B G} {i : Nat} (hex : ∀ j < P.T, ∃ t, S.thr j = some t)
    (hrun : ∀ j < P.T, ∀ t, S.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S.buf j = [])
    (h : Step A i S S') :
    ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S'.buf j = [] := by
  intro j hj t' ht' hm
  cases h with
  | exec hti hr =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd hr hm
    · simp only [Sys.set, hji, ↓reduceIte] at ht' ⊢; exact hrun j hj t' ht' hm
  | execD hti hr =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd hr hm
    · simp only [Sys.set, hji, ↓reduceIte] at ht' ⊢; exact hrun j hj t' ht' hm
  | sleep hti _ _ hw =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht' ⊢; subst ht'; rw [hw]; simp
    · simp only [Sys.set, hji, ↓reduceIte] at ht' ⊢; exact hrun j hj t' ht' hm
  | spurious hti ha =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht' ⊢; subst ht'
      have h := hrun j hj _ hti (by rw [ha]; simp)
      exact h
    · simp only [Sys.set, hji, ↓reduceIte] at ht' ⊢; exact hrun j hj t' ht' hm
  | resume hti =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd rfl hm
    · simp only [Sys.set, hji, ↓reduceIte] at ht' ⊢; exact hrun j hj t' ht' hm
  | wake W Rq hti hr _ _ _ _ hW hR =>
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd hr hm
    · simp only [hji, ↓reduceIte] at ht'
      split at ht'
      · rename_i hw
        obtain ⟨tj, htj, ha⟩ := hW j hw
        rw [htj] at ht'; simp only [Option.map_some, Option.some.injEq] at ht'; subst ht'
        exact hrun j hj tj htj (by rw [ha]; simp)
      · split at ht'
        · rename_i hq
          obtain ⟨tj, htj, -⟩ := (hR j hq).1
          rw [htj] at ht'; simp only [Option.map_some, Option.some.injEq] at ht'; subst ht'; exact absurd rfl hm
        · exact hrun j hj t' ht' hm
  | spawn k hti hr _ hk =>
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd hr hm
    · by_cases hjk : j = k
      · subst hjk; obtain ⟨_, h⟩ := hex j hj; rw [hk] at h; cases h
      · simp only [hji, hjk, ↓reduceIte] at ht' ⊢; exact hrun j hj t' ht' hm

/-- **A move that names only tracked bytes, its own private bytes or a free worker's, the library's or untracked
bytes (`Nt`: held by none, no shared word's, guarded or published byte, no read-only one) keeps the held bytes**, as
they were, when the library takes back only untracked bytes, its new group names no byte of the library after it and
it keeps the guarded read-only bytes (`RqOk`): its groups keep `HeldOk.td`, and it keeps the shared words. A move at a
phase is one (`held_phase`), and so is a worker's move in its start (`Starts`). -/
theorem held_mv (hL : Laws A R) (hso : ShOk R C P) (hcls : Classified A R C P Lc Lw)
    {S' : Sys L M B G} {i : Nat} (hi : i < P.T) {tb : BitVec 64} {s : L} {es : List B}
    (hwr : ∀ e ∈ es, ∀ x, R.Names e x →
      P.Trk x ∨ C.pv tb x ∨ C.own tb x ∨ Lo S.lib x ∨ Lo S'.lib x ∨ Nt R C P Hb S x)
    (hlo : ∀ x, Lo S'.lib x → Lo S.lib x ∨ Nt R C P Hb S x ∧ ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ¬ R.Names e x)
    (hhd : ∀ e ∈ A.held s S'.lib es, ∀ x, R.Names e x → ¬ Lo S'.lib x)
    (hsd : SD A S S' i s S'.lib es) (hrun : RunOk A R C P Hb S') (hrq : RqOk R C P Lo S') :
    HeldOk A R C P Hb Lo S' ∧ (∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, ¬ Hb j x) ∧ ShR R P S.mem S'.mem ∧
      ShR R P (A.view (S.view A i) es) (S'.view A i) := by
  -- an untracked byte is none of a shared word's, guarded, published or read-only bytes
  have hnt : ∀ x, (ShB R P S x ∨ C.ro x) → ¬ Nt R C P Hb S x := fun x hx hn ↦ by
    obtain ⟨-, hs, hr, -, hg⟩ := hn
    rcases hx with (h | ⟨k, hk, h⟩) | h
    · exact hs h
    · exact h.elim (hg k hk).1 (hg k hk).2
    · exact hr h
  have hlo' : ∀ x, (ShB R P S x ∨ C.ro x) → Lo S'.lib x → Lo S.lib x := fun x hx hl ↦
    (hlo x hl).resolve_right fun h ↦ hnt x hx h.1
  have hnm : ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, ¬ Hb j x := fun e he x hn j hj hb ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hh.off j hj x hb
    rcases hwr e he x hn with h | h | h | h | h | h
    · exact h1 h
    · exact h2 _ h
    · exact h3 _ h
    · exact hh.lib j hj x hb h
    · exact (hlo x h).elim (hh.lib j hj x hb) fun h ↦ h.1.1 j hj hb
    · exact h.1 j hj hb
  obtain ⟨hbe, hbg⟩ := sd_buf hsd
  have hnn : ∀ x, Free R P Hb Lo S x → ¬ P.Trk x → (∀ tb, ¬ C.pv tb x) → (∀ tb, ¬ C.own tb x) →
      (ShB R P S x ∨ C.ro x) → ∀ e ∈ es, ¬ R.Names e x := fun x hf h1 h2 h3 hc e he hn ↦ by
    rcases hwr e he x hn with h | h | h | h | h | h
    · exact h1 h
    · exact h2 _ h
    · exact h3 _ h
    · exact hf.1 h
    · exact hf.1 (hlo' x hc h)
    · exact hnt x hc h
  obtain ⟨hsw, hinc, hdone, hshr, -⟩ := hh.sh_quiet hso (S' := S') (Hb' := Hb) fun x hf h1 h2 h3 hc ↦
    ⟨sd_mem hL hsd (hnn x hf h1 h2 h3 (.inl hc)),
      hf.mv (hlo' x (.inl hc)) (fun _ _ h ↦ h) (sd_bufx hsd (hnn x hf h1 h2 h3 (.inl hc)))⟩
  have hh' : HeldOk A R C P Hb Lo S' := by
    refine ⟨hh.apart, hh.off, fun j hj x hb hx ↦ (hlo x hx).elim (hh.lib j hj x hb) (fun h ↦ h.1.1 j hj hb),
      fun j hj e he x hn k hk hkj ↦ ?_, fun j hj g' hg' ↦ ?_, hrun, hsw, hinc, hdone, fun x hx ↦ ?_, hrq.1, hrq.2⟩
    rotate_left 2
    · obtain ⟨o1, o2, o3, -⟩ := hcls.ro.2 x hx
      have hn := hnn x (hh.ro x hx).1 o1 o2 o3 (.inr hx)
      exact ⟨(hh.ro x hx).1.mv (hlo' x (.inr hx)) (fun _ _ h ↦ h) (sd_bufx hsd hn),
        (sd_mem hL hsd hn).trans (hh.ro x hx).2⟩
    · by_cases hji : j = i
      · subst hji
        rcases hbe e he with he | he
        · exact hh.buf j hj e he x hn k hk hkj
        · exact hnm e (held_mem he) x hn k hk
      · rw [hsd.1 j hji] at he; exact hh.buf j hj e he x hn k hk hkj
    · have hold : g' ∈ S.buf j → TD R (fun x ↦ Hb j x ∨ Lo S'.lib x) g' := fun hg ↦
        td_mono (hh.td j hj g' hg) fun e he x hn hx ↦ hx.imp id fun hl ↦
          (hlo x hl).resolve_right fun h ↦ h.2 j hj e (List.mem_flatten.mpr ⟨g', hg, he⟩) hn
      by_cases hji : j = i
      · subst hji
        rcases hbg g' hg' with hg | rfl
        · exact hold hg
        · exact td_off fun e he x hn hx ↦ hx.elim (hnm e (held_mem he) x hn j hj) (hhd e he x hn)
      · rw [hsd.1 j hji] at hg'; exact hold hg'
  refine ⟨hh', hnm, hshr, hh.sd_shr hL hso hh' hshr hi hsd fun _ x hx ↦ ?_⟩
  rcases hx with ⟨k, hk, hb⟩ | ⟨k, hk, hd, hx⟩
  · obtain ⟨o1, o2, o3⟩ := hso.off k hk x (.inl hb)
    exact hnn x (hh.sw x ⟨k, hk, hb⟩) o1 o2 o3 (.inl (.inl ⟨k, hk, hb⟩))
  · obtain ⟨hf, o1, o2, o3, -⟩ := hh.done k hk hd x hx
    exact hnn x hf o1 o2 o3 (.inl (.inr ⟨k, hk, .inr hx⟩))

/-- **A move of a thread at a phase keeps the held bytes**, as they were (`held_mv`): it names a tracked, a private, a
free worker's or a library's byte (`HeldCls.wr`), the library takes back nothing (`HeldCls.lo`), its new group names
no byte of the library (`HeldCls.held`), and it names no guarded read-only byte (`Classified.rqOff`). -/
theorem held_phase (hL : Laws A R) (hso : ShOk R C P) (hHC : HeldCls A R C P Lo) (hcls : Classified A R C P Lc Lw)
    {S' : Sys L M B G} {i : Nat}
    (hi : i < P.T) {tb : BitVec 64} {s : L} {p : Ph} {l : L} {es : List B} (hp : C.ph s = some p)
    (hsm : SmAg R C tb (S.view A i) s) (hro : RoAg R C (C.roOf p) (S.view A i))
    (hmv : Moves A tb S.lib (s, S.view A i) S'.lib (l, es)) (hsd : SD A S S' i s S'.lib es) (hrun : RunOk A R C P Hb S')
    (htbS : ∀ j < P.T, tbOf S' j = tbOf S j) :
    HeldOk A R C P Hb Lo S' ∧ (∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, ¬ Hb j x) ∧ ShR R P S.mem S'.mem ∧
      ShR R P (A.view (S.view A i) es) (S'.view A i) := by
  have hlo := hHC.lo _ _ _ _ _ _ _ _ hp hsm hro hmv
  have hnq := hcls.rqOff _ _ _ _ _ _ _ _ hp hsm hro hmv
  refine held_mv hh hL hso hcls hi (tb := tb) (fun e he x hn ↦ ?_) (fun x h ↦ .inl (hlo x h))
    (hHC.held _ _ _ _ _ _ _ _ hp hsm hro hmv) hsd hrun
    (hh.rq_keep hcls (fun x hx ↦ sd_mem hL hsd fun e he hn ↦ hnq e he x hn hx)
      (fun x hx j _ ↦ sd_bufx hsd (fun e he hn ↦ hnq e he x hn hx) j) (fun x _ ↦ hlo x) htbS)
  rcases hHC.wr _ _ _ _ _ _ _ _ hp hsm hro hmv e he x hn with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

/-- **A claim's step keeps the held bytes**, the claimer holding `H'` after it (`HStep`): a byte it newly holds was
the library's, so no other thread held it, and no other buffer holds an entry on it (`Step.exec`'s `gives`), or a
guarded byte of the word it begins, free till then; a byte the library takes back was the claimer's, so no other
buffer names it. The step names no byte another thread holds. The shared words: the step names a word's byte only as
a locked step on memory, so memory's words are those of the views it reads and leaves, and move along their
protocols (`ShR` of memory); a word not begun keeps its guarded bytes free; a complete word keeps what it published,
and the step that completes one publishes bytes the claimer held and lets go. -/
theorem held_claim (hL : Laws A R) (hso : ShOk R C P) (hcls : Classified A R C P Lc Lw) {S' : Sys L M B G} {i : Nat}
    (hi : i < P.T) {tb : BitVec 64}
    {s : L} {es : List B} {H' : BitVec 64 → Prop} (hsd : SD A S S' i s S'.lib es)
    (hhs : HStep A R C P Lo tb s (S.view A i) S.lib S'.lib es (Hb i) H')
    (hgv : ¬ A.direct s → A.wake s = none → ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ A.gives S.lib S'.lib e)
    (hrun : RunOk A R C P (upd Hb i H') S') (htbS : ∀ j < P.T, tbOf S' j = tbOf S j) :
    HeldOk A R C P (upd Hb i H') Lo S' ∧ (∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, j ≠ i → ¬ Hb j x) ∧
      ShR R P S.mem S'.mem ∧ ShR R P (A.view (S.view A i) es) (S'.view A i) := by
  have hnm := hh.claim_names hL hso hi hhs
  have hnot := fun {j} (hj : j < P.T) (hji : j ≠ i) {x} (hx : H' x) ↦ hh.new_not hL hso hi hhs hj hji hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hhs
  have hwv : ∀ k < P.ns, (P.sh k).v (R.byte (S.view A i)) = wv R P S k := fun k hk ↦ hh.wv_view hL hso hi hk
  -- a locked step on memory: thread `i`'s buffer was empty and stays so, its view memory
  have hdir : A.direct s → S.buf i = [] ∧ S.view A i = S.mem ∧ S'.mem = A.view S.mem es ∧ S'.buf i = [] :=
    fun hd ↦ by
      rcases hsd.2 with ⟨hd', -⟩ | ⟨hb, hm, hb'⟩
      · exact absurd hd hd'
      · exact ⟨hb, by simp [Sys.view, hb, Arch.view], hm, hb'⟩
  -- a free byte off the tracked and private bytes, guarded by no word the step begins, is not newly held, not the
  -- library's after, and named only by a locked step on memory, as a word's byte
  have hfree : ∀ x, Free R P Hb Lo S x → ¬ P.Trk x → (∀ tb, ¬ C.pv tb x) →
      (∀ k < P.ns, (P.sh k).g x → (P.sh k).inc (wv R P S k) →
        (P.sh k).inc ((P.sh k).v (R.byte (A.view (S.view A i) es)))) →
      ¬ H' x ∧ ¬ Lo S'.lib x ∧ ∀ e ∈ es, R.Names e x → A.direct s ∧ P.Sw x := by
    intro x hf ht hp hg
    have hH : ¬ H' x := fun hx ↦ by
      rcases h2 x hx with h | ⟨h, -⟩ | ⟨k, hk, hgk, -, hinc, hn⟩
      · exact hf.2.1 i hi h
      · exact hf.1 h
      · exact hn (hg k hk hgk (by rw [← hwv k hk]; exact hinc))
    have hlo : ¬ Lo S'.lib x := fun hl ↦ (h4 x hl).elim hf.1 (hf.2.1 i hi)
    refine ⟨hH, hlo, fun e he hn ↦ ?_⟩
    rcases h1 e he x hn with h | h | h | h | h | h | h
    · exact absurd h ht
    · exact absurd h (hp tb)
    · exact absurd h (hf.2.1 i hi)
    · exact absurd h hH
    · exact absurd h hf.1
    · exact absurd h hlo
    · exact h
  -- such a byte stays free, and memory keeps it if it is no word's
  have hfr : ∀ x, Free R P Hb Lo S x → ¬ H' x → ¬ Lo S'.lib x → (∀ e ∈ es, R.Names e x → A.direct s) →
      Free R P (upd Hb i H') Lo S' x := fun x hf hH hlo hd ↦
    ⟨hlo, fun j hj hb ↦ by
      by_cases hji : j = i
      · subst hji; rw [upd_same] at hb; exact hH hb
      · rw [upd_ne Hb H' hji] at hb; exact hf.2.1 j hj hb,
     fun j hj e he hn ↦ by
      by_cases hji : j = i
      · subst hji
        by_cases hdr : A.direct s
        · rw [(hdir hdr).2.2.2] at he; cases he
        · exact hf.2.2 j hj e (sd_bufx hsd (fun e' he' hn' ↦ hdr (hd e' he' hn')) j e he hn) hn
      · rw [hsd.1 j hji] at he; exact hf.2.2 j hj e he hn⟩
  have hq : ∀ x, Free R P Hb Lo S x → ¬ P.Trk x → (∀ tb, ¬ C.pv tb x) → ¬ P.Sw x →
      (∀ k < P.ns, (P.sh k).g x → (P.sh k).inc (wv R P S k) →
        (P.sh k).inc ((P.sh k).v (R.byte (A.view (S.view A i) es)))) →
      (∀ e ∈ es, ¬ R.Names e x) ∧ R.byte S'.mem x = R.byte S.mem x ∧ Free R P (upd Hb i H') Lo S' x :=
    fun x hf ht hp hs hg ↦ by
      obtain ⟨hH, hlo, hn⟩ := hfree x hf ht hp hg
      have hn' : ∀ e ∈ es, ¬ R.Names e x := fun e he h ↦ hs (hn e he h).2
      exact ⟨hn', sd_mem hL hsd hn', hfr x hf hH hlo fun e he h ↦ absurd h (hn' e he)⟩
  -- the words' bytes: free, named only by a locked step on memory; memory's words are the views'
  have hsw : ∀ x, P.Sw x → Free R P (upd Hb i H') Lo S' x ∧ (∀ e ∈ es, R.Names e x → A.direct s) := by
    intro x hx
    obtain ⟨k, hk, hb⟩ := hx
    obtain ⟨o1, o2, -⟩ := hso.off k hk x (.inl hb)
    obtain ⟨hH, hlo, hn⟩ := hfree x (hh.sw x ⟨k, hk, hb⟩) o1 o2
      fun k' hk' hg ↦ absurd ⟨k, hk, hb⟩ (hso.gro k' hk' x hg).2
    exact ⟨hfr x (hh.sw x ⟨k, hk, hb⟩) hH hlo fun e he h ↦ (hn e he h).1, fun e he h ↦ (hn e he h).1⟩
  have hwv' : ∀ k < P.ns, wv R P S' k = (P.sh k).v (R.byte (A.view (S.view A i) es)) := fun k hk ↦ by
    by_cases hdr : A.direct s
    · obtain ⟨-, hv, hm, -⟩ := hdir hdr; rw [wv, hm, hv]
    · refine hso.vc k hk _ _ fun x hb ↦ ?_
      have hn : ∀ e ∈ es, ¬ R.Names e x := fun e he h ↦ hdr ((hsw x ⟨k, hk, hb⟩).2 e he h)
      rw [sd_mem hL hsd hn, byte_view hL, lv_off hn, byte_sview hL,
        lv_off fun e he ↦ (hh.sw x ⟨k, hk, hb⟩).2.2 i hi e he]
  have hrl : ∀ k < P.ns, (P.sh k).Rl (wv R P S k) (wv R P S' k) := fun k hk ↦ by
    rw [← hwv k hk, hwv' k hk]; exact h8 k hk
  -- a complete word's published bytes: memory keeps them, they stay free
  have hpub : ∀ k < P.ns, (P.sh k).done (wv R P S k) → ∀ x, (P.sh k).pub (R.byte S.mem) x →
      (∀ e ∈ es, ¬ R.Names e x) ∧ R.byte S'.mem x = R.byte S.mem x ∧ Free R P (upd Hb i H') Lo S' x :=
    fun k hk hd x hx ↦ by
      obtain ⟨hf, ht, hp, -, hs⟩ := hh.done k hk hd x hx
      refine hq x hf ht hp hs fun k' hk' hg hinc ↦ ?_
      by_cases hkk : k' = k
      · subst hkk; exact absurd hinc (hso.di k' hk' _ hd)
      · exact absurd hg (hso.pg k hk k' hk' (Ne.symm hkk) _ x hx)
  have hu : ∀ j, j ≠ i → upd Hb i H' j = Hb j := fun j hj ↦ upd_ne Hb H' hj
  obtain ⟨hbe, hbg⟩ := sd_buf hsd
  have hshr : ShR R P S.mem S'.mem := fun k hk ↦ ⟨hrl k hk, fun hd x hx ↦ ((hpub k hk hd x hx).2.1).symm⟩
  -- the guarded read-only bytes and their guards: a free worker's bytes, off everything a claim names
  have hrqlo : ∀ x, RqB C x → ¬ Lo S.lib x := fun x hx ↦ by
    rcases hx with hx | ⟨y, hy, hg⟩
    · exact (hh.rq x hx).1
    · exact (hh.rg y x hy hg).1
  have hnq : ∀ e ∈ es, ∀ x, R.Names e x → ¬ RqB C x := fun e he x hn hx ↦ by
    obtain ⟨o1, o2, ⟨tb0, ho⟩, o4⟩ := hcls.rqS x hx
    rcases h1 e he x hn with h | h | h | h | h | h | ⟨-, h⟩
    · exact o1 h
    · exact o2 _ h
    · exact (hh.off i hi x h).2.2.1 tb0 ho
    · exact (h3 x h).2.2.2.1 tb0 ho
    · exact hrqlo x hx h
    · exact (h4 x h).elim (hrqlo x hx) fun h ↦ (hh.off i hi x h).2.2.1 tb0 ho
    · exact o4 h
  have hrq : RqOk R C P Lo S' := hh.rq_keep hcls (fun x hx ↦ sd_mem hL hsd fun e he hn ↦ hnq e he x hn hx)
    (fun x hx j _ ↦ sd_bufx hsd (fun e he hn ↦ hnq e he x hn hx) j)
    (fun x hx hl ↦ (h4 x hl).elim id fun h ↦ absurd h fun h' ↦
      let ⟨_, _, ⟨tb0, ho⟩, _⟩ := hcls.rqS x hx; (hh.off i hi x h').2.2.1 tb0 ho) htbS
  suffices hh' : HeldOk A R C P (upd Hb i H') Lo S' from
    ⟨hh', hnm, hshr, hh.sd_shr hL hso hh' hshr hi hsd fun hdr x hx ↦ by
      rcases hx with hs | ⟨k, hk, hd, hx⟩
      · exact fun e he h ↦ hdr ((hsw x hs).2 e he h)
      · exact (hpub k hk hd x hx).1⟩
  refine ⟨fun a b ha hb hab x hx hy ↦ ?_, fun j hj x hx ↦ ?_, fun j hj x hx hl ↦ ?_,
    fun j hj e he x hn k hk hkj hx ↦ ?_, fun j hj g' hg' ↦ ?_, hrun, fun x hx ↦ (hsw x hx).1,
    fun k hk hinc x hg ↦ ?_, fun k hk hd x hx ↦ ?_, fun x hx ↦ ?_, hrq.1, hrq.2⟩
  rotate_left 7
  · obtain ⟨o1, o2, -, o4⟩ := hcls.ro.2 x hx
    have h := hq x (hh.ro x hx).1 o1 o2 o4 fun k hk hg _ ↦ absurd hx (hso.gro k hk x hg).1
    exact ⟨h.2.2, h.2.1.trans (hh.ro x hx).2⟩
  · by_cases hai : a = i
    · subst hai; rw [upd_same] at hx; rw [hu b (Ne.symm hab)] at hy
      exact hnot hb (Ne.symm hab) hx hy
    · rw [hu a hai] at hx
      by_cases hbi : b = i
      · subst hbi; rw [upd_same] at hy; exact hnot ha hai hy hx
      · rw [hu b hbi] at hy; exact hh.apart a b ha hb hab x hx hy
  · by_cases hji : j = i
    · subst hji; rw [upd_same] at hx; exact (h3 x hx).2
    · rw [hu j hji] at hx; exact hh.off j hj x hx
  · by_cases hji : j = i
    · subst hji; rw [upd_same] at hx; exact (h3 x hx).1 hl
    · rw [hu j hji] at hx
      exact (h4 x hl).elim (hh.lib j hj x hx) fun h ↦ hh.apart i j hi hj (Ne.symm hji) x h hx
  · by_cases hji : j = i
    · subst hji
      rw [hu k hkj] at hx
      rcases hbe e he with he | he
      · exact hh.buf j hj e he x hn k hk hkj hx
      · exact hnm e (held_mem he) x hn k hk hkj hx
    · rw [hsd.1 j hji] at he
      by_cases hki : k = i
      · subst hki; rw [upd_same] at hx
        rcases h2 x hx with h | ⟨-, hd, hw, hg⟩ | ⟨k', hk', hg, -, hinc, -⟩
        · exact hh.buf j hj e he x hn k hk hkj h
        · exact hgv hd hw j hji e he (hg e hn)
        · exact (hh.inc k' hk' (by rw [← hwv k' hk']; exact hinc) x hg).2.2 j hj e he hn
      · rw [hu k hki] at hx; exact hh.buf j hj e he x hn k hk hkj hx
  · by_cases hji : j = i
    · subst hji
      rw [upd_same]
      rcases hbg g' hg' with hg | rfl
      · refine td_mono (hh.td j hj g' hg) fun _ _ x _ hx ↦ ?_
        rcases hx with hx | hx
        · rcases h2 x hx with h | ⟨h, -⟩ | ⟨-, -, -, hd, -⟩
          · exact .inl h
          · exact .inr h
          · rw [(hdir hd).1] at hg; cases hg
        · exact (h4 x hx).symm
      · exact td_mono h7 fun e he x hn hx ↦ hx.resolve_right (h5 e he x hn)
    · rw [hu j hji]
      rw [hsd.1 j hji] at hg'
      refine td_mono (hh.td j hj g' hg') fun e he x hn hx ↦ hx.imp id fun hl ↦ ?_
      exact (h4 x hl).resolve_right fun h ↦
        hh.buf j hj e (List.mem_flatten.mpr ⟨g', hg', he⟩) x hn i hi (Ne.symm hji) h
  · -- a word not begun after the step was not begun before: its guarded bytes stay free
    have hinc0 : (P.sh k).inc (wv R P S k) := Classical.byContradiction fun hn ↦
      (hrl k hk).keep (p := fun a ↦ ¬ (P.sh k).inc a) (hso.inc k hk) hn hinc
    obtain ⟨o1, o2, -⟩ := hso.off k hk x (.inr hg)
    refine (hq x (hh.inc k hk hinc0 x hg) o1 o2 (hso.gro k hk x hg).2 fun k' hk' hg' _ ↦ ?_).2.2
    by_cases hkk : k' = k
    · subst hkk; rw [← hwv' k' hk']; exact hinc
    · exact absurd hg' (hso.gg k hk k' hk' (Ne.symm hkk) x hg)
  · by_cases hd0 : (P.sh k).done (wv R P S k)
    · -- complete before: memory keeps what it published
      rw [← hso.pc k hk _ _ fun x hx ↦ ((hpub k hk hd0 x hx).2.1).symm] at hx
      obtain ⟨-, h1, h2, h3, h4⟩ := hh.done k hk hd0 x hx
      exact ⟨(hpub k hk hd0 x hx).2.2, h1, h2, h3, h4⟩
    · -- completed by this step, a locked one: the claimer held the published bytes and lets them go
      obtain ⟨hdr, hp⟩ := h9 k hk (by rw [hwv k hk]; exact hd0) (by rw [← hwv' k hk]; exact hd)
      obtain ⟨-, hv, hm, hb'⟩ := hdir hdr
      rw [hm, ← hv] at hx
      obtain ⟨hHx, hH'x, hlo⟩ := hp x hx
      obtain ⟨o1, o2, o3, -⟩ := hh.off i hi x hHx
      refine ⟨⟨hlo, fun j hj hb ↦ ?_, fun j hj e he hn ↦ ?_⟩, o1, o2, o3,
        fun hs ↦ (hh.sw x hs).2.1 i hi hHx⟩
      · by_cases hji : j = i
        · subst hji; rw [upd_same] at hb; exact hH'x hb
        · rw [hu j hji] at hb; exact hh.apart i j hi hj (Ne.symm hji) x hHx hb
      · by_cases hji : j = i
        · subst hji; rw [hb'] at he; cases he
        · rw [hsd.1 j hji] at he; exact hh.buf j hj e he x hn i hi (Ne.symm hji) hHx

end

end ProverAsm.Threads.Inv.Gen
