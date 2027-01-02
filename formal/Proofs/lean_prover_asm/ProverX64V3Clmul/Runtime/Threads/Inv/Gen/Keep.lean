import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Held

/-!
# Every move keeps the pool's invariant

`inv_move`: on any `Arch` read faithfully (`Laws`) whose steps are classified (`Classified`), for a site meeting
its static premises (`Site.Ok`) with its claims' sequential facts (`Claims`): every flush, and every step but
thread 0's from `out`, keeps `Inv`. Steps that change only modes keep it as they are; a moving step is a buffered
one or one on memory (`SD`), kept before the publication by `pre_move`, after it by `pub_move`; flushes by
`pre_flush` and `pub_flush`. A spawn is no move of a thread at a phase. A worker's move in its start is the start
predicate's (`Starts`, `inv_st`).
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop}

/-! ## A worker's start -/

/-- **A worker's move in its start, as the pool's legal state needs it** (thread `i`, pointer `tb`, from its state
`s` in `S`, the library's state `g` after it, to `l` with the entries `es`): its entries name no tracked byte, no
other thread's private byte, no two of a group one of its own, no read-only byte; an entry landing at once names no
private byte; a state at a phase after it is its thread's; and after it the worker is still in its start
(`St i H S'`, the held bytes `H` as they are) or at a free phase of its loop, a worker, its buffer on its own bytes,
remembering at most the generation it saw (and that one, gated). -/
structure StMvW (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site)
    (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop) (H : Nat → BitVec 64 → Prop)
    (tb : BitVec 64) (S S' : Sys L M B G) (i : Nat) (s : L) (g : G) (l : L) (es : List B) : Prop where
  off : Off R P.Trk es
  wr : ∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ tb → ¬ C.pv tb' x
  td : TD R (C.pv tb) es
  now : ∀ e ∈ es, A.now s g e = true → ∀ x, R.Names e x → ∀ tb', ¬ C.pv tb' x
  ro : ∀ e ∈ es, ∀ x, R.Names e x → ¬ C.ro x
  th : C.ph l ≠ none → C.th tb l
  land : ∃ p', p'.free ∧ (p' = .start → St i H S') ∧ (p' ≠ .start → C.ph l = some p' ∧ C.wk l = true ∧
    (∀ e ∈ (S'.buf i).flatten, ∀ x, R.Names e x → C.own tb x) ∧ C.rem l ≤ wd (R.byte (S.view A i)) P.gen ∧
    (p' = .gated → C.rem l = wd (R.byte (S.view A i)) P.gen))

/-- **A worker's move in its start, as the invariant needs it** (`StMvW`, and with the held bytes `Hb`): it names
only its private or own bytes, the library's or untracked ones (`Nt`: its box); the library takes back only untracked
bytes no buffer names; its new group names no byte of the library after it; it keeps the guarded read-only bytes
(`RqSt`: its slot's handle); it owes no wake. -/
structure StMv (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (Hb : Nat → BitVec 64 → Prop)
    (Lo : G → BitVec 64 → Prop) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop) (tb : BitVec 64) (S S' : Sys L M B G) (i : Nat)
    (s : L) (g : G) (l : L) (es : List B) : Prop extends StMvW A R C P St Hb tb S S' i s g l es where
  nm : ∀ e ∈ es, ∀ x, R.Names e x → C.pv tb x ∨ C.own tb x ∨ Lo S.lib x ∨ Lo g x ∨ Nt R C P Hb S x
  lo : ∀ x, Lo g x → Lo S.lib x ∨ Nt R C P Hb S x ∧ ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ¬ R.Names e x
  held : ∀ e ∈ A.held s g es, ∀ x, R.Names e x → ¬ Lo g x
  rq : RqSt A R C tb s (S.view A i) es
  pw : ∀ a, ¬ C.pw s a

/-- **The start predicate's one-step facts, from the invariant** (`Lc` the library's states of the claims' calls): a
worker's move in its start is `StMv` and keeps `Lc`; another thread's move, the worker's own move that changes only
modes, and any flush keep the predicate (the start's rely, from the invariant at the move); a worker in its start
spawns nothing and stands at no phase. A hypothesis of the moves' lemmas, as `Classified` is; on x86 `St` is
`start_move`'s prefix over a run from `S0` (HANDOFF 4l (b)). -/
structure Starts (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (V : M)
    (Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop) (Post : Nat → M → Prop)
    (Lo : G → BitVec 64 → Prop) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop) (Lc : G → Prop) : Prop where
  mv : ∀ S S' Hb fl ls ms ps jc i t g l es, InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc → Lc S.lib → i < P.T →
    ps i = .start → S.thr i = some t → Step A i S S' → SD A S S' i t.st g es →
    Moves A t.tb S.lib (t.st, S.view A i) g (l, es) → (S'.thr i).map Thr.st = some l →
    StMv A R C P Hb Lo St t.tb S S' i t.st g l es
  lc : ∀ S S' Hb fl ls ms ps jc i, InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc → Lc S.lib → i < P.T →
    ps i = .start → Step A i S S' → Lc S'.lib
  keep : ∀ S S' Hb Hb' fl ls ms ps jc i j, InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc → Lc S.lib → j < P.T →
    ps j = .start → (∀ k x, Hb' k x → Hb k x ∨ Lo S.lib x ∨ ∃ w < P.ns, (P.sh w).g x) →
    (Step A i S S' ∧ (i ≠ j ∨ (S'.thr j).map Thr.st = (S.thr j).map Thr.st ∧ S'.mem = S.mem ∧
      S'.buf = S.buf ∧ S'.lib = S.lib) ∨ Flush A i S S') → St j Hb' S'
  sp : ∀ S Hb fl ls ms ps jc i t, InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc → i < P.T → ps i = .start →
    S.thr i = some t → ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o
  none : ∀ S Hb fl ls ms ps jc i t, InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc → i < P.T → ps i = .start →
    S.thr i = some t → C.ph t.st = none

/-- **What the liveness needs of a worker in its start at `S`**: it stands at no phase, spawns nothing, and a move of
it names no tracked byte. -/
def StF (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (S : Sys L M B G) (ps : Nat → Ph) : Prop :=
  ∀ i t, i < P.T → ps i = .start → S.thr i = some t → C.ph t.st = none ∧
    (∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o) ∧
    ∀ S' g l es, Step A i S S' → SD A S S' i t.st g es → Moves A t.tb S.lib (t.st, S.view A i) g (l, es) →
      (S'.thr i).map Thr.st = some l → Off R P.Trk es

theorem Starts.stF (hSt : Starts A R C P V Prog Post Lo St Lc) {S : Sys L M B G} {ls ms : Nat → L}
    {ps : Nat → Ph} {jc : Nat → Nat} (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib) :
    StF A R C P S ps := fun i t hi hp ht ↦
  ⟨hSt.none _ _ _ _ _ _ _ i t hI hi hp ht, hSt.sp _ _ _ _ _ _ _ i t hI hi hp ht,
    fun _ g l es hs hsd hmv hli ↦ (hSt.mv _ _ _ _ _ _ _ _ i t g l es hI hlc hi hp ht hs hsd hmv hli).off⟩

/-- **No move of a thread at a phase lands in the start** (no `Ev` arm leads there). -/
theorem ev_nstart {p p' : Ph} {s : L} {m : M} {l : L} {es : List B} (h : Ev A R C P p s m l es) (hp : p ≠ .out)
    (hl : C.ph l = some p') : p' ≠ .start := by
  rintro rfl
  cases p with
  | start | claim _ => exact h
  | out => exact hp rfl
  | idle => obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl] at h <;> cases h
  | gated => obtain ⟨-, ⟨h | h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl] at h <;> cases h
  | take =>
    obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩⟩ := h <;> rw [hl] at h <;> (try split at h) <;> cases h
  | got c => obtain ⟨-, -, h | ⟨-, h⟩ | ⟨-, h⟩⟩ := h <;> rw [hl] at h <;> (try split at h) <;> cases h
  | exit => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl] at h <;> cases h
  | st k => obtain ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩ := h <;> rw [hl] at h <;> (try split at h) <;> cases h
  | bump => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl] at h <;> cases h
  | wake => obtain ⟨-, -, h | h⟩ := h <;> rw [hl] at h <;> cases h
  | close => obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [hl] at h <;> cases h
  | wait j => obtain ⟨-, -, h | ⟨h, -⟩⟩ := h <;> rw [hl] at h <;> cases h

/-- **Thread 0 is never in a start**: it is the dispatcher. -/
theorem start_ne0 {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat}
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hp : ps i = .start) : i ≠ 0 := by
  rintro rfl
  rcases hbody with ⟨hpre, -⟩ | hP
  · rcases hpre.p0 with ⟨k, -, h⟩ | h <;> rw [hp] at h <;> cases h
  · have := hP.p0; rw [hp] at this; cases this

/-- Every move of a thread at a phase but `out` keeps its kind. -/
theorem ev_wk {p : Ph} {s : L} {m : M} {l : L} {es : List B} (h : Ev A R C P p s m l es) (hp : p ≠ .out) :
    C.wk l = C.wk s := by
  cases p with
  | start => exact h.elim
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
    (hown : OwnBuf R C P S ps) (hno : ps i ≠ .out) (hns : ps i ≠ .start)
    {t : Thr L} (ht : S.thr i = some t) {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb g0 (ls i, S.view A i) g (l, es)) (hsm : SmAg R C t.tb (S.view A i) (ls i))
    (hro : RoAg R C (C.roOf (ps i)) (S.view A i))
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) {p' : Ph}
    (hl : p'.free → C.ph l = some p') :
    OwnBuf R C P S' (upd ps i p') := by
  intro j t' h1 hj ht' hf hs e he x hn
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
      · exact hown j t h1 hj ht hpf hns e he x hn
      · exact hcls.own _ _ _ _ _ _ _ _ hph hsm hro hpf hd hmv e he x hn
    · rw [hb] at he; cases he
  · rw [upd_ne ps p' hji] at hf hs
    rw [hsd.1 j hji] at he
    exact hown j tj h1 hj htj hf hs e he x hn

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

/-- **A thread of the invariant is in its claim, in its start, or at its phase** (after the publication, its state
the claim's; a start's state is the start predicate's). -/
theorem thr_cases {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t) :
    (∃ c, ps i = .claim c ∧ Pub A R C P V Prog Post Hb fl S ps ls jc ∧ Prog c t.tb (ls i) t.st (S.view A i) (Hb i) fl) ∨
      ps i = .start ∨ ((∀ c, ps i ≠ .claim c) ∧ C.ph t.st = some (ps i) ∧ t.st = ls i ∧ ps i ≠ .start) := by
  have hti : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  by_cases hcl : ∃ c, ps i = .claim c
  · obtain ⟨c, hp⟩ := hcl
    have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
    exact .inl ⟨c, hp, hP, claim_prog hP hi hp ht⟩
  · by_cases hs : ps i = .start
    · exact .inr (.inl hs)
    have hnc : ∀ c, ps i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
    have hls : t.st = ls i := hti.trans (hms i hi hnc hs)
    exact .inr (.inr ⟨hnc, by rw [hls, (hph i hi hs).1, Ph.pre_of hnc], hls, hs⟩)

/-- **A thread's moves at a state of the invariant keep `Lc` and spawn nothing**: at a phase by `Claims.keep` and
`Classified.spawn`; in a claim, not back in `drain`, by `Claims.step` and `Claims.spawn`; back in `drain`, at `take`;
in its start it spawns nothing by `hsp0` (`Starts.sp`), and `Lc` is `Starts.lc`'s. -/
theorem thr_moves (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw) {S : Sys L M B G}
    {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc) (hlc : Lc S.lib)
    {i : Nat} (hi : i < P.T) {t : Thr L} (ht : S.thr i = some t)
    (hsp0 : ps i = .start → ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o) :
    (ps i ≠ .start → ∀ g l es, SmAg R C t.tb (S.view A i) t.st → RoAg R C C.roA (S.view A i) →
      Moves A t.tb S.lib (t.st, S.view A i) g (l, es) → Lc g) ∧
      ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o := by
  have hti : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  by_cases hs : ps i = .start
  · exact ⟨fun h ↦ absurd hs h, hsp0 hs⟩
  by_cases hcl : ∃ c, ps i = .claim c
  · obtain ⟨c, hp⟩ := hcl
    have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
    by_cases htk : C.ph t.st = some .take
    · exact ⟨fun _ g l es hsm hro hmv ↦ hC.keep _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv hlc,
        fun d g l m o hsp ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [htk]; simp)⟩
    · have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
      obtain ⟨⟨t0, ht0, hprog⟩, -⟩ := pub_claimR hP hi hp hc
      rw [ht] at ht0; cases ht0
      rw [tbOf_some ht] at hprog
      exact ⟨fun _ g l es _ _ hmv ↦ (hC.step c t.tb (ls i) S.lib t.st _ g l es _ _ hprog htk hmv hlc).2.1,
        hC.spawn c t.tb (ls i) t.st _ _ _ hprog htk S.lib⟩
  · have hp : C.ph t.st = some (ps i) := by
      rw [hti, hms i hi (fun c h ↦ hcl ⟨c, h⟩) hs, (hph i hi hs).1, Ph.pre_of fun c h ↦ hcl ⟨c, h⟩]
    exact ⟨fun _ g l es hsm hro hmv ↦ hC.keep _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv hlc,
      fun d g l m o hsp ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hsp) (by rw [hp]; simp)⟩

variable (C) in
/-- **Thread `i`'s move from `S` to `S'` refused its request** (`Cls.nul` of its states before and after). -/
def NulMove (S S' : Sys L M B G) (i : Nat) : Prop :=
  ∃ t t', S.thr i = some t ∧ S'.thr i = some t' ∧ C.nul t.st t'.st

variable (A R C P V Prog Hb fl Lo St Post) in
/-- **The invariant after a move of thread `i` from the memory `m`, the others' phases, protocol states and held bytes
kept**, the flag set only if `X` (the move refused a claimer's request), the shared words moved by their protocols. -/
abbrev InvK (m : M) (X : Prop) (S' : Sys L M B G) (i : Nat) (ls : Nat → L) (ps : Nat → Ph) : Prop :=
  ∃ (Hb' : Nat → BitVec 64 → Prop) (fl' : Prop) (ls' ms' : Nat → L) (ps' : Nat → Ph) (jc' : Nat → Nat),
    InvW A R C P V Prog Post Hb' fl' Lo St S' ls' ms' ps' jc' ∧ (fl' → fl ∨ X) ∧
      (∀ j, j ≠ i → ps' j = ps j ∧ ls' j = ls j ∧ Hb' j = Hb j) ∧ ShR R P m S'.mem

theorem invK_mono {X Y : Prop} (hXY : X → Y) {m : M} {S' : Sys L M B G} {i : Nat} {ls : Nat → L} {ps : Nat → Ph}
    (h : InvK A R C P V Prog Hb fl Lo Post St m X S' i ls ps) : InvK A R C P V Prog Hb fl Lo Post St m Y S' i ls ps :=
  let ⟨hb, f, a, b, c, d, hw, hf, hk⟩ := h
  ⟨hb, f, a, b, c, d, hw, fun h ↦ (hf h).imp_right hXY, hk⟩

/-- A moving step of thread `i`, at a phase outside a claim but thread 0's `out`, keeps the invariant, the held
bytes as they were (`held_phase`). -/
theorem inv_sd (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hbody : (Pre A R C P V S ps ls ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hown : OwnBuf R C P S ps) (hpr : Priv A R C P S) (hh : HeldOk A R C P Hb Lo S) {i : Nat} (hi : i < P.T)
    (hnc : ∀ c, ps i ≠ .claim c) (hno : ps i ≠ .out) (hns : ps i ≠ .start)
    (hst' : ∀ j < P.T, j ≠ i → ps j = .start → St j Hb S' ∧ ∀ x, ¬ Hb j x) {t : Thr L}
    (ht : S.thr i = some t) {l : L} {es : List B} (hsd : SD A S S' i (ls i) S'.lib es)
    (hmv : Moves A t.tb S.lib (ls i, S.view A i) S'.lib (l, es)) (hlc : Lc S.lib)
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S'.buf j = [])
    (hs : Step A i S S')
    (hsp : ∀ g l m o, ¬ A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) (hts : t.st = ls i) {X : Prop} :
    InvK A R C P V Prog Hb fl Lo Post St S.mem X S' i ls ps := by
  have hphi : C.ph (ls i) = some (ps i) := by rw [(hph i hi hns).1, Ph.pre_of hnc]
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
    rw [ev_wk (hcls.ev _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv) hno]; exact (hph i hi hns).2
  have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])
  have htS : tbOf S i = t.tb := tbOf_some ht
  obtain ⟨hh', hnm, hshm, hshi⟩ := held_phase hh hL hC.sh hHC hcls hi hphi hsm (hcls.roAg hro) hmv hsd hrn
    fun j hj ↦ let ⟨_, h⟩ := hex j hj; tbOf_eq htb h
  obtain ⟨hpr', hpv, hti, hag⟩ := priv_sd (s := ls i) (Hb := Hb) hL hpr hi hex htb hsd hlj
    (fun e he x hn tb' hne ↦ hcls.wr _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv e he x hn tb' (htS ▸ hne))
    (htS ▸ hcls.td _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv)
    (fun e _ hn x hne ↦ hcls.nowPv (ls i) S'.lib e x _ (hcls.lw _ (hC.keep _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv hlc))
      (by rw [hphi]; simp) hn hne)
    (fun e he x hn j hj _ ↦ hnm e he x hn j hj) hli (htS ▸ hcls.smAgP hphi hsm (hcls.roAg hro) hmv)
  replace hpv := hpv.withSh (fun j hj _ ↦ hh.shr_view hL hC.sh hh' hshm hj) fun j hj _ ↦ hh.ro_agree hL hh' hj
  have hownH : Agree R (Hb i) (S'.view A i) (A.view (S.view A i) es) := fun x hx ↦ by
    rw [sd_viewX hL (fun e he _ hne ↦ hnm e he x hne i hi hx) hsd, byte_view hL]
  have hthr' : ∀ j, (S'.thr j).map Thr.st = if j < P.T then some (upd ms i l j) else none := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [hli]; simp [hi]
    · rw [hlj j hji, hthr j, upd_ne ms l hji]
  have hbT' : ∀ j, P.T ≤ j → S'.buf j = [] := fun j hj ↦ by rw [hsd.1 j (by omega)]; exact hbT j hj
  have hown' : ∀ p' : Ph, (p'.free → C.ph l = some p') → OwnBuf R C P S' (upd ps i p') := fun p' hl ↦
    own_sd hcls (fun j _ hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])) hphi hown hno hns ht hsd hmv hsm
      (hcls.roAg hro) htb hl
  have hlp : ∀ p', C.ph l = some p' → p' ≠ .start :=
    fun p' hl ↦ ev_nstart (hcls.ev _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv) hno hl
  have hst'' : ∀ p', p' ≠ .start → ∀ j < P.T, upd ps i p' j = .start → St j Hb S' ∧ ∀ x, ¬ Hb j x :=
    fun p' hp' j hj hs ↦ by
      by_cases hji : j = i
      · subst hji; rw [upd_same] at hs; exact absurd hs hp'
      · rw [upd_ne ps p' hji] at hs; exact hst' j hj hji hs
  have hfin : ∀ p' jc', C.ph l = some p' →
      ((Pre A R C P V S' (upd ps i p') (upd ls i l) ∧ ∀ i, jc' i = 0) ∨
        Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) jc') →
        InvK A R C P V Prog Hb fl Lo Post St S.mem X S' i ls ps :=
    fun p' jc' hl hb ↦ ⟨Hb, fl, upd ls i l, upd ms i l, upd ps i p', jc', ⟨hthr', hbT',
      fun j hj hs ↦ by
        by_cases hji : j = i
        · subst hji; simp [hl, hwk, Ph.pre_of fun c h ↦ hcls.noClaim l c (h ▸ hl)]
        · rw [upd_ne ls l hji, upd_ne ps p' hji]; rw [upd_ne ps p' hji] at hs; exact hph j hj hs,
      fun j hj hnc' hs ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · rw [upd_ne ms l hji, upd_ne ls l hji]; rw [upd_ne ps p' hji] at hnc' hs; exact hms j hj hnc' hs,
      hb, hown' p' fun _ ↦ hl, hpr', hh', hst'' p' (hlp p' hl)⟩, .inl,
      fun j hj ↦ ⟨upd_ne ps p' hj, upd_ne ls l hj, rfl⟩, hshm⟩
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
        (hC.keep _ _ _ _ _ _ _ _ hphi hsm (hcls.roAg hro) hmv hlc)
    · exact hfin p' jc hl (.inl ⟨h, hz⟩)
    · exact hfin p' _ hl (.inr h)
  · rcases pub_move hL hC hok hcls hP hi hphi (hph i hi hns).2 hsd hmv hsm hro hlc hno hli hpv
      ⟨htS, hti.trans htS, by rw [← htS]; exact hag⟩ hownH (hh.ro_mover hL hh' hi hsd) hshi hng with
      ⟨p', jc', hl, h⟩ | ⟨c, hpc, -, h⟩
    · exact hfin p' jc' hl (.inr h)
    · refine ⟨Hb, fl, ls, upd ms i l, upd ps i (.claim c), jc, ⟨hthr', hbT', fun j hj hs ↦ ?_, fun j hj hnc' hs ↦ ?_,
        .inr h, hown' _ (fun hf ↦ by cases hf), hpr', hh', hst'' (.claim c) (by simp)⟩, .inl,
        fun j hj ↦ ⟨upd_ne ps _ hj, rfl, rfl⟩, hshm⟩
      · by_cases hji : j = i
        · subst hji; rw [upd_same]; exact ⟨by rw [(hph j hj hns).1, hpc]; rfl, (hph j hj hns).2⟩
        · rw [upd_ne ps _ hji] at hs ⊢; exact hph j hj hs
      · by_cases hji : j = i
        · subst hji; rw [upd_same] at hnc'; exact absurd rfl (hnc' c)
        · rw [upd_ne ms l hji]; rw [upd_ne ps _ hji] at hnc' hs; exact hms j hj hnc' hs

/-- **A claim's step keeps the invariant**: the claimer, in claim `c` and not back in `drain`, steps as the claim's
run does (`Claims.step`), holding the bytes `H'` after it (`held_claim`), the flag set if the move was refused; its
phase and protocol state stay. A claim waits only at a draining step (`Claims.wait`), so a woken claimer's return takes
nothing from the library. The threads' modes: a sleeper on a word the step moves off its value gets the mover's wake
owed (`Claims.pw`), a wake owed is kept or done with a count above every sleeper's number (`wake_all`), and a running
word's guarded bytes stay with a thread at no phase (`HStep`, `Claims.fin`). -/
theorem inv_cstep (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) (hown : OwnBuf R C P S ps) (hpr : Priv A R C P S)
    (hh : HeldOk A R C P Hb Lo S) {i c : Nat}
    (hkG : ∀ Hb' : Nat → BitVec 64 → Prop, (∀ k x, Hb' k x → Hb k x ∨ Lo S.lib x ∨ ∃ w < P.ns, (P.sh w).g x) →
      ∀ j < P.T, j ≠ i → ps j = .start → St j Hb' S')
    (hsts0 : ∀ j < P.T, ps j = .start → ∀ x, ¬ Hb j x)
    (hi : i < P.T) (hp : ps i = .claim c) {t : Thr L} (ht : S.thr i = some t) (htk : C.ph t.st ≠ some .take)
    {l : L} {es : List B} (hsd : SD A S S' i t.st S'.lib es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A i) S'.lib (l, es)) (hlc : Lc S.lib)
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hgv : t.mode = .run → ¬ A.direct t.st → A.wake t.st = none →
      ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ A.gives S.lib S'.lib e)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S'.buf j = [])
    (hs : Step A i S S') :
    InvK A R C P V Prog Hb fl Lo Post St S.mem (C.nul t.st l) S' i ls ps := by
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
  replace hpv := hpv.withSh (fun j hj _ ↦ hh.shr_view hL hC.sh hh' hshm hj) fun j hj _ ↦ hh.ro_agree hL hh' hj
  refine ⟨upd Hb i H', fl ∨ C.nul t.st l, ls, upd ms i l, ps, jc, ⟨fun j ↦ ?_,
    fun j hj ↦ by rw [hsd.1 j (by omega)]; exact hbT j hj, hph, fun j hj hnc hns ↦ ?_,
    .inr (pub_claim hL hC hok hP hi hsd hpv ⟨htS, hti.trans htS, by rw [← htS]; exact hag⟩
      (hh.ro_mover hL hh' hi hsd)
      (fun e he hn x hx hne ↦ (hnow e he hn x hne).1 hx) hp ⟨t', ht', hst⟩ .inl hprog' hhs.2.2.2.2.2.1 htd hwr
      hshi), ?_,
    hpr', hh', fun j hj hsj ↦ ?_⟩, id, fun j hj ↦ ⟨rfl, rfl, upd_ne Hb H' hj⟩, hshm⟩
  · by_cases hji : j = i
    · subst hji; rw [hli]; simp [hi]
    · rw [hlj j hji, hthr j, upd_ne ms l hji]
  · by_cases hji : j = i
    · subst hji; exact absurd hp (hnc c)
    · rw [upd_ne ms l hji]; exact hms j hj hnc hns
  · intro j t'' h1 hj ht'' hf hsj e he
    by_cases hji : j = i
    · subst hji; rw [hp] at hf; cases hf
    · obtain ⟨tj, htj⟩ := hex j hj
      rw [tb_eq htb htj ht'']
      rw [hsd.1 j hji] at he
      exact hown j tj h1 hj htj hf hsj e he
  · by_cases hji : j = i
    · subst hji; rw [hp] at hsj; cases hsj
    · refine ⟨hkG _ (fun k x hx ↦ ?_) j hj hji hsj, by rw [upd_ne Hb H' hji]; exact hsts0 j hj hsj⟩
      by_cases hki : k = i
      · subst hki
        rw [upd_same] at hx
        rcases hhs.2.1 x hx with h | ⟨h, -⟩ | ⟨w, hw, hg, -⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨w, hw, hg⟩)
      · rw [upd_ne Hb H' hki] at hx; exact .inl hx

/-- **A claimer back in `drain` settles** (`pub_settle`): the invariant's witnesses with its phase `take` and its
state as its protocol state. -/
theorem inv_settle (hC : Claims A R C P V Prog Post Lc Lo) {S : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none)
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i).pre ∧ C.wk (ls i) = decide (i ≠ 0))
    (hms : ∀ i < P.T, (∀ c, ps i ≠ .claim c) → ps i ≠ .start → ms i = ls i)
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) (hown : OwnBuf R C P S ps) {i c : Nat} (hi : i < P.T)
    (hp : ps i = .claim c) (htk : C.ph (ms i) = some .take) :
    (∀ j < P.T, upd ps i .take j ≠ .start → C.ph (upd ls i (ms i) j) = some (upd ps i .take j).pre ∧
      C.wk (upd ls i (ms i) j) = decide (j ≠ 0)) ∧
    (∀ j < P.T, (∀ c, upd ps i .take j ≠ .claim c) → upd ps i .take j ≠ .start → ms j = upd ls i (ms i) j) ∧
    Pub A R C P V Prog Post Hb fl S (upd ps i .take) (upd ls i (ms i)) jc ∧ OwnBuf R C P S (upd ps i .take) := by
  have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
  obtain ⟨⟨t, ht, hprog⟩, -⟩ := pub_claimR hP hi hp hc
  have hst : t.st = ms i := by have := hthr i; rw [ht] at this; simpa [hi] using this
  rw [hst] at hprog
  obtain ⟨hk, hpost⟩ := hC.done c _ _ _ _ _ _ hprog htk
  refine ⟨fun j hj hs ↦ ?_, fun j hj hnc hs ↦ ?_, pub_settle hC hP hi hp hk hpost, ?_⟩
  · by_cases hji : j = i
    · subst hji; rw [upd_same, upd_same]; exact ⟨htk, by rw [hk.2]; exact (hph j hj (by rw [hp]; simp)).2⟩
    · rw [upd_ne ls _ hji, upd_ne ps _ hji]; rw [upd_ne ps _ hji] at hs; exact hph j hj hs
  · by_cases hji : j = i
    · subst hji; simp
    · rw [upd_ne ls _ hji]; rw [upd_ne ps _ hji] at hnc hs; exact hms j hj hnc hs
  · intro j t' h1 hj ht' hf hs
    by_cases hji : j = i
    · subst hji; rw [upd_same] at hf; cases hf
    · rw [upd_ne ps _ hji] at hf hs; exact hown j t' h1 hj ht' hf hs

/-- **Every flush keeps the pool's invariant, with its witnesses.** -/
theorem inv_flush_w (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hSt : Starts A R C P V Prog Post Lo St Lc)
    {S S' : Sys L M B G} {i : Nat} {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib) (hf : Flush A i S S') :
    InvW A R C P V Prog Post Hb fl Lo St S' ls ms ps jc ∧ ShR R P S.mem S'.mem := by
  have hst' : ∀ j < P.T, ps j = .start → St j Hb S' := fun j hj hs ↦
    hSt.keep _ _ _ _ _ _ _ _ _ i j hI hlc hj hs (fun _ _ h ↦ .inl h) (.inr hf)
  obtain ⟨hthr, hbT, hph, hms, hbody, hown, hpr, hh, hsts⟩ := hI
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
    hph, hms, ?_, fun j t h1 hj ht hfr hs e he ↦
      hown j t h1 hj (by rw [← hthr']; exact ht) hfr hs e (flush_sub hf j e he),
    hpr', hh', fun j hj hs ↦ ⟨hst' j hj hs, (hsts j hj hs).2⟩⟩
  rcases hbody with ⟨hpre, hz⟩ | hP
  · rcases pre_flush (Prog := Prog) (Post := Post) (Hb := Hb) (fl := fl) hL hok hpre hi hf with h | h
    · exact .inl ⟨h, hz⟩
    · exact .inr (by rw [show jc = fun _ ↦ 0 from funext hz]; exact h)
  · exact .inr (pub_flush hL hC hok hP hi hf hpvf hvh (fun k hk ↦ hh.shr_view hL hC.sh hh' hshm hk)
      fun k hk ↦ hh.ro_agree hL hh' hk)

/-- **A worker's move in its start keeps the invariant** (`Starts.mv`, `StMv`): it names no tracked byte, so `Pre`
and `Pub` stay (`pre_worker`, `pub_free`); it stays in its start or lands at a free phase of its loop, its buffer on
its own bytes there; the held bytes stay as they were (`held_mv`), its slot's handle by `RqSt`; it names no shared
word's byte and owes no wake, and it holds none of a running word's guarded bytes (it holds none). -/
theorem inv_st (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw)
    (hSt : Starts A R C P V Prog Post Lo St Lc) {S S' : Sys L M B G} {ls ms : Nat → L} {ps : Nat → Ph}
    {jc : Nat → Nat} (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib) {i : Nat}
    (hi : i < P.T) (hp : ps i = .start) {t : Thr L} (ht : S.thr i = some t) {l : L} {es : List B}
    (hstp : Step A i S S') (hsd : SD A S S' i t.st S'.lib es)
    (hmv : Moves A t.tb S.lib (t.st, S.view A i) S'.lib (l, es))
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none ∧ S'.buf j = [])
    (hkeep : ∀ j < P.T, j ≠ i → ps j = .start → St j Hb S') {X : Prop} :
    InvK A R C P V Prog Hb fl Lo Post St S.mem X S' i ls ps := by
  have M := hSt.mv _ _ _ _ _ _ _ _ i t _ l es hI hlc hi hp ht hstp hsd hmv hli
  have hsp := hSt.sp _ _ _ _ _ _ _ i t hI hi hp ht
  obtain ⟨hthr, hbT, hph, hms, hbody, hown, hpr, hh, hsts⟩ := hI
  have h0 : i ≠ 0 := start_ne0 hbody hp
  have hHb : ∀ x, ¬ Hb i x := (hsts i hi hp).2
  have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])
  have htS : tbOf S i = t.tb := tbOf_some ht
  have htbS : ∀ j < P.T, tbOf S' j = tbOf S j := fun j hj ↦ let ⟨_, h⟩ := hex j hj; tbOf_eq htb h
  -- the move names no shared word's byte: a word's bytes are free, off the private and free workers' bytes, tracked
  have hwv : ∀ k < P.ns, (P.sh k).v (R.byte S'.mem) = (P.sh k).v (R.byte S.mem) := fun k hk ↦
    hC.sh.vc k hk _ _ fun x hb ↦ sd_mem hL hsd fun e he hn ↦ by
      have hf := hh.sw x ⟨k, hk, hb⟩
      obtain ⟨-, o2, o3⟩ := hC.sh.off k hk x (.inl hb)
      rcases M.nm e he x hn with h | h | h | h | h
      · exact o2 _ h
      · exact o3 _ h
      · exact hf.1 h
      · exact (M.lo x h).elim hf.1 fun h ↦ h.1.2.1 ⟨k, hk, hb⟩
      · exact h.2.1 ⟨k, hk, hb⟩
  have hrn : RunOk A R C P Hb S' := by
    refine ⟨hrun, pend_step hh.run.sl hstp (fun t' ht' ↦ by rw [ht] at ht'; cases ht'; exact hsp S.mem) ?_ ?_, ?_⟩
    · rintro j tj a v - - - - ⟨-, k, hk, rfl, -⟩ hv hv'
      rw [hC.word k hk, hwv k hk, ← hC.word k hk] at hv'; exact absurd hv hv'
    · intro t' a ht' hpw; rw [ht] at ht'; cases ht'; exact absurd hpw (M.pw a)
    · intro k hk hi' hd
      rw [hwv k hk] at hi' hd
      obtain ⟨j, hj, tj, htj, hn, hg⟩ := hh.run.rn k hk hi' hd
      have hji : j ≠ i := fun h ↦ by subst h; obtain ⟨x, hx⟩ := hC.sh.gne k hk; exact hHb x (hg x hx)
      obtain ⟨⟨t', ht', hst, -⟩, -⟩ := step_other hstp hji htj
      exact ⟨j, hj, t', ht', hst ▸ hn, hg⟩
  have hrq := hh.rq_start hL hcls hi hsd M.rq (fun x hx hl ↦ (M.lo x hl).resolve_right fun h ↦ h.1.2.2.2.1 hx)
    htbS htS fun j hj hji ↦ htS ▸ hpr.dtb j i hj hi hji
  obtain ⟨hh', hnm, hshm, -⟩ :=
    held_mv hh hL hC.sh hcls hi (fun e he x hn ↦ .inr (M.nm e he x hn)) M.lo M.held hsd hrn hrq
  obtain ⟨hpr', hpv, -, -⟩ := priv_sd (s := t.st) (Hb := Hb) hL hpr hi hex htb hsd hlj
    (fun e he x hn tb' hne ↦ M.wr e he x hn tb' (htS ▸ hne)) (htS ▸ M.td)
    (fun e he hn x hne ↦ M.now e he hn x hne _) (fun e he x hn j hj _ ↦ hnm e he x hn j hj) hli
    (htS ▸ hcls.smAg (hpr.sm i hi t ht) hmv M.th)
  replace hpv := hpv.withSh (fun j hj _ ↦ hh.shr_view hL hC.sh hh' hshm hj) fun j hj _ ↦ hh.ro_agree hL hh' hj
  obtain ⟨p', hpf, hps', hland⟩ := M.land
  have hthr' : ∀ j, (S'.thr j).map Thr.st = if j < P.T then some (upd ms i l j) else none := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [hli]; simp [hi]
    · rw [hlj j hji, hthr j, upd_ne ms l hji]
  refine ⟨Hb, fl, upd ls i l, upd ms i l, upd ps i p', jc, ⟨hthr', fun j hj ↦ by rw [hsd.1 j (by omega)]; exact hbT j hj,
    fun j hj hs ↦ ?_, fun j hj hnc hs ↦ ?_, ?_, ?_, hpr', hh', fun j hj hs ↦ ?_⟩, .inl,
    fun j hj ↦ ⟨upd_ne ps p' hj, upd_ne ls l hj, rfl⟩, hshm⟩
  · by_cases hji : j = i
    · subst hji
      rw [upd_same] at hs
      obtain ⟨hl, hwk, -⟩ := hland hs
      simp only [upd_same]
      exact ⟨by rw [hl, Ph.pre_of fun c h ↦ by subst h; exact absurd hpf (by simp [Ph.free])], by rw [hwk]; simp [h0]⟩
    · rw [upd_ne ls l hji, upd_ne ps p' hji]; rw [upd_ne ps p' hji] at hs; exact hph j hj hs
  · by_cases hji : j = i
    · subst hji; simp
    · rw [upd_ne ms l hji, upd_ne ls l hji]; rw [upd_ne ps p' hji] at hnc hs; exact hms j hj hnc hs
  · rcases hbody with ⟨hpre, hz⟩ | hP
    · refine .inl ⟨pre_worker hL hpre h0 hsd (.inl M.off) hpf fun hs ↦ ?_, hz⟩
      have hvw : wd (R.byte (S.view A i)) P.gen = W R S P.gen :=
        wd_congr fun x hx ↦ view_off hL (hpre.bw i (by omega) hi) x (Site.trk_gen hx)
      have := (hland hs).2.2.2.1
      rwa [hvw, hpre.gen] at this
    · have hc := (hP.cap i (by omega) hi).1 hp
      have hrem : p' ≠ .start → C.rem l ≤ W R S P.gen := fun hs ↦ by
        have := (hland hs).2.2.2.1
        rwa [pub_wd hL hP hi (by rw [hp]; simp) fun x ↦ Site.trk_gen] at this
      exact .inr (pub_free hL hC hP hi h0 hsd hpv (.inl M.off) (by rw [hp]; rfl) hpf hrem
        ⟨fun _ ↦ hc, by rw [hc]; exact Nat.zero_le _, fun _ ↦ by rw [hc]; unfold cap; split <;> omega⟩)
  · intro j t' h1 hj ht' hf hs e he x hn
    by_cases hji : j = i
    · subst hji
      rw [upd_same] at hs
      rw [tb_eq htb ht ht']
      exact (hland hs).2.2.1 e he x hn
    · obtain ⟨tj, htj⟩ := hex j hj
      rw [tb_eq htb htj ht']
      rw [upd_ne ps p' hji] at hf hs
      rw [hsd.1 j hji] at he
      exact hown j tj h1 hj htj hf hs e he x hn
  · by_cases hji : j = i
    · subst hji; rw [upd_same] at hs; exact ⟨hps' hs, hHb⟩
    · rw [upd_ne ps p' hji] at hs; exact ⟨hkeep j hj hji hs, (hsts j hj hs).2⟩

/-- **Every flush, and every step but thread 0's from `out`, keeps the pool's invariant**, with every other thread's
phase, protocol state and held bytes as they were (a thread that does not move keeps its ghost claim), the flag set
only by a refused move (`NulMove`). -/
theorem inv_move_w (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc) {S S' : Sys L M B G} {i : Nat}
    {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib)
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    InvK A R C P V Prog Hb fl Lo Post St S.mem (NulMove C S S' i) S' i ls ps := by
  rcases h with hf | ⟨hs, hno⟩
  · obtain ⟨hI', hsh⟩ := inv_flush_w hL hC hok hcls hSt hI hlc hf
    exact ⟨Hb, fl, ls, ms, ps, jc, hI', .inl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, hsh⟩
  -- another worker's start predicate after the step (`Starts.keep`)
  have hkeepG : ∀ Hb' : Nat → BitVec 64 → Prop, (∀ k x, Hb' k x → Hb k x ∨ Lo S.lib x ∨ ∃ w < P.ns, (P.sh w).g x) →
      ∀ j < P.T, j ≠ i → ps j = .start → St j Hb' S' := fun Hb' hH j hj hji hs' ↦
    hSt.keep _ _ _ Hb' _ _ _ _ _ i j hI hlc hj hs' hH (.inl ⟨hs, .inl (Ne.symm hji)⟩)
  have hkeep : ∀ j < P.T, j ≠ i → ps j = .start → St j Hb S' := hkeepG Hb fun _ _ h ↦ .inl h
  have hI0 := hI
  obtain ⟨hthr, hbT, hph, hms, hbody, hown, hpr, hh, hsts⟩ := hI
  · obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hex : ∀ j < P.T, ∃ tj, S.thr j = some tj := fun j hj ↦ thr_some (s := ms j) (by rw [hthr j]; simp [hj])
    have hrun := run_step hex hh.run.wt hs
    -- a claimer back in `drain` settles first
    obtain ⟨ls₁, ps₁, hph, hms, hbody, hown, hset, hsame, hps1⟩ : ∃ (ls' : Nat → L) (ps' : Nat → Ph),
        (∀ i < P.T, ps' i ≠ .start → C.ph (ls' i) = some (ps' i).pre ∧ C.wk (ls' i) = decide (i ≠ 0)) ∧
        (∀ i < P.T, (∀ c, ps' i ≠ .claim c) → ps' i ≠ .start → ms i = ls' i) ∧
        ((Pre A R C P V S ps' ls' ∧ ∀ i, jc i = 0) ∨ Pub A R C P V Prog Post Hb fl S ps' ls' jc) ∧
        OwnBuf R C P S ps' ∧ (∀ c, ps' i = .claim c → C.ph t.st ≠ some .take) ∧
        (∀ j, j ≠ i → ps' j = ps j ∧ ls' j = ls j) ∧ ∀ j, ps' j = .start → ps j = .start := by
      by_cases hset : ∃ c, ps i = .claim c ∧ C.ph t.st = some .take
      · obtain ⟨c, hp, htk⟩ := hset
        have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
        obtain ⟨h1, h2, h3, h4⟩ := inv_settle hC hthr hph hms hP hown hi hp (hti ▸ htk)
        refine ⟨_, _, h1, h2, .inr h3, h4, (fun c' h ↦ by rw [upd_same] at h; cases h),
          fun j hj ↦ ⟨upd_ne ps _ hj, upd_ne ls _ hj⟩, fun j hj ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; rw [upd_same] at hj; cases hj
        · rwa [upd_ne ps _ hji] at hj
      · exact ⟨ls, ps, hph, hms, hbody, hown, fun c hp htk ↦ hset ⟨c, hp, htk⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ h ↦ h⟩
    have hst1 : ∀ j < P.T, j ≠ i → ps₁ j = .start → St j Hb S' ∧ ∀ x, ¬ Hb j x := fun j hj hji hs' ↦
      ⟨hkeep j hj hji (hps1 j hs'), (hsts j hj (hps1 j hs')).2⟩
    have hkG1 : ∀ Hb' : Nat → BitVec 64 → Prop, (∀ k x, Hb' k x → Hb k x ∨ Lo S.lib x ∨ ∃ w < P.ns, (P.sh w).g x) →
        ∀ j < P.T, j ≠ i → ps₁ j = .start → St j Hb' S' := fun Hb' hH j hj hji hs' ↦
      hkeepG Hb' hH j hj hji (hps1 j hs')
    have hsts1 : ∀ j < P.T, ps₁ j = .start → ∀ x, ¬ Hb j x := fun j hj hs' ↦ (hsts j hj (hps1 j hs')).2
    -- the move's witnesses, the others' as after the settling
    have hback : InvK A R C P V Prog Hb fl Lo Post St S.mem (NulMove C S S' i) S' i ls₁ ps₁ →
        InvK A R C P V Prog Hb fl Lo Post St S.mem (NulMove C S S' i) S' i ls ps :=
      fun ⟨hb, f, a, b, c, d, hw, hf, hk, hsh⟩ ↦ ⟨hb, f, a, b, c, d, hw, hf, fun j hj ↦
        ⟨(hk j hj).1.trans (hsame j hj).1, (hk j hj).2.1.trans (hsame j hj).2, (hk j hj).2.2⟩, hsh⟩
    -- a claim's step refuses only as `NulMove` says
    have hnul : ∀ l, (S'.thr i).map Thr.st = some l → C.nul t.st l → NulMove C S S' i := fun l hli hn ↦ by
      obtain ⟨t', ht'⟩ := thr_some hli
      rw [ht'] at hli
      exact ⟨t, t', ht, ht', by rw [Option.some.inj hli]; exact hn⟩
    have hmvs := thr_moves hC hcls hthr hph hms hbody hlc hi ht
      fun h ↦ hSt.sp _ _ _ _ _ _ _ i t hI0 hi (hps1 i h) ht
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
        hph, hms, body_same hm hb htj hth hbody, ⟨fun j t' h1 hj ht' hfr hs' e he ↦ ?_,
          priv_same hm hb htj hth hpr, hh', fun j hj hs' ↦ ?_⟩⟩,
        .inl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, by rw [hm]; exact fun k _ ↦ ⟨.refl _, fun _ _ _ ↦ rfl⟩⟩
      · obtain ⟨t0, ht0⟩ := thr_some (by rw [← hth j, ht']; rfl)
        rw [tb_eq (fun _ _ ↦ step_tb hs) ht0 ht']
        rw [hb] at he
        exact hown j t0 h1 hj ht0 hfr hs' e he
      · by_cases hji : j = i
        · subst hji
          exact ⟨hSt.keep _ _ _ _ _ _ _ _ _ j j hI0 hlc hj (hps1 j hs') (fun _ _ h ↦ .inl h) (.inl ⟨hs, .inr ⟨hth j, hm, hb, hlb⟩⟩),
            (hsts j hj (hps1 j hs')).2⟩
        · exact hst1 j hj hji hs'
    rotate_right
    · exact absurd hsp (hmvs.2 _ _ _ _ _)
    all_goals subst hlb
    · by_cases hps : ps i = .start
      · exact inv_st hL hC hcls hSt hI0 hlc hi hps ht hs ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hli hlj
          (fun _ _ ↦ step_tb hs) hrun hkeep
      have hns : ps₁ i ≠ .start := fun h ↦ hps (hps1 i h)
      refine hback ?_
      by_cases hcl : ∃ c, ps₁ i = .claim c
      · obtain ⟨c, hp⟩ := hcl
        have hP : Pub A R C P V Prog Post Hb fl S ps₁ ls₁ jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
        exact invK_mono (hnul _ hli) (inv_cstep hL hC hok hcls hthr hbT hph hms hP hown hpr hh hkG1 hsts1 hi hp ht
          (hset c hp) ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hlc hli hlj (fun _ _ ↦ step_tb hs) (fun _ _ _ ↦ hgv) hrun hs)
      · have hnc : ∀ c, ps₁ i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
        have hls : t.st = ls₁ i := hti.trans (hms i hi hnc hns)
        have hph' : C.ph t.st = some (ps₁ i) := by rw [hls, (hph i hi hns).1, Ph.pre_of hnc]
        have hno' : ps₁ i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
        rw [hls] at hd hmv hm hb
        exact inv_sd hL hC hok hcls hHC hthr hbT hph hms hbody hown hpr hh hi hnc hno' hns hst1 ht
          ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hlc hli hlj (fun _ _ ↦ step_tb hs) hrun hs (hmvs.2 _) hls
    · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      rw [← hv] at hmv
      by_cases hps : ps i = .start
      · exact inv_st hL hC hcls hSt hI0 hlc hi hps ht hs ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hli hlj
          (fun _ _ ↦ step_tb hs) hrun hkeep
      have hns : ps₁ i ≠ .start := fun h ↦ hps (hps1 i h)
      refine hback ?_
      by_cases hcl : ∃ c, ps₁ i = .claim c
      · obtain ⟨c, hp⟩ := hcl
        have hP : Pub A R C P V Prog Post Hb fl S ps₁ ls₁ jc := hbody.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
        exact invK_mono (hnul _ hli) (inv_cstep hL hC hok hcls hthr hbT hph hms hP hown hpr hh hkG1 hsts1 hi hp ht
          (hset c hp) ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hlc hli hlj (fun _ _ ↦ step_tb hs)
          (fun hr hd hw ↦ by
            rcases h3 with h | h | h
            · exact absurd h hd
            · exact absurd hw h
            · rw [hr] at h; cases h) hrun hs)
      · have hnc : ∀ c, ps₁ i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
        have hls : t.st = ls₁ i := hti.trans (hms i hi hnc hns)
        have hph' : C.ph t.st = some (ps₁ i) := by rw [hls, (hph i hi hns).1, Ph.pre_of hnc]
        have hno' : ps₁ i ≠ .out := fun h ↦ hno t ht (by rw [hph', h])
        rw [hls] at hmv
        exact inv_sd hL hC hok hcls hHC hthr hbT hph hms hbody hown hpr hh hi hnc hno' hns hst1 ht
          ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hlc hli hlj (fun _ _ ↦ step_tb hs) hrun hs (hmvs.2 _) hls

/-- **Every flush, and every step but thread 0's from `out`, keeps the pool's invariant.** -/
theorem inv_move (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc) {S S' : Sys L M B G} {i : Nat}
    (hI : Inv A R C P V Prog Post Lo St S) (hlc : Lc S.lib)
    (h : Flush A i S S' ∨ (Step A i S S' ∧ ∀ t, S.thr i = some t → C.ph t.st ≠ some .out)) :
    Inv A R C P V Prog Post Lo St S' :=
  let ⟨_, _, _, _, _, _, hw⟩ := hI
  let ⟨a, f, b, c, d, e, hw', _⟩ := inv_move_w hL hC hok hcls hHC hSt hw hlc h
  ⟨a, f, b, c, d, e, hw'⟩

/-- **Every move from a state of the invariant keeps the library's state in `Lc`** (`thr_moves`; a worker in its
start by `Starts.lc`). -/
theorem lc_move (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw)
    (hSt : Starts A R C P V Prog Post Lo St Lc) {S S' : Sys L M B G} {i : Nat}
    (hI : Inv A R C P V Prog Post Lo St S) (hlc : Lc S.lib) (h : Step A i S S' ∨ Flush A i S S') : Lc S'.lib := by
  rcases h with hs | hf
  · obtain ⟨_, _, ls, ms, ps, jc, hIw⟩ := hI
    obtain ⟨hthr, -, hph, hms, hbody, -, hpr, hh, -⟩ := id hIw
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    by_cases hps : ps i = .start
    · exact hSt.lc _ _ _ _ _ _ _ _ i hIw hlc hi hps hs
    obtain ⟨hk, hsp⟩ := thr_moves hC hcls hthr hph hms hbody hlc hi ht fun h ↦ absurd h hps
    replace hk := fun g l es ↦ hk hps g l es (hpr.sm i hi t ht) (hh.ro_view hL hcls hi)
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
in its start by `StMv.lo` (only untracked bytes); a mode change or a flush leaves the library's state. -/
theorem others_free_apart (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc) {S S' : Sys L M B G} {i k : Nat}
    {ls ms : Nat → L} {ps : Nat → Ph} {jc : Nat → Nat}
    (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib) (hk : k < P.T) (hik : i ≠ k)
    (h : Step A i S S' ∨ Flush A i S S') : ∀ x, Hb k x → Lo S'.lib x → Lo S.lib x := by
  intro x hx hl
  rcases h with hs | hf
  · have hI0 := hI
    obtain ⟨hthr, -, hph, hms, hbody, -, hpr, hh, -⟩ := hI
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at hti
    have hsm := hpr.sm i hi t ht
    have hro := hh.ro_view hL hcls hi
    -- the move `Moves A t.tb S.lib (t.st, d) S'.lib (l, es)` of thread `i` from the view `d` it reads
    have hmv : ∀ d l es, Moves A t.tb S.lib (t.st, d) S'.lib (l, es) → d = S.view A i →
        SD A S S' i t.st S'.lib es → (S'.thr i).map Thr.st = some l → Lo S.lib x := by
      intro d l es hmv hd hsd hli
      subst hd
      rcases thr_cases hthr hph hms hbody hi ht with ⟨c, hp, hP, hprog⟩ | hp | ⟨-, hp, -⟩
      · by_cases htk : C.ph t.st = some .take
        · exact hHC.lo _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv x hl
        · obtain ⟨-, -, -, hnext⟩ := hC.step c t.tb (ls i) S.lib t.st _ S'.lib l es _ _ hprog htk hmv hlc
          obtain ⟨H', -, hhs⟩ := hnext (hh.hok hi)
          exact (hhs.2.2.2.1 x hl).resolve_right fun h ↦ hh.apart i k hi hk hik x h hx
      · exact ((hSt.mv _ _ _ _ _ _ _ _ i t _ l es hI0 hlc hi hp ht hs hsd hmv hli).lo x hl).resolve_right
          fun h ↦ h.1.1 k hk hx
      · exact hHC.lo _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv x hl
    rcases step_shape_lib hs ht with ⟨-, -, -, hlb⟩ | ⟨g, l, es, hd, hm, hm', hb, hbj, hli, -, hlb, -⟩ |
        ⟨g, l, es, hb0, hm, hm', hb, hbj, hli, -, hlb, -⟩ | ⟨g, l, m, o, hsp⟩
    · rw [hlb] at hl; exact hl
    · subst hlb; exact hmv _ _ _ hm rfl ⟨hbj, .inl ⟨hd, hm', hb⟩⟩ hli
    · subst hlb
      have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
      exact hmv _ _ _ hm hv.symm ⟨hbj, .inr ⟨hb0, hm', hb⟩⟩ hli
    · exact absurd hsp ((thr_moves hC hcls hthr hph hms hbody hlc hi ht
        fun h ↦ hSt.sp _ _ _ _ _ _ _ i t hI0 hi h ht).2 _ _ _ _ _)
  · rw [(flush_shape hf).2.1] at hl; exact hl

/-- **Another thread's move keeps every live block of which thread `k` holds the first byte live, with its size**
(`Bk`, the form AltLib3 carries): at a phase by `LiveCls.ph`; in a claim by `LiveCls.claim`, the block's first byte
being `k`'s and so not the claimer's (`HeldOk.apart`); in its start by `hstB`; a mode change or a flush leaves the
library's state. -/
theorem others_keep_live {Bk : G → BitVec 64 → Nat → Prop} (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo)
    (hcls : Classified A R C P Lc Lw) (hLv : LiveCls A R C Prog Lc Bk) (hSt : Starts A R C P V Prog Post Lo St Lc)
    {S S' : Sys L M B G} {i k : Nat} {ls ms : Nat → L}
    {ps : Nat → Ph} {jc : Nat → Nat} (hI : InvW A R C P V Prog Post Hb fl Lo St S ls ms ps jc) (hlc : Lc S.lib)
    (hk : k < P.T) (hik : i ≠ k) (h : Step A i S S' ∨ Flush A i S S')
    (hstB : ps i = .start → ∀ t g l es, S.thr i = some t → Moves A t.tb S.lib (t.st, S.view A i) g (l, es) →
      ∀ q n, Hb k q → Bk S.lib q n → Bk g q n) :
    ∀ q n, Hb k q → Bk S.lib q n → Bk S'.lib q n := by
  intro q n hq hb
  rcases h with hs | hf
  · have hI0 := hI
    obtain ⟨hthr, -, hph, hms, hbody, -, hpr, hh, -⟩ := hI
    obtain ⟨t, ht⟩ := step_thr hs
    have hti := hthr i
    rw [ht] at hti
    have hi : i < P.T := Classical.byContradiction fun h ↦ by simp [h] at hti
    -- the move `Moves A t.tb S.lib (t.st, d) S'.lib (l, es)` of thread `i` from the view `d` it reads
    have hmv : ∀ d l es, Moves A t.tb S.lib (t.st, d) S'.lib (l, es) → d = S.view A i → Bk S'.lib q n := by
      intro d l es hmv hd
      subst hd
      have hsm := hpr.sm i hi t ht
      have hro := hh.ro_view hL hcls hi
      rcases thr_cases hthr hph hms hbody hi ht with ⟨c, -, -, hprog⟩ | hp | ⟨-, hp, -⟩
      · by_cases htk : C.ph t.st = some .take
        · exact hLv.ph _ _ _ _ _ _ _ _ htk hsm (hcls.roAg hro) hmv hlc q n hb
        · exact hLv.claim c t.tb (ls i) S.lib t.st _ S'.lib l es _ _ hprog htk hmv hlc q n hb
            fun h ↦ hh.apart i k hi hk hik q h hq
      · exact hstB hp t _ l es ht hmv q n hq hb
      · exact hLv.ph _ _ _ _ _ _ _ _ hp hsm (hcls.roAg hro) hmv hlc q n hb
    rcases step_shape_lib hs ht with ⟨-, -, -, hlb⟩ | ⟨g, l, es, -, hm, -, -, -, -, -, hlb, -⟩ |
        ⟨g, l, es, hb0, hm, -, -, -, -, -, hlb, -⟩ | ⟨g, l, m, o, hsp⟩
    · rw [hlb]; exact hb
    · subst hlb; exact hmv _ _ _ hm rfl
    · subst hlb; exact hmv _ _ _ hm (by simp [Sys.view, hb0, Arch.view])
    · exact absurd hsp ((thr_moves hC hcls hthr hph hms hbody hlc hi ht
        fun h ↦ hSt.sp _ _ _ _ _ _ _ i t hI0 hi h ht).2 _ _ _ _ _)
  · rw [(flush_shape hf).2.1]; exact hb

end ProverAsm.Threads.Inv.Gen
