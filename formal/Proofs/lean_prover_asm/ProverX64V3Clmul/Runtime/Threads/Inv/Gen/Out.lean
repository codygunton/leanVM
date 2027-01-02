import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Keep

/-!
# What the invariant gives: along a run to `out`, and at `out`

- `inv_upto`: the invariant at every moment of a run from a state of it, up to and including thread 0's first
  arrival at `out`;
- `pub_out`: at `out`, **the pool's legal state** (`Legal`): every worker free (in its start, its loop, or gated),
  no buffer holding a tracked byte, the entry word closed with `exited` its joins; and every claim's `Post` on
  thread 0's view.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop}

theorem sumTo_eq_zero {f : Nat → Nat} : ∀ {T : Nat}, sumTo f T = 0 → ∀ i < T, f i = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | T + 1, h, i, hi => by
    simp only [sumTo] at h
    by_cases hT : i = T
    · subst hT; omega
    · exact sumTo_eq_zero (T := T) (by omega) i (by omega)

theorem Ph.free_of {p : Ph} (hw : p.wrk = true) (hj : p.jn.toNat = 0) : p.free = true := by
  cases p <;> simp_all [Ph.wrk, Ph.jn, Ph.free]

/-- **The pool's legal state** (with respect to the tracked bytes of `P`): each worker free, remembering a
generation not past the pool's, its buffer holding no tracked byte and its own bytes only (`Cls.own` of its thread
pointer), the entry word closed. One predicate for the end of one call and the start of the next (`legal_next`). -/
structure Legal (R : Rd M B) (C : Cls L) (P : Site) (S : Sys L M B G) (ps : Nat → Ph) (ls : Nat → L) : Prop where
  free : ∀ i, 1 ≤ i → i < P.T → (ps i).free
  rem : ∀ i, 1 ≤ i → i < P.T → ps i ≠ .start → C.rem (ls i) ≤ W R S P.gen
  off : ∀ i, 1 ≤ i → i < P.T → Off R P.Trk (S.buf i).flatten
  own : ∀ i, 1 ≤ i → i < P.T → ∃ t, S.thr i = some t ∧
    (ps i ≠ .start → ∀ e ∈ (S.buf i).flatten, ∀ x, R.Names e x → C.own t.tb x)
  closed : Closed (W R S P.ent)

theorem Legal.ownBuf {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} (h : Legal R C P S ps ls) :
    OwnBuf R C P S ps := fun i t h1 hi ht _ hs ↦ by
  obtain ⟨t', ht', h⟩ := h.own i h1 hi
  rw [ht] at ht'; cases ht'; exact h hs

/-- `Legal` reads the protocol states of the workers not in their start only. -/
theorem Legal.congr {S : Sys L M B G} {ps : Nat → Ph} {ls ls' : Nat → L} (h : Legal R C P S ps ls)
    (he : ∀ i, 1 ≤ i → i < P.T → ps i ≠ .start → ls' i = ls i) : Legal R C P S ps ls' :=
  { h with rem := fun i h1 hi hs ↦ by rw [he i h1 hi hs]; exact h.rem i h1 hi hs }

/-- `OwnBuf` with every worker there and free: `Legal`'s `own`. -/
theorem own_legal {S : Sys L M B G} {ps : Nat → Ph} {ms : Nat → L}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hown : OwnBuf R C P S ps)
    (hf : ∀ i, 1 ≤ i → i < P.T → (ps i).free) (i : Nat) (h1 : 1 ≤ i) (hi : i < P.T) :
    ∃ t, S.thr i = some t ∧ (ps i ≠ .start → ∀ e ∈ (S.buf i).flatten, ∀ x, R.Names e x → C.own t.tb x) :=
  let ⟨t, ht⟩ := thr_some (s := ms i) (by rw [hthr i]; simp [hi])
  ⟨t, ht, hown i t h1 hi ht (hf i h1 hi)⟩

/-- **At `out`**: the pool legal, thread 0's buffer off the tracked bytes, `exited` the joins, every claim's
`Post` on thread 0's view. -/
theorem pub_out (hC : Claims A R C P V Prog Post Lc Lo) (hL : Laws A R) {S : Sys L M B G}
    {ps : Nat → Ph} {ls ms : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post Hb fl S ps ls jc)
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ms j) else none) (hown : OwnBuf R C P S ps)
    (hT : 0 < P.T) (h0 : ps 0 = .out) :
    Legal R C P S ps ls ∧ Off R P.Trk (S.buf 0).flatten ∧ W R S P.ent = W R S P.exi + closedBit ∧
      ∀ c, P.Cl c → Post c (S.view A 0) := by
  have hJ := sumTo_eq_zero (hP.out h0)
  have hfree : ∀ i, 1 ≤ i → i < P.T → (ps i).free := fun i h1 hi ↦ by
    have h1' := hJ i hi
    have hw := hP.pw i h1 hi
    simp only [show i ≠ 0 by omega, ↓reduceIte] at h1'
    exact Ph.free_of hw h1'
  have hnc : ∀ i < P.T, ¬ (ps i).bt := fun i hi h ↦ by
    by_cases h0' : i = 0
    · subst h0'; rw [h0] at h; simp at h
    · exact (Ph.free_cls (n := P.n) (hfree i (by omega) hi)).2.2.2.2 h
  have hoff : ∀ i < P.T, Off R P.Trk (S.buf i).flatten := fun i hi e he x hn hx ↦
    hnc i hi (hP.bufT i hi e he x hn hx).2
  have hnh : ∀ i < P.T, ∀ c, ¬ (ps i).holds c := fun i hi c hh ↦ by
    by_cases h0' : i = 0
    · subst h0'; rw [h0] at hh; exact hh
    · exact (Ph.free_cls (n := P.n) (hfree i (by omega) hi)).2.2.2.1 c hh
  have he := hP.ent
  have hb := hP.bal
  rw [h0] at he
  refine ⟨⟨hfree, fun i h1 hi hs ↦ hP.rem i h1 hi hs, fun i _ hi ↦ hoff i hi,
    own_legal hthr hown hfree, by unfold Closed; simp [Ph.cl0] at he; omega⟩,
    hoff 0 hT, by simp [Ph.cl0] at he; rw [hP.out h0] at hb; omega, fun c hc ↦ ?_⟩
  have hdr := hP.drawn (by rw [h0]; rfl)
  rcases hP.claims c hc with ⟨h1, -⟩ | ⟨k, hk, h1, -⟩ | ⟨k, hk, h1, -⟩ | ⟨-, -, k, hk, h2, -⟩
  · exact absurd hc.1 (by omega)
  · exact absurd (by rw [h1]; rfl) (hnh k hk c)
  · exact absurd (by rw [h1]; rfl) (hnh k hk c)
  · refine hC.postFrame c _ _ h2 fun x hx ↦ ?_
    have ht := Site.trk_xc hc hx
    rw [view_off hL (hoff k hk) x ht, view_off hL (hoff 0 (by omega)) x ht]

/-- No worker stands at `out` (in a claim by `Claims.out`, in its start by `Starts.none`). -/
theorem inv_no_out (hC : Claims A R C P V Prog Post Lc Lo) (hSt : Starts A R C P V Prog Post Lo St Lc)
    {S : Sys L M B G} (hI : Inv A R C P V Prog Post Lo St S)
    {i : Nat} {t : Thr L} (hi0 : i ≠ 0) (ht : S.thr i = some t) : C.ph t.st ≠ some .out := fun ho ↦ by
  obtain ⟨Hb, fl, ls, ms, ps, jc, hIw⟩ := hI
  obtain ⟨hthr, -, hph, hms, hb, -⟩ := id hIw
  have := hthr i
  rw [ht] at this
  by_cases hi : i < P.T
  · simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at this
    by_cases hs : ps i = .start
    · rw [hSt.none _ _ _ _ _ _ _ i t hIw hi hs ht] at ho; cases ho
    by_cases hcl : ∃ c, ps i = .claim c
    · obtain ⟨c, hp⟩ := hcl
      have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hb.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hi c hp
      have hc : P.Cl c := ⟨hP.tcl i c hi hp, (hP.tick i c hi (by rw [hp]; rfl)).1⟩
      obtain ⟨⟨t0, ht0, hprog⟩, -⟩ := pub_claimR hP hi hp hc
      rw [ht] at ht0; cases ht0
      exact hC.not_out hprog ho
    · have hnc : ∀ c, ps i ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
      have h := (hph i hi hs).1
      rw [Ph.pre_of hnc, ← hms i hi hnc hs, ← this, ho, Option.some.injEq] at h
      rcases hb with ⟨hp, -⟩ | hp
      · have := hp.pw i (by omega) hi; rw [← h] at this; cases this
      · have := hp.pw i (by omega) hi; rw [← h] at this; cases this
  · simp [hi] at this

/-- **The invariant along a run**, from a state of it, up to and including thread 0's first arrival at `out`. -/
theorem inv_upto (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc) {r : Run A}
    (h0 : Inv A R C P V Prog Post Lo St (r.s 0)) (hl0 : Lc (r.s 0).lib) {n : Nat}
    (hn : ∀ k < n, ∀ t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out) :
    ∀ k ≤ n, Inv A R C P V Prog Post Lo St (r.s k) ∧ Lc (r.s k).lib
  | 0, _ => ⟨h0, hl0⟩
  | k + 1, hk => by
    obtain ⟨ih, ihl⟩ := inv_upto hL hC hok hcls hHC hSt h0 hl0 hn k (by omega)
    rcases r.next k with hs | hf | ⟨-, -, he⟩
    · refine ⟨inv_move hL hC hok hcls hHC hSt ih ihl (.inr ⟨hs, fun t ht ho ↦ ?_⟩),
        lc_move hL hC hcls hSt ih ihl (.inl hs)⟩
      by_cases hw : r.who k = 0
      · rw [hw] at ht; exact hn k (by omega) t ht ho
      · exact inv_no_out hC hSt ih hw ht ho
    · exact ⟨inv_move hL hC hok hcls hHC hSt ih ihl (.inl hf), lc_move hL hC hcls hSt ih ihl (.inr hf)⟩
    · rw [he]; exact ⟨ih, ihl⟩

/-- **At thread 0's arrival at `out`**, from the invariant: the threads at their phases or in their start, the pool
legal, thread 0's buffer off the tracked bytes, `exited` the joins, every claim's `Post` on thread 0's view. -/
theorem inv_out (hC : Claims A R C P V Prog Post Lc Lo) (hL : Laws A R) {S : Sys L M B G}
    (hI : Inv A R C P V Prog Post Lo St S) {t : Thr L} (ht : S.thr 0 = some t) (ho : C.ph t.st = some .out) :
    ∃ (ls : Nat → L) (ps : Nat → Ph), (∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) ∧
      (∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0)) ∧
      (∀ i < P.T, ps i = .start → ∃ H, St i H S) ∧ ps 0 = .out ∧
      Legal R C P S ps ls ∧ Off R P.Trk (S.buf 0).flatten ∧ W R S P.ent = W R S P.exi + closedBit ∧
      ∀ c, P.Cl c → Post c (S.view A 0) := by
  obtain ⟨Hb, fl, ls, ms, ps, jc, hthr, -, hph, hms, hb, hown, -, -, hsts⟩ := hI
  have h0 := hthr 0
  rw [ht] at h0
  have hT : 0 < P.T := Classical.byContradiction fun h ↦ by simp [h] at h0
  simp only [Option.map_some, hT, ↓reduceIte, Option.some.injEq] at h0
  have hp0 : ps 0 = .out := by
    by_cases hcl : ∃ c, ps 0 = .claim c
    · obtain ⟨c, hp⟩ := hcl
      have hP : Pub A R C P V Prog Post Hb fl S ps ls jc := hb.resolve_left fun ⟨hpre, _⟩ ↦ pre_nc hpre hT c hp
      have hc : P.Cl c := ⟨hP.tcl 0 c hT hp, (hP.tick 0 c hT (by rw [hp]; rfl)).1⟩
      obtain ⟨⟨t0, ht0, hprog⟩, -⟩ := pub_claimR hP hT hp hc
      rw [ht] at ht0; cases ht0
      exact absurd ho (hC.not_out hprog)
    · have hnc : ∀ c, ps 0 ≠ .claim c := fun c h ↦ hcl ⟨c, h⟩
      have hs0 : ps 0 ≠ .start := fun h ↦ start_ne0 hb h rfl
      have := (hph 0 hT hs0).1
      rw [Ph.pre_of hnc, ← hms 0 hT hnc hs0, ← h0, ho, Option.some.injEq] at this
      exact this.symm
  rcases hb with ⟨hp, -⟩ | hP
  · rcases hp.p0 with ⟨k, -, h⟩ | h <;> rw [hp0] at h <;> cases h
  · -- at `out` every worker is free: no thread is in a claim, so each state is its protocol state
    obtain ⟨hlg, hoff, hent, hpost⟩ := pub_out hC hL hP hthr hown hT hp0
    have hnc : ∀ i < P.T, ∀ c, ps i ≠ .claim c := fun i hi c h ↦ by
      by_cases h0' : i = 0
      · subst h0'; rw [hp0] at h; cases h
      · have := hlg.free i (by omega) hi; rw [h] at this; cases this
    refine ⟨ms, ps, hthr, fun i hi hs ↦ ?_, fun i hi hs ↦ ⟨Hb, (hsts i hi hs).1⟩, hp0,
      hlg.congr fun i _ hi hs ↦ hms i hi (hnc i hi) hs, hoff, hent, hpost⟩
    rw [hms i hi (hnc i hi) hs, ← Ph.pre_of (hnc i hi)]; exact hph i hi hs

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

/-- **The invariant at a site's state**: the pool legal, the private bytes kept, thread 0 before the opening's first store, its buffer
fenced and off the entry word and the generation, `V` its view, `G0` the generation; the shared words' bytes, the
guarded bytes of a word not begun and what a complete word published not the library's and named by no buffer. -/
theorem inv_start {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop} {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, ps i ≠ .start → C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hst : ∀ i < P.T, ps i = .start → St i (fun _ _ ↦ False) S)
    (hlg : Legal R C P S ps ls) (h0 : ps 0 = .st 0) (hg : W R S P.gen = P.G0) (hF : Fenced R (S.buf 0))
    (hoe : Off R (In8 P.ent) (S.buf 0).flatten) (hog : Off R (In8 P.gen) (S.buf 0).flatten)
    (htd : ∀ i < P.T, ∀ g ∈ S.buf i, TD R P.Trk g) (hpr : Priv A R C P S)
    (hlt : ∀ i < P.T, ∀ g ∈ S.buf i, TD R (Lo S.lib) g)
    (hrun : RunOk A R C P (fun _ _ ↦ False) S)
    (hsw : ∀ x, P.Sw x → Free R P (fun _ _ ↦ False) Lo S x)
    (hinc : ∀ k < P.ns, (P.sh k).inc (wv R P S k) → ∀ x, (P.sh k).g x → Free R P (fun _ _ ↦ False) Lo S x)
    (hdone : ∀ k < P.ns, (P.sh k).done (wv R P S k) → ∀ x, (P.sh k).pub (R.byte S.mem) x →
      Free R P (fun _ _ ↦ False) Lo S x ∧ ¬ P.Trk x ∧ (∀ tb, ¬ C.pv tb x) ∧ (∀ tb, ¬ C.own tb x) ∧ ¬ P.Sw x)
    (hro : ∀ x, C.ro x → Free R P (fun _ _ ↦ False) Lo S x ∧ R.byte S.mem x = C.rv x) (hrq : RqOk R C P Lo S) :
    Inv A R C P (S.view A 0) Prog Post Lo St S :=
  have hnc : ∀ i < P.T, ∀ c, ps i ≠ .claim c := fun i hi c h ↦ by
    by_cases h0' : i = 0
    · subst h0'; rw [h0] at h; cases h
    · have := hlg.free i (by omega) hi; rw [h] at this; cases this
  ⟨fun _ _ ↦ False, False, ls, ls, ps, fun _ ↦ 0, hthr, hbT,
    fun i hi hs ↦ by rw [Ph.pre_of (hnc i hi)]; exact hph i hi hs, fun _ _ _ _ ↦ rfl, .inl ⟨{
    p0 := .inl ⟨0, by omega, h0⟩
    pw := hlg.free
    gen := hg
    rem := fun i h1 hi hs ↦ hg ▸ hlg.rem i h1 hi hs
    closed := hlg.closed
    bw := hlg.off
    view := fun _ _ ↦ rfl
    vctr := fun h ↦ absurd h0 h
    vexi := fun h ↦ by rw [h0] at h; simp at h
    ng := hog
    b0 := fun _ ↦ ⟨hF, hoe⟩
    b1 := fun h ↦ by rw [h0] at h; cases h
    td := htd }, fun _ ↦ rfl⟩, hlg.ownBuf, hpr,
    ⟨fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ _ h ↦ h,
      fun i hi g hg ↦ td_mono (hlt i hi g hg) fun _ _ _ _ hx ↦ hx.resolve_left id, hrun, hsw, hinc, hdone, hro, hrq.1,
      hrq.2⟩, fun i hi hs ↦ ⟨hst i hi hs, fun _ h ↦ h⟩⟩

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {Lc Lw : G → Prop}

/-- **A worker's move that leaves the tracked bytes keeps the pool legal** (`Q`), landing at the free phase `p'`
remembering at most the generation, its buffer on its own bytes after it unless in its start. -/
theorem legal_quiet (hL : Laws A R) {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} (hlg : Legal R C P S ps ls)
    {i : Nat} {s l : L} {g : G} {es : List B} (hsd : SD A S S' i s g es) (hq : Q A R P s (S.view A i) es)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    {p' : Ph} (hp' : p'.free) (hr : p' ≠ .start → C.rem l ≤ W R S P.gen)
    (hown : ∃ t', S'.thr i = some t' ∧ (p' ≠ .start → ∀ e ∈ (S'.buf i).flatten, ∀ x, R.Names e x → C.own t'.tb x)) :
    Legal R C P S' (upd ps i p') (upd ls i l) ∧ Agree R P.Trk S'.mem S.mem ∧
      ∀ j, Agree R P.Trk (S'.view A j) (S.view A j) := by
  obtain ⟨hm, hv, hE, -⟩ := sd_quiet hL hsd hq
  have hg : W R S' P.gen = W R S P.gen := W_congr fun x hx ↦ hm x (Site.trk_gen hx)
  refine ⟨⟨fun j h1' hj ↦ ?_, fun j h1' hj hs ↦ ?_, fun j h1' hj e he x hn hx ↦
    hlg.off j h1' hj e (hE j e he x hn hx) x hn hx, fun j h1' hj ↦ ?_,
    by rw [W_congr fun x hx ↦ hm x (Site.trk_ent hx)]; exact hlg.closed⟩, hm, hv⟩
  · by_cases hji : j = i
    · subst hji; rw [upd_same]; exact hp'
    · rw [upd_ne ps p' hji]; exact hlg.free j h1' hj
  · rw [hg]
    by_cases hji : j = i
    · subst hji; rw [upd_same] at hs; rw [upd_same]; exact hr hs
    · rw [upd_ne ps p' hji] at hs; rw [upd_ne ls l hji]; exact hlg.rem j h1' hj hs
  · by_cases hji : j = i
    · subst hji
      obtain ⟨t', ht', ho⟩ := hown
      exact ⟨t', ht', fun hs ↦ by rw [upd_same] at hs; exact ho hs⟩
    · obtain ⟨t, ht, ho⟩ := hlg.own j h1' hj
      obtain ⟨t', ht', he⟩ := htb j t ht
      refine ⟨t', ht', fun hs ↦ ?_⟩
      rw [upd_ne ps p' hji] at hs
      rw [he, hsd.1 j hji]; exact ho hs

/-- **After the return, the pool stays legal and its workers write no tracked byte**: a move of a worker from the
pool's legal state keeps it, and keeps every tracked byte of memory and of every view (the claims' outputs
above all: the result stays). -/
theorem legal_step (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} (hlg : Legal R C P S ps ls) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) (hph : C.ph (ls i) = some (ps i))
    {t : Thr L} (ht : S.thr i = some t) {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A t.tb g0 (ls i, S.view A i) g (l, es)) (hsm : SmAg R C t.tb (S.view A i) (ls i))
    (hro : RoAg R C (C.roOf (ps i)) (S.view A i))
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) :
    ∃ p', C.ph l = some p' ∧ p' ≠ .start ∧ Legal R C P S' (upd ps i p') (upd ls i l) ∧ Agree R P.Trk S'.mem S.mem ∧
      ∀ j, Agree R P.Trk (S'.view A j) (S.view A j) := by
  have hev := hcls.ev _ g0 (ls i) (S.view A i) g l es (ps i) hph hsm hro hmv
  have hns : ps i ≠ .start := fun h ↦ by rw [h] at hev; exact hev
  have hvw : ∀ a, (∀ x, In8 a x → P.Trk x) → wd (R.byte (S.view A i)) a = W R S a := fun a ha ↦
    wd_congr fun x hx ↦ view_off hL (hlg.off i h1 hi) x (ha x hx)
  have hf := hlg.free i h1 hi
  have hr := hlg.rem i h1 hi
  have key : ∀ p', C.ph l = some p' → p'.free → (p' ≠ .start → C.rem l ≤ W R S P.gen) →
      Q A R P (ls i) (S.view A i) es → ∃ p', C.ph l = some p' ∧ p' ≠ .start ∧
        Legal R C P S' (upd ps i p') (upd ls i l) ∧
        Agree R P.Trk S'.mem S.mem ∧ ∀ j, Agree R P.Trk (S'.view A j) (S.view A j) := fun p' hl hp' hr' hq ↦ by
    have hown := own_sd hcls (fun j h1' hj ↦ (hlg.own j h1' hj).imp fun _ h ↦ h.1) hph hlg.ownBuf
      (fun h ↦ by rw [h] at hf; cases hf) hns ht hsd hmv hsm hro htb fun _ ↦ hl
    obtain ⟨t', ht', -⟩ := htb i t ht
    exact ⟨p', hl, ev_nstart hev (fun h ↦ by rw [h] at hf; cases hf) hl, legal_quiet hL hlg hsd hq htb hp' hr'
      ⟨t', ht', fun hs ↦ hown i t' h1 hi ht' (by rw [upd_same]; exact hp') (by rw [upd_same]; exact hs)⟩⟩
  generalize hp : ps i = p at hev hf hr
  cases p with
  | start => exact hev.elim
  | idle =>
    obtain ⟨-, hoff, ⟨h, hr'⟩ | ⟨h, hr', -⟩⟩ := hev
    · exact key _ h rfl (fun _ ↦ by rw [hr']; exact hr (by simp)) (.inl hoff)
    · exact key _ h rfl (fun _ ↦ by rw [hr', hvw _ fun x ↦ Site.trk_gen]; exact Nat.le_refl _) (.inl hoff)
  | gated =>
    obtain ⟨hk, ⟨h | h, hq⟩ | ⟨-, -, hnc, -⟩⟩ := hev
    · exact key _ h rfl (fun _ ↦ by rw [hk.1]; exact hr (by simp)) hq
    · exact key _ h rfl (fun _ ↦ by rw [hk.1]; exact hr (by simp)) hq
    · rw [hvw _ fun x ↦ Site.trk_ent] at hnc; exact absurd hlg.closed hnc
  | _ => cases hf

/-- **Refused**: a machine one of whose workers, in its loop, can write a tracked byte (a claim's output after the
return) is not classified, so no invariant of this route covers it. -/
theorem refused_writes_output {tb : BitVec 64} {g0 g : G} {s : L} {m : M} {l : L} {es : List B} {e : B}
    {x : BitVec 64} (hs : C.ph s = some .idle) (hsm : SmAg R C tb m s) (hro : RoAg R C (C.roOf .idle) m)
    (hmv : Moves A tb g0 (s, m) g (l, es)) (he : e ∈ es) (hn : R.Names e x) (hx : P.Trk x) : ¬ Classified A R C P Lc Lw :=
  fun hc ↦ (hc.ev tb g0 s m g l es .idle hs hsm hro hmv).2.1 e he x hn hx

/-- **The site's claims' bytes lie off every byte a free worker may write** (`Cls.own`, whatever its thread
pointer): a premise of the layout, once for each site. -/
def Apart (C : Cls L) (P : Site) : Prop := ∀ tb x, C.own tb x → ¬ P.X x

/-- **A second call composes**: the pool's legal state for the site `P` is its legal state for the next site `P'`,
of the same pool (its threads, its words) with its claims' bytes apart from the free workers' (`Apart`): the
start premise of `inv_start` for `P'`; a worker still in its start buffers no byte of `P'`'s claims (`hst`). -/
theorem legal_next {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {P' : Site} (hlg : Legal R C P S ps ls)
    (hT : P'.T = P.T) (hw : P'.ctr = P.ctr ∧ P'.exi = P.exi ∧ P'.ent = P.ent ∧ P'.gen = P.gen)
    (hap : Apart C P') (hst : ∀ i, 1 ≤ i → i < P.T → ps i = .start → Off R P'.X (S.buf i).flatten) :
    Legal R C P' S ps ls := by
  obtain ⟨hc, he, hn, hg⟩ := hw
  have hW : ∀ x, P'.Wd x → P.Wd x := fun x h ↦ by unfold Site.Wd at h ⊢; rwa [hc, he, hn, hg] at h
  refine ⟨fun i h1 hi ↦ hlg.free i h1 (hT ▸ hi), fun i h1 hi hs ↦ by rw [hg]; exact hlg.rem i h1 (hT ▸ hi) hs,
    fun i h1 hi e hm x hx hX ↦ ?_, fun i h1 hi ↦ hlg.own i h1 (hT ▸ hi), by rw [hn]; exact hlg.closed⟩
  rcases hX with hX | hX
  · by_cases hs : ps i = .start
    · exact hst i h1 (hT ▸ hi) hs e hm x hx hX
    obtain ⟨t, -, ho⟩ := hlg.own i h1 (hT ▸ hi)
    exact hap t.tb x (ho hs e hm x hx) hX
  · exact hlg.off i h1 (hT ▸ hi) e hm x hx (.inr (hW x hX))

end ProverAsm.Threads.Inv.Gen
