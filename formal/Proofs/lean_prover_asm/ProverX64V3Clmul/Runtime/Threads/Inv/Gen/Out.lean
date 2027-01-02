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
  {Prog : Nat → L → M → Prop} {Post : Nat → M → Prop}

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
generation not past the pool's, no buffer holding a tracked byte, the entry word closed. One predicate for the end
of one call and the start of the next. -/
structure Legal (R : Rd M B) (C : Cls L) (P : Site) (S : Sys L M B G) (ps : Nat → Ph) (ls : Nat → L) : Prop where
  free : ∀ i, 1 ≤ i → i < P.T → (ps i).free
  rem : ∀ i, 1 ≤ i → i < P.T → ps i ≠ .start → C.rem (ls i) ≤ W R S P.gen
  off : ∀ i < P.T, Off R P.Trk (S.buf i).flatten
  closed : Closed (W R S P.ent)

/-- **At `out`**: the pool legal, `exited` the joins, every claim's `Post` on thread 0's view. -/
theorem pub_out (hC : Claims A R C P V Prog Post) (hL : Laws A R) {S : Sys L M B G}
    {ps : Nat → Ph} {ls : Nat → L} {jc : Nat → Nat} (hP : Pub A R C P V Prog Post S ps ls jc) (h0 : ps 0 = .out) :
    Legal R C P S ps ls ∧ W R S P.ent = W R S P.exi + closedBit ∧ ∀ c, P.Cl c → Post c (S.view A 0) := by
  have hJ := sumTo_eq_zero (hP.out h0)
  have hfree : ∀ i, 1 ≤ i → i < P.T → (ps i).free := fun i h1 hi ↦ by
    have h1' := hJ i hi
    have hw := hP.pw i h1 hi
    simp only [show i ≠ 0 by omega, ↓reduceIte] at h1'
    exact Ph.free_of hw h1'
  have hnc : ∀ i < P.T, ¬ ((∃ c, ps i = .claim c) ∨ ps i = .take) := fun i hi h ↦ by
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
  refine ⟨⟨hfree, fun i h1 hi hs ↦ hP.rem i h1 hi hs, hoff, by unfold Closed; simp [Ph.cl0] at he; omega⟩,
    by simp [Ph.cl0] at he; rw [hP.out h0] at hb; omega, fun c hc ↦ ?_⟩
  have hdr := hP.drawn (by rw [h0]; rfl)
  rcases hP.claims c hc with ⟨h1, -⟩ | ⟨k, hk, h1, -⟩ | ⟨k, hk, h1, -⟩ | ⟨-, -, k, hk, h2, -⟩
  · exact absurd hc.1 (by omega)
  · exact absurd (by rw [h1]; rfl) (hnh k hk c)
  · exact absurd (by rw [h1]; rfl) (hnh k hk c)
  · refine hC.postFrame c _ _ h2 fun x hx ↦ ?_
    have ht := Site.trk_xc hc hx
    rw [view_off hL (hoff k hk) x ht, view_off hL (hoff 0 (by omega)) x ht]

/-- No worker stands at `out`. -/
theorem inv_no_out {S : Sys L M B G} (hI : Inv A R C P V Prog Post S) {i : Nat} {t : Thr L} (hi0 : i ≠ 0)
    (ht : S.thr i = some t) : C.ph t.st ≠ some .out := fun ho ↦ by
  obtain ⟨ls, ps, jc, hthr, -, hph, hb⟩ := hI
  have := hthr i
  rw [ht] at this
  by_cases hi : i < P.T
  · simp only [Option.map_some, hi, ↓reduceIte, Option.some.injEq] at this
    have h := (hph i hi).1
    rw [← this, ho, Option.some.injEq] at h
    rcases hb with ⟨hp, -⟩ | hp
    · have := hp.pw i (by omega) hi; rw [← h] at this; cases this
    · have := hp.pw i (by omega) hi; rw [← h] at this; cases this
  · simp [hi] at this

/-- **The invariant along a run**, from a state of it, up to and including thread 0's first arrival at `out`. -/
theorem inv_upto (hL : Laws A R) (hC : Claims A R C P V Prog Post) (hok : P.Ok) (hcls : Classified A R C P)
    {r : Run A} (h0 : Inv A R C P V Prog Post (r.s 0)) {n : Nat}
    (hn : ∀ k < n, ∀ t, (r.s k).thr 0 = some t → C.ph t.st ≠ some .out) : ∀ k ≤ n, Inv A R C P V Prog Post (r.s k)
  | 0, _ => h0
  | k + 1, hk => by
    have ih := inv_upto hL hC hok hcls h0 hn k (by omega)
    rcases r.next k with hs | hf | ⟨-, -, he⟩
    · refine inv_move hL hC hok hcls ih (.inr ⟨hs, fun t ht ho ↦ ?_⟩)
      by_cases hw : r.who k = 0
      · rw [hw] at ht; exact hn k (by omega) t ht ho
      · exact inv_no_out ih hw ht ho
    · exact inv_move hL hC hok hcls ih (.inl hf)
    · rw [he]; exact ih

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site}
  {Prog : Nat → L → M → Prop} {Post : Nat → M → Prop}

/-- **The invariant at a site's state**: the pool legal, thread 0 before the opening's first store, its buffer
fenced and off the entry word and the generation, `V` its view, `G0` the generation. -/
theorem inv_start {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    (hthr : ∀ j, (S.thr j).map Thr.st = if j < P.T then some (ls j) else none) (hbT : ∀ j, P.T ≤ j → S.buf j = [])
    (hph : ∀ i < P.T, C.ph (ls i) = some (ps i) ∧ C.wk (ls i) = decide (i ≠ 0))
    (hlg : Legal R C P S ps ls) (h0 : ps 0 = .st 0) (hg : W R S P.gen = P.G0) (hF : Fenced R (S.buf 0))
    (hoe : Off R (In8 P.ent) (S.buf 0).flatten) (hog : Off R (In8 P.gen) (S.buf 0).flatten)
    (htd : ∀ i < P.T, ∀ g ∈ S.buf i, TD R P.Trk g) : Inv A R C P (S.view A 0) Prog Post S :=
  ⟨ls, ps, fun _ ↦ 0, hthr, hbT, hph, .inl ⟨{
    p0 := .inl ⟨0, by omega, h0⟩
    pw := hlg.free
    gen := hg
    rem := fun i h1 hi hs ↦ hg ▸ hlg.rem i h1 hi hs
    closed := hlg.closed
    bw := fun i _ hi ↦ hlg.off i hi
    view := fun _ _ ↦ rfl
    vctr := fun h ↦ absurd h0 h
    vexi := fun h ↦ by rw [h0] at h; simp at h
    ng := hog
    b0 := fun _ ↦ ⟨hF, hoe⟩
    b1 := fun h ↦ by rw [h0] at h; cases h
    td := htd }, fun _ ↦ rfl⟩⟩

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site}

/-- **After the return, the pool stays legal and its workers write no tracked byte**: a move of a worker from the
pool's legal state keeps it, and keeps every tracked byte of memory and of every view (the claims' outputs
above all: the result stays). -/
theorem legal_step (hL : Laws A R) (hcls : Classified A R C P) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} (hlg : Legal R C P S ps ls) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T)
    (hph : C.ph (ls i) = some (ps i)) {tb : BitVec 64} {g0 g : G} {l : L} {es : List B}
    (hsd : SD A S S' i (ls i) g es) (hmv : Moves A tb g0 (ls i, S.view A i) g (l, es)) :
    ∃ p', C.ph l = some p' ∧ Legal R C P S' (upd ps i p') (upd ls i l) ∧ Agree R P.Trk S'.mem S.mem ∧
      ∀ j, Agree R P.Trk (S'.view A j) (S.view A j) := by
  have hev := hcls.ev tb g0 (ls i) (S.view A i) g l es (ps i) hph hmv
  have hvw : ∀ a, (∀ x, In8 a x → P.Trk x) → wd (R.byte (S.view A i)) a = W R S a := fun a ha ↦
    wd_congr fun x hx ↦ view_off hL (hlg.off i hi) x (ha x hx)
  have hf := hlg.free i h1 hi
  have hr := hlg.rem i h1 hi
  have key : ∀ p', C.ph l = some p' → p'.free → (p' ≠ .start → C.rem l ≤ W R S P.gen) →
      Q A R P (ls i) (S.view A i) es → ∃ p', C.ph l = some p' ∧ Legal R C P S' (upd ps i p') (upd ls i l) ∧
        Agree R P.Trk S'.mem S.mem ∧ ∀ j, Agree R P.Trk (S'.view A j) (S.view A j) := fun p' hl hp' hr' hq ↦ by
    obtain ⟨hm, hv, hE, -⟩ := sd_quiet hL hsd hq
    have hg : W R S' P.gen = W R S P.gen := W_congr fun x hx ↦ hm x (Site.trk_gen hx)
    refine ⟨p', hl, ⟨fun j h1' hj ↦ ?_, fun j h1' hj hs ↦ ?_, fun j hj e he x hn hx ↦
      hlg.off j hj e (hE j e he x hn hx) x hn hx, by rw [W_congr fun x hx ↦ hm x (Site.trk_ent hx)]; exact hlg.closed⟩,
      hm, hv⟩
    · by_cases hji : j = i
      · subst hji; rw [upd_same]; exact hp'
      · rw [upd_ne ps p' hji]; exact hlg.free j h1' hj
    · rw [hg]
      by_cases hji : j = i
      · subst hji; rw [upd_same] at hs; rw [upd_same]; exact hr' hs
      · rw [upd_ne ps p' hji] at hs; rw [upd_ne ls l hji]; exact hlg.rem j h1' hj hs
  generalize hp : ps i = p at hev hf hr
  cases p with
  | start =>
    obtain ⟨-, hoff, h | ⟨h, hr'⟩⟩ := hev
    · exact key _ h rfl (fun h ↦ absurd rfl h) (.inl hoff)
    · exact key _ h rfl (fun _ ↦ by rw [← hvw _ fun x ↦ Site.trk_gen]; exact hr') (.inl hoff)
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
    {x : BitVec 64} (hs : C.ph s = some .idle) (hmv : Moves A tb g0 (s, m) g (l, es)) (he : e ∈ es)
    (hn : R.Names e x) (hx : P.Trk x) : ¬ Classified A R C P :=
  fun hc ↦ (hc.ev tb g0 s m g l es .idle hs hmv).2.1 e he x hn hx

end ProverAsm.Threads.Inv.Gen
