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

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site}
  {Hb : Nat → BitVec 64 → Prop} {Lo : G → BitVec 64 → Prop}

theorem step_thr {S S' : Sys L M B G} {i : Nat} (h : Step A i S S') : ∃ t, S.thr i = some t := by
  cases h <;> exact ⟨_, by assumption⟩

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
    {es : List B} (hp : C.ph s = some p) (hmv : Moves A tb S.lib (s, m) g' (l, es)) :
    ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, ¬ Hb j x := fun e he x hn j hj hb ↦ by
  obtain ⟨h1, h2, h3, -⟩ := hh.off j hj x hb
  rcases hHC.wr _ _ _ _ _ _ _ _ hp hmv e he x hn with h | h | h | h | h
  · exact h1 h
  · exact h2 _ h
  · exact h3 _ h
  · exact hh.lib j hj x hb h
  · exact hh.lib j hj x hb (hHC.lo _ _ _ _ _ _ _ _ hp hmv x h)

/-- **A claim's step names no byte another thread holds** (`HStep`: a byte the claimer newly holds or gives back is
its own or the library's). -/
theorem HeldOk.claim_names {i : Nat} (hi : i < P.T) {tb : BitVec 64} {s : L} {g' : G} {es : List B}
    {H' : BitVec 64 → Prop} (hhs : HStep A R C P Lo tb s S.lib g' es (Hb i) H') :
    ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, j ≠ i → ¬ Hb j x := fun e he x hn j hj hji ↦ by
  obtain ⟨h1, h2, -, h4, -⟩ := hhs
  refine hh.not_other hi hj hji ?_
  rcases h1 e he x hn with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨tb, h⟩)
  · exact .inr (.inr (.inr (.inl h)))
  · exact (h2 x h).elim (fun h ↦ .inr (.inr (.inr (.inl h)))) fun h ↦ .inr (.inr (.inr (.inr h.1)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact (h4 x h).elim (fun h ↦ .inr (.inr (.inr (.inr h)))) fun h ↦ .inr (.inr (.inr (.inl h)))

/-- **A flush keeps the held bytes**, and every thread's view of those it holds. -/
theorem held_flush (hL : Laws A R) {S' : Sys L M B G} {i : Nat} (hi : i < P.T) (hf : Flush A i S S') :
    HeldOk A R C P Hb Lo S' ∧ ∀ k < P.T, Agree R (Hb k) (S'.view A k) (S.view A k) := by
  obtain ⟨hthr, hlib, hbj, -⟩ := flush_shape hf
  have hsub := flush_sub hf
  have hgs : ∀ j, ∀ g' ∈ S'.buf j, ∃ g ∈ S.buf j, g'.Sublist g := fun j g' hg' ↦ by
    by_cases hji : j = i
    · subst hji; exact (flush_flat hL hf (hh.td j hi)).1 g' hg'
    · rw [hbj j hji] at hg'; exact ⟨g', hg', List.Sublist.refl _⟩
  refine ⟨⟨hh.apart, hh.off, fun j hj x hx ↦ by rw [hlib]; exact hh.lib j hj x hx,
    fun j hj e he x hn k hk hkj ↦ hh.buf j hj e (hsub j e he) x hn k hk hkj, fun j hj g' hg' ↦ ?_, fun j hj t ht ↦ by rw [hthr] at ht; exact hh.run j hj t ht⟩, fun k hk x hx ↦ ?_⟩
  · obtain ⟨g, hg, hs⟩ := hgs j g' hg'
    rw [hlib]; exact (hh.td j hj g hg).sublist hs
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
/-- **A step keeps "a thread that is not running is at a futex wait"**: a thread that sleeps does so at its wait, a
woken one or one the wake finds off the queue was asleep, a spurious wake is a sleeper's, the others run. -/
theorem run_step {S' : Sys L M B G} {i : Nat} (hex : ∀ j < P.T, ∃ t, S.thr j = some t)
    (hrun : ∀ j < P.T, ∀ t, S.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none) (h : Step A i S S') :
    ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none := by
  intro j hj t' ht' hm
  cases h with
  | exec hti hr =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd hr hm
    · simp only [Sys.set, hji, ↓reduceIte] at ht'; exact hrun j hj t' ht' hm
  | execD hti hr =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd hr hm
    · simp only [Sys.set, hji, ↓reduceIte] at ht'; exact hrun j hj t' ht' hm
  | sleep hti _ _ hw =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; rw [hw]; simp
    · simp only [Sys.set, hji, ↓reduceIte] at ht'; exact hrun j hj t' ht' hm
  | spurious hti ha =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'
      have h := hrun j hj _ hti (by rw [ha]; simp)
      exact h
    · simp only [Sys.set, hji, ↓reduceIte] at ht'; exact hrun j hj t' ht' hm
  | resume hti =>
    by_cases hji : j = i
    · subst hji; simp only [Sys.set, ↓reduceIte, Option.some.injEq] at ht'; subst ht'; exact absurd rfl hm
    · simp only [Sys.set, hji, ↓reduceIte] at ht'; exact hrun j hj t' ht' hm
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
      · simp only [hji, hjk, ↓reduceIte] at ht'; exact hrun j hj t' ht' hm

/-- **A move of a thread at a phase keeps the held bytes**, as they were: it names none (`HeldCls.wr`: a tracked, a
private, a free worker's or a library's byte), the library takes back nothing (`HeldCls.lo`), and its new group names
no byte of the library (`HeldCls.held`), so its groups keep `HeldOk.td`. -/
theorem held_phase (hHC : HeldCls A R C P Lo) {S' : Sys L M B G} {i : Nat} (hi : i < P.T) {tb : BitVec 64} {s : L}
    {p : Ph} {m : M} {l : L} {es : List B} (hp : C.ph s = some p) (hmv : Moves A tb S.lib (s, m) S'.lib (l, es))
    (hsd : SD A S S' i s S'.lib es)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none) :
    HeldOk A R C P Hb Lo S' ∧ ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, ¬ Hb j x := by
  have hlo := hHC.lo _ _ _ _ _ _ _ _ hp hmv
  have hnm := hh.phase_names hHC hp hmv
  have hhd := hHC.held _ _ _ _ _ _ _ _ hp hmv
  obtain ⟨hbe, hbg⟩ := sd_buf hsd
  refine ⟨⟨hh.apart, hh.off, fun j hj x hb hx ↦ hh.lib j hj x hb (hlo x hx), fun j hj e he x hn k hk hkj ↦ ?_,
    fun j hj g' hg' ↦ ?_, hrun⟩, hnm⟩
  · by_cases hji : j = i
    · subst hji
      rcases hbe e he with he | he
      · exact hh.buf j hj e he x hn k hk hkj
      · exact hnm e (held_mem he) x hn k hk
    · rw [hsd.1 j hji] at he; exact hh.buf j hj e he x hn k hk hkj
  · have hold : g' ∈ S.buf j → TD R (fun x ↦ Hb j x ∨ Lo S'.lib x) g' := fun hg ↦
      td_mono (hh.td j hj g' hg) fun _ _ x _ hx ↦ hx.imp id (hlo x)
    by_cases hji : j = i
    · subst hji
      rcases hbg g' hg' with hg | rfl
      · exact hold hg
      · exact td_off fun e he x hn hx ↦ hx.elim (hnm e (held_mem he) x hn j hj) (hhd e he x hn)
    · rw [hsd.1 j hji] at hg'; exact hold hg'

/-- **A claim's step keeps the held bytes**, the claimer holding `H'` after it (`HStep`): a byte it newly holds was
the library's, so no other thread held it, and no other buffer holds an entry on it (`Step.exec`'s `gives`); a byte
the library takes back was the claimer's, so no other buffer names it. The step names no byte another thread
holds. -/
theorem held_claim {S' : Sys L M B G} {i : Nat} (hi : i < P.T) {tb : BitVec 64} {s : L} {es : List B}
    {H' : BitVec 64 → Prop} (hsd : SD A S S' i s S'.lib es)
    (hhs : HStep A R C P Lo tb s S.lib S'.lib es (Hb i) H')
    (hgv : ¬ A.direct s → A.wake s = none → ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ A.gives S.lib S'.lib e)
    (hrun : ∀ j < P.T, ∀ t, S'.thr j = some t → t.mode ≠ .run → A.wait t.st ≠ none) :
    HeldOk A R C P (upd Hb i H') Lo S' ∧ ∀ e ∈ es, ∀ x, R.Names e x → ∀ j < P.T, j ≠ i → ¬ Hb j x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hhs
  have hnew : ∀ x, H' x → Hb i x ∨ Lo S.lib x := fun x hx ↦ (h2 x hx).imp id fun h ↦ h.1
  have hoth : ∀ j < P.T, j ≠ i → ∀ x, (P.Trk x ∨ C.pv tb x ∨ Hb i x ∨ H' x ∨ Lo S.lib x ∨ Lo S'.lib x) →
      ¬ Hb j x := fun j hj hji x hx ↦ by
    refine hh.not_other hi hj hji ?_
    rcases hx with h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨tb, h⟩)
    · exact .inr (.inr (.inr (.inl h)))
    · exact (hnew x h).elim (fun h ↦ .inr (.inr (.inr (.inl h)))) fun h ↦ .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact (h4 x h).elim (fun h ↦ .inr (.inr (.inr (.inr h)))) fun h ↦ .inr (.inr (.inr (.inl h)))
  have hnm := hh.claim_names hi ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨hbe, hbg⟩ := sd_buf hsd
  have hu : ∀ j, j ≠ i → upd Hb i H' j = Hb j := fun j hj ↦ upd_ne Hb H' hj
  refine ⟨⟨fun a b ha hb hab x hx hy ↦ ?_, fun j hj x hx ↦ ?_, fun j hj x hx hl ↦ ?_,
    fun j hj e he x hn k hk hkj hx ↦ ?_, fun j hj g' hg' ↦ ?_, hrun⟩, hnm⟩
  · by_cases hai : a = i
    · subst hai; rw [upd_same] at hx; rw [hu b (Ne.symm hab)] at hy
      exact hoth b hb (Ne.symm hab) x (.inr (.inr (.inr (.inl hx)))) hy
    · rw [hu a hai] at hx
      by_cases hbi : b = i
      · subst hbi; rw [upd_same] at hy; exact hoth a ha hai x (.inr (.inr (.inr (.inl hy)))) hx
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
        rcases h2 x hx with h | ⟨-, hd, hw, hg⟩
        · exact hh.buf j hj e he x hn k hk hkj h
        · exact hgv hd hw j hji e he (hg e hn)
      · rw [hu k hki] at hx; exact hh.buf j hj e he x hn k hk hkj hx
  · by_cases hji : j = i
    · subst hji
      rw [upd_same]
      rcases hbg g' hg' with hg | rfl
      · refine td_mono (hh.td j hj g' hg) fun _ _ x _ hx ↦ ?_
        rcases hx with hx | hx
        · exact (hnew x hx)
        · exact (h4 x hx).symm
      · exact td_mono h7 fun e he x hn hx ↦ hx.resolve_right (h5 e he x hn)
    · rw [hu j hji]
      rw [hsd.1 j hji] at hg'
      refine td_mono (hh.td j hj g' hg') fun e he x hn hx ↦ hx.imp id fun hl ↦ ?_
      exact (h4 x hl).resolve_right fun h ↦
        hh.buf j hj e (List.mem_flatten.mpr ⟨g', hg', he⟩) x hn i hi (Ne.symm hji) h

end

end ProverAsm.Threads.Inv.Gen
