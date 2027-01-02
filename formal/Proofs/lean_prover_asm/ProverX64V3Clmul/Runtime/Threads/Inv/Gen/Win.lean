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
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}
  {St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop}

/-! ## Before `out` -/

/-- `ReachPre` with fewer stops is `ReachPre` with more. -/
theorem reachPre_mono {Stp Stp' : L → Prop} (hs : ∀ l, Stp' l → Stp l) {S0 S : Sys L M B G}
    (h : ReachPre A Stp S0 S) : ReachPre A Stp' S0 S := by
  induction h with
  | refl => exact .refl _
  | tail i _ hns hs' ih => exact .tail i ih (fun j t ht h' ↦ hns j t ht (hs _ h')) hs'
  | flush i _ hns hf ih => exact .flush i ih (fun j t ht h' ↦ hns j t ht (hs _ h')) hf

/-- **The invariant at every state reached before a stop or thread 0's arrival at `out`.** -/
theorem inv_reachPre (hL : Laws A R) (hC : Claims A R C P V Prog Post Lc Lo) (hok : P.Ok) (hcls : Classified A R C P Lc Lw)
    (hHC : HeldCls A R C P Lo) (hSt : Starts A R C P V Prog Post Lo St Lc) {Stp : L → Prop} {S0 S : Sys L M B G}
    (h0 : Inv A R C P V Prog Post Lo St S0) (hl0 : Lc S0.lib)
    (h : ReachPre A (fun l ↦ Stp l ∨ C.ph l = some .out) S0 S) : Inv A R C P V Prog Post Lo St S ∧ Lc S.lib := by
  induction h with
  | refl => exact ⟨h0, hl0⟩
  | tail i _ hns hs ih =>
    exact ⟨inv_move hL hC hok hcls hHC hSt ih.1 ih.2 (.inr ⟨hs, fun t ht ho ↦ hns i t ht (.inr ho)⟩),
      lc_move hL hC hcls hSt ih.1 ih.2 (.inl hs)⟩
  | flush i _ _ hf ih =>
    exact ⟨inv_move hL hC hok hcls hHC hSt ih.1 ih.2 (.inl hf), lc_move hL hC hcls hSt ih.1 ih.2 (.inr hf)⟩

/-! ## After `out` -/

/-- **The workers' private bytes** (`Priv` of the workers alone, as after `out`): the workers' pointers distinct, no
worker's buffer on another worker's private byte, no group of one two entries on one private byte of its own, and
each worker's view agreeing with its state's copy on its private bytes (`Cls.sm`); the read-only bytes a free worker
reads (`Cls.roF`) hold their values in memory and no thread's buffer names one (`ro`). -/
structure PrivW (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (S : Sys L M B G) : Prop where
  dtb : ∀ i j, 1 ≤ i → i < P.T → 1 ≤ j → j < P.T → i ≠ j → tbOf S i ≠ tbOf S j
  buf : ∀ i, 1 ≤ i → i < P.T → ∀ e ∈ (S.buf i).flatten, ∀ x, R.Names e x → ∀ j, 1 ≤ j → j < P.T → j ≠ i →
    ¬ C.pv (tbOf S j) x
  td : ∀ i, 1 ≤ i → i < P.T → ∀ g ∈ S.buf i, TD R (C.pv (tbOf S i)) g
  sm : ∀ i, 1 ≤ i → i < P.T → ∀ t, S.thr i = some t → SmAg R C t.tb (S.view A i) t.st
  ro : ∀ x, C.roF x → R.byte S.mem x = C.rv x ∧ ∀ j < P.T, ∀ e ∈ (S.buf j).flatten, ¬ R.Names e x

theorem Priv.privW {A : Arch L M B G} {S : Sys L M B G} {Hb : Nat → BitVec 64 → Prop} {Lo : G → BitVec 64 → Prop}
    (hcls : Classified A R C P Lc Lw) (h : Priv A R C P S) (hh : HeldOk A R C P Hb Lo S) : PrivW A R C P S :=
  ⟨fun i j _ hi _ hj hij ↦ h.dtb i j hi hj hij, fun i _ hi e he x hn j _ hj hji ↦ h.buf i hi e he x hn j hj hji,
    fun i _ hi ↦ h.td i hi, fun i _ hi ↦ h.sm i hi, fun x hx ↦
      ⟨(hh.ro x (hcls.ro.1 x hx)).2, fun j hj e he ↦ (hh.ro x (hcls.ro.1 x hx)).1.2.2 j hj e he⟩⟩

/-- **A worker's view has the values of the read-only bytes of its phase**, a free one (`PrivW.ro`). -/
theorem PrivW.ro_view {A : Arch L M B G} {S : Sys L M B G} (hL : Laws A R) (h : PrivW A R C P S) {j : Nat}
    (hj : j < P.T) {p : Ph} (hp : p.free) : RoAg R C (C.roOf p) (S.view A j) := fun x hx ↦ by
  simp only [Cls.roOf, hp, ↓reduceIte] at hx
  rw [byte_sview hL, lv_off fun e he ↦ (h.ro x hx).2 j hj e he]; exact (h.ro x hx).1

/-- **A move of a free worker names no read-only byte a free worker reads**: an entry that does not land at once names
its own bytes or the entry word (`ownE`), one that does names no read-only byte (`nowRo`). -/
theorem free_noRo (hcls : Classified A R C P Lc Lw) {tb : BitVec 64} {g g' : G} {s : L} {m : M} {l : L} {es : List B}
    {p : Ph} (hp : C.ph s = some p) (hsm : SmAg R C tb m s) (hro : RoAg R C (C.roOf p) m) (hf : p.free)
    (hmv : Moves A tb g (s, m) g' (l, es)) (hlw : Lw g') : ∀ e ∈ es, ∀ x, C.roF x → ¬ R.Names e x :=
    fun e he x hx hn ↦ by
  have hx' := hcls.ro.1 x hx
  cases hnow : A.now s g' e
  · have hh : e ∈ A.held s g' es := List.mem_filter.mpr ⟨he, by simp [hnow]⟩
    rcases hcls.ownE _ _ _ _ _ _ _ _ hp hsm hro hf hmv e hh x hn with h | h
    · exact (hcls.ro.2 x hx').2.2.1 tb h
    · exact (hcls.ro.2 x hx').1 (Site.trk_ent h)
  · exact hcls.nowRo s g' e x hlw (by rw [hp]; simp) hnow hn hx

/-- **The pool's legal state at `S`, at the phases `ps` and states `ls`**: the workers there; those not in their
start at their phases, those in it with the start predicate `St`; `Legal`; their private bytes `PrivW`. -/
def PoolW (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop)
    (S : Sys L M B G) (ps : Nat → Ph) (ls : Nat → L) : Prop :=
  (∀ j, 1 ≤ j → j < P.T → (S.thr j).map Thr.st = some (ls j) ∧ (ps j ≠ .start → C.ph (ls j) = some (ps j)) ∧
    (ps j = .start → ∃ H, St j H S)) ∧ Legal R C P S ps ls ∧ PrivW A R C P S

/-- **The pool's legal state at `S`** (`PoolW` at some phases and states). -/
def PoolOk (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop)
    (S : Sys L M B G) : Prop :=
  ∃ (ps : Nat → Ph) (ls : Nat → L), PoolW A R C P St S ps ls

/-- **The start predicate's one-step facts after `out`, from the pool's legal state** (`Starts` there): a worker's
move in its start is `StMvW`; another thread's move, the worker's own move that changes only modes, and any flush keep
the predicate; a worker in its start spawns nothing. -/
structure StartsW (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (St : Nat → (Nat → BitVec 64 → Prop) → Sys L M B G → Prop) : Prop where
  mv : ∀ S S' ps ls i t g l es H, PoolW A R C P St S ps ls → 1 ≤ i → i < P.T → St i H S → S.thr i = some t →
    Step A i S S' → SD A S S' i t.st g es → Moves A t.tb S.lib (t.st, S.view A i) g (l, es) →
    (S'.thr i).map Thr.st = some l → StMvW A R C P St H t.tb S S' i t.st g l es
  keep : ∀ S S' ps ls i j H, PoolW A R C P St S ps ls → 1 ≤ j → j < P.T → St j H S →
    (Step A i S S' ∧ (i ≠ j ∨ (S'.thr j).map Thr.st = (S.thr j).map Thr.st ∧ S'.mem = S.mem ∧ S'.buf = S.buf ∧
      S'.lib = S.lib) ∨ Flush A i S S') → St j H S'
  sp : ∀ S ps ls i t, PoolW A R C P St S ps ls → 1 ≤ i → i < P.T → ps i = .start → S.thr i = some t →
    ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o

/-- **At thread 0's arrival at `out`, the pool is legal**, the workers in their start with the start predicate. -/
theorem inv_poolOk (hC : Claims A R C P V Prog Post Lc Lo) (hL : Laws A R) (hcls : Classified A R C P Lc Lw)
    {S : Sys L M B G}
    (hI : Inv A R C P V Prog Post Lo St S) {t : Thr L} (ht : S.thr 0 = some t) (ho : C.ph t.st = some .out) :
    PoolOk A R C P St S := by
  have hpr : Priv A R C P S := by obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, hpr, -⟩ := hI; exact hpr
  have hh : ∃ Hb, HeldOk A R C P Hb Lo S := by
    obtain ⟨Hb, _, _, _, _, _, -, -, -, -, -, -, -, hh, -⟩ := hI; exact ⟨Hb, hh⟩
  obtain ⟨Hb, hh⟩ := hh
  obtain ⟨ls, ps, hthr, hph, hst, -, hlg, -⟩ := inv_out hC hL hI ht ho
  exact ⟨ps, ls, fun j _ hj ↦ ⟨by rw [hthr j]; simp [hj], fun hs ↦ (hph j hj hs).1, hst j hj⟩, hlg,
    hpr.privW hcls hh⟩

/-- **Another thread's move keeps the workers' private bytes** when it leaves each worker's state, pointer and buffer,
and memory at each worker's private bytes. -/
theorem privW_other (hL : Laws A R) {S S' : Sys L M B G} (hpw : PrivW A R C P S)
    (hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t)
    (hoth : ∀ j, 1 ≤ j → j < P.T → ∀ t, S.thr j = some t →
      (∃ t', S'.thr j = some t' ∧ t'.st = t.st ∧ t'.tb = t.tb) ∧ S'.buf j = S.buf j)
    (hm : ∀ j, 1 ≤ j → j < P.T → Agree R (C.pv (tbOf S j)) S'.mem S.mem)
    (hro : ∀ x, C.roF x → R.byte S'.mem x = R.byte S.mem x ∧
      ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, R.Names e x → e ∈ (S.buf j).flatten) : PrivW A R C P S' := by
  have hT : ∀ j, 1 ≤ j → j < P.T → tbOf S' j = tbOf S j ∧ S'.buf j = S.buf j := fun j h1 hj ↦ by
    obtain ⟨t, ht⟩ := hex j h1 hj
    obtain ⟨⟨t', ht', -, htb⟩, hb⟩ := hoth j h1 hj t ht
    exact ⟨by rw [tbOf_some ht', tbOf_some ht, htb], hb⟩
  refine ⟨fun a b h1 ha h2 hb hab ↦ by rw [(hT a h1 ha).1, (hT b h2 hb).1]; exact hpw.dtb a b h1 ha h2 hb hab,
    fun a h1 ha e he x hn j h2 hj hja ↦ by
      rw [(hT j h2 hj).1]; rw [(hT a h1 ha).2] at he; exact hpw.buf a h1 ha e he x hn j h2 hj hja,
    fun a h1 ha g hg ↦ by rw [(hT a h1 ha).1]; rw [(hT a h1 ha).2] at hg; exact hpw.td a h1 ha g hg,
    fun a h1 ha t' ht' ↦ ?_, fun x hx ↦ ⟨(hro x hx).1.trans (hpw.ro x hx).1,
      fun j hj e he hn ↦ (hpw.ro x hx).2 j hj e ((hro x hx).2 j hj e he hn) hn⟩⟩
  obtain ⟨t, ht⟩ := hex a h1 ha
  obtain ⟨⟨t'', ht'', hst, htb⟩, hb⟩ := hoth a h1 ha t ht
  rw [ht'] at ht''
  obtain rfl := Option.some.inj ht''
  rw [hst, htb]
  refine ⟨(hpw.sm a h1 ha t ht).1, fun x hx ↦ ?_⟩
  have hx' : C.pv (tbOf S a) x := by rw [tbOf_some ht]; exact hx
  have hv : R.byte (S'.view A a) x = R.byte (S.view A a) x := by
    rw [byte_sview hL, byte_sview hL, hb, hm a h1 ha x hx']
  rw [hv]; exact (hpw.sm a h1 ha t ht).2 x hx

/-- **A worker's moving step keeps the workers' private bytes** (`priv_sd` for the workers), when it names no other
thread's private byte and no read-only byte a free worker reads, no two entries of it one private byte of its own,
an entry landing at once none of its own, and leaves its state's copy as its view (`SmAg`). -/
theorem privW_mv (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} (h1 : 1 ≤ i)
    (hi : i < P.T) (hpw : PrivW A R C P S) (hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t) {t : Thr L}
    (ht : S.thr i = some t) {g : G} {l : L} {es : List B} (hsd : SD A S S' i t.st g es)
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb)
    (hwr : ∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ t.tb → ¬ C.pv tb' x)
    (hnr : ∀ e ∈ es, ∀ x, C.roF x → ¬ R.Names e x) (htd : TD R (C.pv t.tb) es)
    (hnow : ∀ e ∈ es, A.now t.st g e = true → ∀ x, R.Names e x → ¬ C.pv t.tb x)
    (hsmv : SmAg R C t.tb (A.view (S.view A i) es) l) : PrivW A R C P S' := by
  have hT : ∀ j, 1 ≤ j → j < P.T → tbOf S' j = tbOf S j := fun j h1 hj ↦ let ⟨_, h⟩ := hex j h1 hj; tbOf_eq htb h
  have htS : tbOf S i = t.tb := tbOf_some ht
  have hne : ∀ j, 1 ≤ j → j < P.T → j ≠ i → tbOf S j ≠ t.tb := fun j h2 hj hji ↦ htS ▸ hpw.dtb j i h2 hj h1 hi hji
  refine ⟨fun a b ha1 ha hb1 hb hab ↦ by rw [hT a ha1 ha, hT b hb1 hb]; exact hpw.dtb a b ha1 ha hb1 hb hab,
    fun k hk1 hk e he x hn j hj1 hj hjk ↦ ?_, fun k hk1 hk g' hg' ↦ ?_, fun k hk1 hk t' ht' ↦ ?_,
    fun x hx ↦ ⟨(sd_mem hL hsd fun e he ↦ hnr e he x hx).trans (hpw.ro x hx).1, fun j hj e he hn ↦
      (hpw.ro x hx).2 j hj e (sd_bufx hsd (fun e he ↦ hnr e he x hx) j e he hn) hn⟩⟩
  · rw [hT j hj1 hj]
    by_cases hki : k = i
    · subst hki
      rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
      · rw [(held_flat hb).1] at he
        rcases List.mem_append.mp he with he | he
        · exact hpw.buf k hk1 hk e he x hn j hj1 hj hjk
        · exact hwr e (held_mem he) x hn _ (hne j hj1 hj hjk)
      · rw [hb'] at he; cases he
    · rw [hsd.1 k hki] at he; exact hpw.buf k hk1 hk e he x hn j hj1 hj hjk
  · rw [hT k hk1 hk]
    by_cases hki : k = i
    · subst hki
      rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb'⟩
      · rcases (held_flat hb).2 g' hg' with h | rfl
        · exact hpw.td k hk1 hk g' h
        · exact (htS ▸ htd).sublist List.filter_sublist
      · rw [hb'] at hg'; cases hg'
    · rw [hsd.1 k hki] at hg'; exact hpw.td k hk1 hk g' hg'
  · have htk : t'.tb = tbOf S k := by rw [← hT k hk1 hk, tbOf_some ht']
    rw [htk]
    by_cases hki : k = i
    · subst hki
      rw [ht'] at hli
      simp only [Option.map_some, Option.some.injEq] at hli
      subst hli
      rw [htS]
      refine ⟨hsmv.1, fun x hx ↦ ?_⟩
      rw [sd_viewX hL (fun e he hn hne ↦ hnow e he hn x hne hx) hsd, ← byte_view hL]
      exact hsmv.2 x hx
    · obtain ⟨t0, ht0, hst⟩ := thr_st (hlj k hki).symm ht'
      have hs0 := hpw.sm k hk1 hk t0 ht0
      rw [tbOf_some ht0, ← hst]
      refine ⟨hs0.1, fun x hx ↦ ?_⟩
      rw [sd_other hL (fun e he hn ↦ hwr e he x hn _ (hne k hk1 hk hki) (by rw [tbOf_some ht0]; exact hx)) hsd hki]
      exact hs0.2 x hx

/-- **A worker's moving step at a phase keeps the workers' private bytes** (`privW_mv`, `Classified`). -/
theorem privW_sd (hL : Laws A R) (hcls : Classified A R C P Lc Lw) {S S' : Sys L M B G} {i : Nat} (h1 : 1 ≤ i)
    (hi : i < P.T) (hpw : PrivW A R C P S) (hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t) {t : Thr L}
    (ht : S.thr i = some t) {p : Ph} (hp : C.ph t.st = some p) (hpf : p.free) {g0 g : G} {l : L} {es : List B}
    (hsd : SD A S S' i t.st g es) (hmv : Moves A t.tb g0 (t.st, S.view A i) g (l, es))
    (hli : (S'.thr i).map Thr.st = some l) (hlj : ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st)
    (htb : ∀ j t, S.thr j = some t → ∃ t', S'.thr j = some t' ∧ t'.tb = t.tb) (hlw : Lw g) : PrivW A R C P S' :=
  have hsm := hpw.sm i h1 hi t ht
  have hro := hpw.ro_view hL hi hpf
  privW_mv hL h1 hi hpw hex ht hsd hli hlj htb (hcls.wr _ _ _ _ _ _ _ _ hp hsm hro hmv)
    (free_noRo hcls hp hsm hro hpf hmv hlw) (hcls.td _ _ _ _ _ _ _ _ hp hsm hro hmv)
    (fun e _ hn x hne ↦ hcls.nowPv _ _ e x _ hlw (by rw [hp]; simp) hn hne) (hcls.smAgP hp hsm hro hmv)

/-- **A worker's flush keeps the workers' private bytes** (`priv_flush` for the workers). -/
theorem privW_flush (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T)
    (hpw : PrivW A R C P S) (hf : Flush A i S S') : PrivW A R C P S' := by
  obtain ⟨hthr, -, hbj, -⟩ := flush_shape hf
  have htb : ∀ k, tbOf S' k = tbOf S k := fun k ↦ by simp [tbOf, hthr]
  obtain ⟨hsub, hfl⟩ := flush_flat hL hf (hpw.td i h1 hi)
  have hag : ∀ k, 1 ≤ k → k < P.T → Agree R (C.pv (tbOf S k)) (S'.view A k) (S.view A k) := by
    intro k hk1 hk x hx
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
        rw [hbj k hki, hm, hL.apply, lastV_nn fun hn ↦ hpw.buf i h1 hi e he x hn k hk1 hk hki hx]
  refine ⟨fun a b ha1 ha hb1 hb hab ↦ by rw [htb, htb]; exact hpw.dtb a b ha1 ha hb1 hb hab,
    fun k hk1 hk e' he' x hn j hj1 hj hjk ↦ by
      rw [htb]; exact hpw.buf k hk1 hk e' (flush_sub hf k e' he') x hn j hj1 hj hjk,
    fun k hk1 hk g' hg' ↦ ?_, fun k hk1 hk t' ht' ↦ ?_, fun x hx ↦ ⟨?_, fun j hj e he hn ↦
      (hpw.ro x hx).2 j hj e (flush_sub hf j e he) hn⟩⟩
  rotate_left 2
  · rcases hfl with hc | ⟨Pe, e, Qe, hb, -, hm, -⟩
    · rw [hc.2.1]; exact (hpw.ro x hx).1
    · have he : e ∈ (S.buf i).flatten := by rw [hb]; simp
      rw [hm, hL.apply, lastV_nn fun hn ↦ (hpw.ro x hx).2 i hi e he hn]; exact (hpw.ro x hx).1
  · rw [htb]
    by_cases hki : k = i
    · subst hki; obtain ⟨g, hg, hs⟩ := hsub g' hg'; exact td_sub (hpw.td k hk1 hk g hg) hs
    · rw [hbj k hki] at hg'; exact hpw.td k hk1 hk g' hg'
  · rw [hthr] at ht'
    refine ⟨(hpw.sm k hk1 hk t' ht').1, fun x hx ↦ ?_⟩
    rw [hag k hk1 hk x (by rw [tbOf_some ht']; exact hx)]
    exact (hpw.sm k hk1 hk t' ht').2 x hx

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
    exact ⟨t', ht', fun hs e hb ↦ by rw [he]; exact ho hs e (hbuf i h1 hi e hb)⟩
  closed := by rw [W_congr fun x hx ↦ hm x (.inr hx)]; exact hlg.closed

/-- **A move keeps the pool's legal state**: a worker's (a flush lands an entry off the tracked bytes; a step is
classified, or the start predicate's: `StartsW`), or another thread's that leaves the generation and the entry word in
memory (`hq`), the workers' private bytes (`hqv`), and the read-only bytes a free worker reads in memory and off its
buffer (`hqr`: on x86 the array's pointer and length, a named hypothesis on BETWEEN's ledger until `IdleBytes` holds
them). -/
theorem pool_move (hL : Laws A R) (hcls : Classified A R C P Lc Lw) (hSW : StartsW A R C P St) {S S' : Sys L M B G}
    {i : Nat} (hp : PoolOk A R C P St S) (h : Step A i S S' ∨ Flush A i S S') (hlw : Lw S'.lib)
    (hq : (i = 0 ∨ P.T ≤ i) → Agree R (fun x ↦ In8 P.gen x ∨ In8 P.ent x) S'.mem S.mem)
    (hqv : (i = 0 ∨ P.T ≤ i) → ∀ j, 1 ≤ j → j < P.T → Agree R (C.pv (tbOf S j)) S'.mem S.mem)
    (hqr : (i = 0 ∨ P.T ≤ i) → ∀ x, C.roF x → R.byte S'.mem x = R.byte S.mem x ∧
      ∀ j < P.T, ∀ e ∈ (S'.buf j).flatten, R.Names e x → e ∈ (S.buf j).flatten) :
    PoolOk A R C P St S' := by
  obtain ⟨ps, ls, hpw0⟩ := hp
  obtain ⟨hth, hlg, hpw⟩ := id hpw0
  have hex' : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t := fun j h1 hj ↦ thr_some (hth j h1 hj).1
  have hex : ∀ j, 1 ≤ j → j < P.T → ∃ t, S.thr j = some t ∧ t.st = ls j := fun j h1 hj ↦ by
    have := (hth j h1 hj).1
    obtain ⟨t, ht⟩ := thr_some this
    rw [ht] at this; exact ⟨t, ht, Option.some.inj this⟩
  -- another worker's start predicate after a move of thread `i`
  have hkeep : (Step A i S S' ∨ Flush A i S S') → ∀ j, 1 ≤ j → j < P.T → j ≠ i → ps j = .start →
      ∃ H, St j H S' := fun h j h1 hj hji hs ↦
    let ⟨H, hH⟩ := (hth j h1 hj).2.2 hs
    ⟨H, hSW.keep S S' ps ls i j H hpw0 h1 hj hH (h.imp (fun hs' ↦ ⟨hs', .inl (Ne.symm hji)⟩) id)⟩
  -- the threads' clause after a move of `i` that lands it at `l` in `p'`
  have hthN : ∀ p' l, (S'.thr i).map Thr.st = some l → (∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) →
      (p' ≠ .start → C.ph l = some p') → (p' = .start → ∃ H, St i H S') → (Step A i S S' ∨ Flush A i S S') →
      ∀ j, 1 ≤ j → j < P.T → (S'.thr j).map Thr.st = some (upd ls i l j) ∧
        (upd ps i p' j ≠ .start → C.ph (upd ls i l j) = some (upd ps i p' j)) ∧
        (upd ps i p' j = .start → ∃ H, St j H S') := fun p' l hli hlj hl hst h j h1 hj ↦ by
    by_cases hji : j = i
    · subst hji; simp only [upd_same]; exact ⟨hli, hl, hst⟩
    · rw [hlj j hji, upd_ne ls l hji, upd_ne ps p' hji]
      exact ⟨(hth j h1 hj).1, (hth j h1 hj).2.1, hkeep h j h1 hj hji⟩
  by_cases hw : i = 0 ∨ P.T ≤ i
  · -- another thread's move: the workers' states and buffers stay
    have hoth : ∀ j, 1 ≤ j → j < P.T → ∀ t, S.thr j = some t →
        (∃ t', S'.thr j = some t' ∧ t'.st = t.st ∧ t'.tb = t.tb) ∧ S'.buf j = S.buf j := fun j h1 hj t ht ↦ by
      have hji : j ≠ i := by omega
      rcases h with hs | hf
      · exact step_other hs hji ht
      · obtain ⟨hthr', -, hbj, -⟩ := flush_shape hf
        exact ⟨⟨t, by rw [hthr']; exact ht, rfl, rfl⟩, hbj j hji⟩
    refine ⟨ps, ls, fun j h1 hj ↦ ⟨?_, (hth j h1 hj).2.1, hkeep h j h1 hj (by omega)⟩,
      legal_same hlg (fun j t h1 hj ht ↦ (hoth j h1 hj t ht).1.imp fun _ h ↦ ⟨h.1, h.2.2⟩)
        (fun j h1 hj e he ↦ let ⟨t, ht, _⟩ := hex j h1 hj; by rwa [(hoth j h1 hj t ht).2] at he) (hq hw),
      privW_other hL hpw hex' hoth (hqv hw) (hqr hw)⟩
    obtain ⟨t, ht, hst⟩ := hex j h1 hj
    obtain ⟨⟨t', ht', hs', -⟩, -⟩ := hoth j h1 hj t ht
    rw [ht', Option.map_some, hs', hst]
  · have h1 : 1 ≤ i := by omega
    have hi : i < P.T := by omega
    obtain ⟨t, ht, hst⟩ := hex i h1 hi
    rcases h with hs | hf
    · have hsp : ∀ d g l m o, ¬ A.spawn t.tb S.lib (t.st, d) g (l, m) o := by
        by_cases hps : ps i = .start
        · exact hSW.sp S ps ls i t hpw0 h1 hi hps ht
        · have hph : C.ph t.st = some (ps i) := by rw [hst]; exact (hth i h1 hi).2.1 hps
          exact fun d g l m o hs' ↦ absurd (hcls.spawn _ _ _ _ _ _ _ _ hs') (by rw [hph]; simp)
      -- a moving step of the worker, from the view it reads
      have hsd_mv : ∀ g l es, SD A S S' i t.st g es → Moves A t.tb S.lib (t.st, S.view A i) g (l, es) →
          (S'.thr i).map Thr.st = some l → (∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) →
          S'.lib = g → PoolOk A R C P St S' := by
        intro g l es hsd hmv hli hlj hlb
        subst hlb
        have hsm := hpw.sm i h1 hi t ht
        by_cases hps : ps i = .start
        · obtain ⟨H, hH⟩ := (hth i h1 hi).2.2 hps
          have M := hSW.mv S S' ps ls i t _ l es H hpw0 h1 hi hH ht hs hsd hmv hli
          obtain ⟨p', hpf, hps', hland⟩ := M.land
          have hvw : wd (R.byte (S.view A i)) P.gen = W R S P.gen :=
            wd_congr fun x hx ↦ view_off hL (hlg.off i h1 hi) x (Site.trk_gen hx)
          obtain ⟨t', ht', htb'⟩ := step_tb hs ht
          obtain ⟨hlg', -, -⟩ := legal_quiet hL hlg hsd (.inl M.off) (fun _ _ ↦ step_tb hs) hpf
            (fun h ↦ hvw ▸ (hland h).2.2.2.1) ⟨t', ht', fun h ↦ by rw [htb']; exact (hland h).2.2.1⟩
          exact ⟨upd ps i p', upd ls i l, hthN p' l hli hlj (fun h ↦ (hland h).1) (fun h ↦ ⟨H, hps' h⟩) (.inl hs), hlg',
            privW_mv hL h1 hi hpw hex' ht hsd hli hlj (fun _ _ ↦ step_tb hs) M.wr
              (fun e he x hx hn ↦ M.ro e he x hn (hcls.ro.1 x hx)) M.td (fun e he hn x hne ↦ M.now e he hn x hne _)
              (hcls.smAg hsm hmv M.th)⟩
        · have hph : C.ph t.st = some (ps i) := by rw [hst]; exact (hth i h1 hi).2.1 hps
          have hro := hpw.ro_view hL hi (hlg.free i h1 hi)
          have hpw' := privW_sd hL hcls h1 hi hpw hex' ht hph (hlg.free i h1 hi) hsd hmv hli hlj
            (fun _ _ ↦ step_tb hs) hlw
          rw [hst] at hsd hmv hph hsm
          obtain ⟨p', hl, hnst, hlg', -⟩ := legal_step hL hcls hlg h1 hi hph ht hsd hmv hsm hro fun _ _ ↦ step_tb hs
          exact ⟨upd ps i p', upd ls i l, hthN p' l hli hlj (fun _ ↦ hl) (fun h ↦ absurd h hnst) (.inl hs), hlg',
            hpw'⟩
      rcases step_shape_lib hs ht with ⟨hm, hb, hthm, hlb⟩ | ⟨g, l, es, hd, hmv, hm, hb, hbj, hli, hlj, hlb, -⟩ |
          ⟨g, l, es, hb0, hmv, hm, hb, hbj, hli, hlj, hlb, -⟩ | ⟨g, l, m, o, hsp'⟩
      · refine ⟨ps, ls, fun j h1 hj ↦ ⟨by rw [hthm]; exact (hth j h1 hj).1, (hth j h1 hj).2.1, fun hs' ↦ ?_⟩,
          legal_same hlg (fun j t h1 hj ht ↦ step_tb hs ht) (fun j _ _ e he ↦ by rwa [hb] at he)
            (fun x _ ↦ by rw [hm]),
          privW_other hL hpw hex' (fun j _ _ t ht ↦ ⟨?_, by rw [hb]⟩) (fun _ _ _ x _ ↦ by rw [hm])
            fun x _ ↦ ⟨by rw [hm], fun j _ e he _ ↦ by rwa [hb] at he⟩⟩
        · by_cases hji : j = i
          · subst hji
            obtain ⟨H, hH⟩ := (hth j h1 hj).2.2 hs'
            exact ⟨H, hSW.keep S S' ps ls j j H hpw0 h1 hj hH (.inl ⟨hs, .inr ⟨hthm j, hm, hb, hlb⟩⟩)⟩
          · exact hkeep (.inl hs) j h1 hj hji hs'
        obtain ⟨t', ht', hs'⟩ := thr_st (hthm j) ht
        exact ⟨t', ht', hs', by obtain ⟨t'', h'', he⟩ := step_tb hs ht; rw [ht'] at h''; cases h''; exact he⟩
      · exact hsd_mv g l es ⟨hbj, .inl ⟨hd, hm, hb⟩⟩ hmv hli hlj hlb
      · have hv : S.view A i = S.mem := by simp [Sys.view, hb0, Arch.view]
        rw [← hv] at hmv
        exact hsd_mv g l es ⟨hbj, .inr ⟨hb0, hm, hb⟩⟩ hmv hli hlj hlb
      · exact absurd hsp' (hsp _ _ _ _ _)
    · -- a worker's flush lands an entry off the tracked bytes
      obtain ⟨hthr', -, -, hc | ⟨b, g1, e, g2, c, hb, -, hm, -⟩⟩ := flush_shape hf
      all_goals refine ⟨ps, ls, fun j h1 hj ↦ ⟨by rw [hthr']; exact (hth j h1 hj).1, (hth j h1 hj).2.1,
          fun hs ↦ let ⟨H, hH⟩ := (hth j h1 hj).2.2 hs; ⟨H, hSW.keep S S' ps ls i j H hpw0 h1 hj hH (.inr hf)⟩⟩,
        legal_same hlg (fun j t _ _ ht ↦ ⟨t, by rw [hthr']; exact ht, rfl⟩) (fun j _ _ ↦ flush_sub hf j) ?_,
        privW_flush hL h1 hi hpw hf⟩
      · obtain ⟨c, -, -, hm⟩ := hc
        exact fun x _ ↦ by rw [hm]
      · have he : e ∈ (S.buf i).flatten := by rw [hb]; simp
        intro x hx
        rw [hm, hL.apply, lastV_nn fun hn ↦ hlg.off i h1 hi e he x hn
          (hx.elim Site.trk_gen Site.trk_ent)]

/-- **Along a run, the pool stays legal** from a moment `n` at which it is, up to `k`, while every move of a thread
that is no worker (thread 0, or a thread the pool does not count) leaves the generation and the entry word in
memory. -/
theorem pool_run (hL : Laws A R) (hcls : Classified A R C P Lc Lw) (hSW : StartsW A R C P St) {r : Run A} {n : Nat}
    (hn : PoolOk A R C P St (r.s n))
    (hq : ∀ j, n ≤ j → (r.who j = 0 ∨ P.T ≤ r.who j) →
      Agree R (fun x ↦ In8 P.gen x ∨ In8 P.ent x) (r.s (j + 1)).mem (r.s j).mem)
    (hqv : ∀ j, n ≤ j → (r.who j = 0 ∨ P.T ≤ r.who j) → ∀ k, 1 ≤ k → k < P.T →
      Agree R (C.pv (tbOf (r.s j) k)) (r.s (j + 1)).mem (r.s j).mem)
    (hqr : ∀ j, n ≤ j → (r.who j = 0 ∨ P.T ≤ r.who j) → ∀ x, C.roF x →
      R.byte (r.s (j + 1)).mem x = R.byte (r.s j).mem x ∧
      ∀ i < P.T, ∀ e ∈ ((r.s (j + 1)).buf i).flatten, R.Names e x → e ∈ ((r.s j).buf i).flatten)
    (hlw : ∀ j, n ≤ j → Lw (r.s (j + 1)).lib) :
    ∀ k, n ≤ k → PoolOk A R C P St (r.s k)
  | k, hk => by
    induction k with
    | zero => rw [show n = 0 by omega] at hn; exact hn
    | succ k ih =>
      by_cases hnk : n = k + 1
      · rw [← hnk]; exact hn
      · have ih := ih (by omega)
        rcases r.next k with hs | hf | ⟨-, -, he⟩
        · exact pool_move hL hcls hSW ih (.inl hs) (hlw k (by omega)) (hq k (by omega)) (hqv k (by omega))
            (hqr k (by omega))
        · exact pool_move hL hcls hSW ih (.inr hf) (hlw k (by omega)) (hq k (by omega)) (hqv k (by omega))
            (hqr k (by omega))
        · rw [he]; exact ih

/-- **Each free worker steps as a free worker does**: at the pool's legal state, a worker running with an empty
buffer steps or stands at a stop, given that of every free phase's state, and of a worker in its start (`hss`). -/
theorem pool_safe {Stp : L → Prop}
    (hfs : ∀ (S : Sys L M B G) i t p, PoolOk A R C P St S → 1 ≤ i → i < P.T → S.thr i = some t → t.mode = .run →
      S.buf i = [] → C.ph t.st = some p → p.free → (∃ S', Step A i S S') ∨ Stp t.st)
    {S : Sys L M B G} (hss : ∀ i t H, St i H S → S.thr i = some t → t.mode = .run → S.buf i = [] →
      (∃ S', Step A i S S') ∨ Stp t.st)
    (hp : PoolOk A R C P St S) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) {t : Thr L}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hb : S.buf i = []) : (∃ S', Step A i S S') ∨ Stp t.st := by
  obtain ⟨ps, ls, hth, hlg, hpw⟩ := hp
  by_cases hps : ps i = .start
  · obtain ⟨H, hH⟩ := (hth i h1 hi).2.2 hps
    exact hss i t H hH ht hr hb
  have h := (hth i h1 hi).1
  rw [ht, Option.map_some, Option.some.injEq] at h
  exact hfs S i t (ps i) ⟨ps, ls, hth, hlg, hpw⟩ h1 hi ht hr hb (by rw [h]; exact (hth i h1 hi).2.1 hps)
    (hlg.free i h1 hi)

/-- **No worker's buffer holds a byte of `Mine`** at the pool's legal state, when no byte a free worker may write
(`Cls.own`) is one and no worker in its start buffers one (`hsb`). -/
theorem pool_keep {Mine : BitVec 64 → Prop} (hap : ∀ tb x, C.own tb x → ¬ Mine x)
    {S : Sys L M B G} (hsb : ∀ i H, 1 ≤ i → St i H S → Off R Mine (S.buf i).flatten)
    (hp : PoolOk A R C P St S) {i : Nat} (h1 : 1 ≤ i) (hi : i < P.T) : Off R Mine (S.buf i).flatten := by
  obtain ⟨ps, _, hth, hlg, -⟩ := hp
  by_cases hps : ps i = .start
  · obtain ⟨H, hH⟩ := (hth i h1 hi).2.2 hps
    exact hsb i H h1 hH
  obtain ⟨t, -, ho⟩ := hlg.own i h1 hi
  exact fun e he x hn ↦ hap t.tb x (ho hps e he x hn)

end ProverAsm.Threads.Inv.Gen
