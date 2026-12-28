module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.IterVals

/-!
# `next` (x86-64): the entry

- `base_apart`: the base regions are apart, but for the two read-only ones.
- `entry_at`: at the call, the machine is at the entry's cut.
- `s_entry`: to the current list's hints (`front`) or, with none, to the lists (`outer`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

@[expose] public section

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : NC) : Nat → BitVec 64 := entryG c.m0 frameSize labs

end

public section

section
variable [Kraken.Labels] {c : NC}

/-- A read-only base region has no byte of the frame or of the objects. -/
theorem ro_byte (he : c.Entry) {j : Nat} {b : BitVec 64} {n : Nat} (hb : (baseList c)[j]? = some (b, n)) (hj : j ∈ baseRo) {i : Nat}
    (hi : i < n) : ¬ c.W (b + BitVec.ofNat 64 i) ∧ ¬ scratchRet c.m0 (c.S + frameSize) (b + BitVec.ofNat 64 i) := by
  simp only [baseRo, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · cases hb
    have := (he.poolsR (poolAddr, 16) (by simp [HashTable.poolRegions, nextPools])).2 _ (inRange_base_add hi)
    exact ⟨fun h ↦ (he.fn.sep _ h).1 this, (he.fn.own _ (.inl this)).2⟩
  · cases hb
    refine ⟨fun h ↦ (he.fn.sep _ h).2 "bcmp" (by simp [runtimeSyms]) i hi ?_,
      (he.fn.got "bcmp" (by simp [runtimeSyms]) (by decide)).2.2 _ (inRange_base_add hi)⟩
    unfold InRange
    rw [BitVec.sub_self]
    decide

/-- **The base regions are apart**, but for the two read-only ones. -/
theorem base_apart (he : c.Entry) {j j' : Nat} {b b' : BitVec 64} {n n' : Nat} (hb : (baseList c)[j]? = some (b, n))
    (hb' : (baseList c)[j']? = some (b', n')) (hne : j ≠ j') (hro : j ∉ baseRo ∨ j' ∉ baseRo) : Apart b n b' n' := by
  obtain ⟨-, hn⟩ := base_clean he j b n hb
  obtain ⟨-, hn'⟩ := base_clean he j' b' n' hb'
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨i', hi', e⟩ := addr_of_range h3 h4
  by_cases h5 : j ∈ baseRo
  · obtain ⟨h6, h7⟩ := ro_byte he hb h5 hi
    exact ((NC.ok he).wr j' b' n' hb' (hro.resolve_left fun h ↦ h h5) i' hi').elim (fun h ↦ h6 (e ▸ h)) fun h ↦ h7 (e ▸ h)
  by_cases h5' : j' ∈ baseRo
  · obtain ⟨h6, h7⟩ := ro_byte he hb' h5' hi'
    exact ((NC.ok he).wr j b n hb h5 i hi).elim (fun h ↦ h6 (e ▸ h)) fun h ↦ h7 (e ▸ h)
  -- the frame and the objects
  have hfr : ∀ {j b n i}, (baseList c)[j]? = some (b, n) → j ∉ baseRo → 0 < j → i < n →
      c.W (b + BitVec.ofNat 64 i) := fun {j b n i} hb hr h0 hi ↦ by
    have ob : ∀ b' ∈ nextObjs c.it c.a, i < b'.2 → c.W (b'.1 + BitVec.ofNat 64 i) := fun b' hb' hi' ↦
      he.wr b' hb' _ (inRange_base_add hi')
    match j, hb with
    | 0, _ => exact absurd h0 (by decide)
    | 1, hb => cases hb; exact ob (c.it, 72) (by simp [nextObjs]) hi
    | 2, _ => exact absurd (by simp [baseRo]) hr
    | 3, _ => exact absurd (by simp [baseRo]) hr
    | 4, hb => cases hb; exact ob (c.a.map, 32) (by simp [nextObjs]) hi
    | 5, hb => cases hb; exact ob (c.a.names, 24) (by simp [nextObjs]) hi
    | 6, hb => cases hb; exact ob (c.a.pr, 1) (by simp [nextObjs]) hi
    | _ + 7, hb => simp [baseList] at hb
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · cases hb
    exact (he.fn.own _ (.inr (hfr hb' h5' (Nat.pos_of_ne_zero (Ne.symm hne)) hi'))).2 (e ▸ frame_scr (x := c.x) he.fn hi)
  rcases Nat.eq_zero_or_pos j' with rfl | h0'
  · cases hb'
    exact (he.fn.own _ (.inr (hfr hb h5 h0 hi))).2 (e ▸ frame_scr (x := c.x) he.fn hi')
  -- two objects
  have hob : ∀ {j b n}, (baseList c)[j]? = some (b, n) → j ∉ baseRo → 0 < j →
      ∃ l, (nextObjs c.it c.a)[l]? = some (b, n) ∧ (j = 1 ∧ l = 0 ∨ j = l + 3 ∧ 0 < l) := fun {j b n} hb hr h0 ↦ by
    match j, hb with
    | 0, _ => exact absurd h0 (by decide)
    | 1, hb => cases hb; exact ⟨0, rfl, .inl ⟨rfl, rfl⟩⟩
    | 2, _ => exact absurd (by simp [baseRo]) hr
    | 3, _ => exact absurd (by simp [baseRo]) hr
    | 4, hb => cases hb; exact ⟨1, rfl, .inr ⟨rfl, by decide⟩⟩
    | 5, hb => cases hb; exact ⟨2, rfl, .inr ⟨rfl, by decide⟩⟩
    | 6, hb => cases hb; exact ⟨3, rfl, .inr ⟨rfl, by decide⟩⟩
    | _ + 7, hb => simp [baseList] at hb
  obtain ⟨l, hl, e1⟩ := hob hb h5 h0
  obtain ⟨l', hl', e2⟩ := hob hb' h5' h0'
  obtain ⟨hl1, hl2⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨hl1', hl2'⟩ := List.getElem?_eq_some_iff.mp hl'
  have hpw := List.pairwise_iff_getElem.mp he.objs.2
  rcases Nat.lt_or_gt_of_ne (show l ≠ l' by omega) with h | h
  · have := hpw l l' hl1 hl1' h
    rw [hl2, hl2'] at this
    exact hap this
  · have := hpw l' l hl1' hl1 h
    rw [hl2, hl2'] at this
    exact hap (Or.symm this)

theorem entry_regions (c : NC) : entry.regions (gE c) =
    [(c.base, frameSize + 8), (c.it, 72), (poolAddr, 16), (gotAddr "bcmp", 8)] := rfl

theorem entry_base {r : Nat} {b : BitVec 64} {n : Nat} (hr : (entry.regions (gE c))[r]? = some (b, n)) :
    (baseList c)[r]? = some (b, n) := by
  rw [entry_regions] at hr
  match r, hr with
  | 0, hr => exact hr
  | 1, hr => exact hr
  | 2, hr => exact hr
  | 3, hr => exact hr
  | _ + 4, hr => simp at hr

/-- The pool's bytes: eight `0`, eight `0xff`. -/
theorem pool_bytes (he : c.Entry) : ∀ i < 16, c.m0.dmem.get? (poolAddr + BitVec.ofNat 64 i) = some (if i < 8 then 0 else 0xff) :=
  fun i hi ↦ by
  rw [(he.pools _ (List.mem_cons_self ..)).1 i (by simpa using hi)]
  congr 1
  have h : ∀ i < 16, ∀ h : i < (List.replicate 8 (0 : UInt8) ++ List.replicate 8 0xff).length,
      (List.replicate 8 (0 : UInt8) ++ List.replicate 8 0xff)[i] = if i < 8 then 0 else 0xff := by decide
  exact h i hi _

omit [Kraken.Labels] in
theorem byteOf_zero (i : Nat) : Sym.byteOf (BitVec.ofNat 64 0) i = 0 := by simp [Sym.byteOf]

omit [Kraken.Labels] in
theorem byteOf_ones : ∀ i < 8, Sym.byteOf (BitVec.ofNat 64 18446744073709551615) i = 0xff := by decide

end

section
variable [Host] {k : Nat} {c : NC}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : c.Entry) : c.x.At k c.blocks entry (fact c c.blocks 0) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hit := he.it
  let E := entry.envAt k (gE c) c.m0
  have b1 : E.base 1 = c.it := by rw [Env.base, show E.regions = _ from entry_regions c]; rfl
  have b2 : E.base 2 = poolAddr := by rw [Env.base, show E.regions = _ from entry_regions c]; rfl
  have b3 : E.base 3 = gotAddr "bcmp" := by rw [Env.base, show E.regions = _ from entry_regions c]; rfl
  have hcl : ∀ {r b n}, (entry.regions (gE c))[r]? = some (b, n) → c.x.Clean b n ∧ 0 < n := fun h ↦ base_clean he _ _ _ (entry_base h)
  refine ⟨(At2.entry2b (bd := baseBounds) ⟨fun r b n hr ↦ (hcl hr).1.1, fun r b n hr ↦ (hcl hr).1.2.1,
      fun r r' b b' n n' hro hne hr hr' ↦ base_apart he (entry_base hr) (entry_base hr') hne (.inl hro)⟩
    (fun w hw i hi ↦ ?_) (fun r b n hr i hi ho ↦ ho.elim ((hcl hr).1.2.2 i hi).2 fun h ↦ h ((hcl hr).1.2.2 i hi).1)
    (align_ok he rfl rfl) ⟨rfl, rfl⟩).toRel, fun r b n hr i hi ↦ ?_⟩
  · change c.m0.dmem.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval E) i)
    simp only [labWords, iterWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hmapIt : ∀ j < 72, (c.m0.dmem.get? (c.it + BitVec.ofNat 64 j)).isSome := hit.1
    have ld : ∀ off, off + i < 72 → i < 8 → c.m0.dmem.get? (E.base 1 + BitVec.ofNat 64 (off + i)) =
        some (Sym.byteOf (E.load 1 off 8) i) := fun off ho hi8 ↦ by
      rw [Sym.byteOf_load hi8 (Nat.le_refl 8), b1]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmapIt (off + i) ho)
      show c.m0.dmem.get? _ = some ((c.m0.dmem.get? _).getD 0)
      rw [hx]; rfl
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only at hi ⊢
      rw [b2, pool_bytes he (0 + i) (by omega)]
      simp only [show 0 + i < 8 from by omega, ↓reduceIte]
      exact congrArg some (byteOf_zero i).symm
    · simp only at hi ⊢
      rw [b2, pool_bytes he (8 + i) (by omega)]
      simp only [show ¬ (8 + i < 8) from by omega, ↓reduceIte]
      exact congrArg some (byteOf_ones i hi).symm
    · simp only at hi ⊢
      rw [b3, Nat.zero_add]
      exact bytes_of_wordAt (he.fn.got "bcmp" (by simp [runtimeSyms]) (by decide)).1 i hi
    · simp only at hi ⊢
      rw [b1]
      have := bytes_of_wordAt (x := 0#64) (by simpa using hit.2.2.2.2.2.2.2.2.2) i hi
      rw [addr_add] at this
      exact this
    all_goals
      simp only at hi ⊢
      exact ld _ (by omega) hi
  · have hb := entry_base hr
    refine ⟨((hcl hr).1.2.2 i hi).1.nil, fun hro ↦ ?_⟩
    exact ((NC.ok he).wr r b n hb hro i hi).imp_right .inl

omit [Host] in
theorem w_pos : 0 < W ∧ T * 10 < W ∧ 0 < T ∧ 2 ^ 90 < T := by decide

/-- **The iterator at the entry.** -/
theorem iter_words (he : c.Entry) : (entry.envAt k (gE c) c.m0).load 1 0 8 = c.a.map ∧
    (entry.envAt k (gE c) c.m0).load 1 8 8 = c.a.names ∧ (entry.envAt k (gE c) c.m0).load 1 16 8 = c.a.pr ∧
    (entry.envAt k (gE c) c.m0).load 1 24 8 = listAddr c.e c.p.i ∧ (entry.envAt k (gE c) c.m0).load 1 32 8 = listAddr c.e c.p.hi := by
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := he.it
  have b1 : (entry.envAt k (gE c) c.m0).base 1 = c.it := by
    rw [Env.base, show (entry.envAt k (gE c) c.m0).regions = _ from entry_regions c]; rfl
  exact ⟨load_wordAt' (by rw [b1, BitVec.add_zero]; exact h1), load_wordAt' (by rw [b1]; exact h2),
    load_wordAt' (by rw [b1]; exact h3), load_wordAt' (by rw [b1]; exact h4), load_wordAt' (by rw [b1]; exact h5)⟩

/-- **The entry's edge**, to a cut with the base regions alone. -/
theorem entry_edge (he : c.Entry) {B : Cut2} (hrs : B.rs = baseRs ++ []) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo)
    (hbd : B.bounds = baseBounds ++ []) (hal : B.aliases = capAliases ++ []) (hbo : B.born = []) {S : SState} {st' : MachineState}
    (hm : Match (entry.envAt k (gE c) c.m0) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ entry B 4 S [(0, 0, frameSize)] = true) (hb : BaseG c (gOf σ (entry.envAt k (gE c) c.m0)))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : PhA c c.blocks (gOf σ (entry.envAt k (gE c) c.m0)) st'.data → P' (gOf σ (entry.envAt k (gE c) c.m0)) st'.data) :
    c.x.At k c.blocks B P' (gOf σ (entry.envAt k (gE c) c.m0)) st' := by
  have hA := entry_at (k := k) he
  have hk : Kept c.m0.dmem st'.data.dmem := hm.kept_ro hA.at2.wf
  have hs : SameBut c c.blocks c.m0.dmem st'.data.dmem := fun q _ h1 _ _ ↦
    hm.sameOutside_within hA.at2.wf (edgeOk2_within hok) q fun ⟨r, hr, b, sz, hb', h3, h4⟩ ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      cases hb'
      obtain ⟨i, hi, rfl⟩ := addr_of_range (n := frameSize) h3 h4
      exact h1 (inRange_base_add (Nat.lt_of_lt_of_le hi (by decide)))
  have hh := (NC.st he).held.kept hk
  have hreg : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (B.regions (gOf σ (entry.envAt k (gE c) c.m0)))[r]? = some (b, n) → (baseList c)[r]? = some (b, n) :=
    fun h ↦ by rwa [Fun.Base.regions hb.base hrs, List.map_nil, List.append_nil] at h
  have hr7 : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (baseList c)[r]? = some (b, n) → r < 7 := fun h ↦ (List.getElem?_eq_some_iff.mp h).1
  refine ⟨At2.next hA.at2 hm hpc hok (fun r _ b n hr ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ .inr trivial)
    (hP ⟨⟨hm.df.trans he.fn.df, hb⟩, rfl, hs, hh⟩), (NC.ok he).inn hrs hro hb.base fun r hr b n h ↦ ?_⟩
  · have hr' := hreg hr
    obtain ⟨hc, -⟩ := base_clean he _ _ _ hr'
    refine ⟨fun i hi ↦ hk _ (hc.2.1 i hi), hc.1, fun r2 b2 n2 hne h2 hro2 ↦ base_apart he hr' (hreg h2) (Ne.symm hne) ?_,
      fun _ i hi ho ↦ ho.elim (hc.2.2 i hi).2 fun h ↦ h (hc.2.2 i hi).1, fun h ↦ absurd (hbo ▸ h) List.not_mem_nil⟩
    exact hro2.imp (fun h h' ↦ h ((hro r (hr7 hr')).mpr h')) fun h h' ↦ h ((hro r2 (hr7 (hreg h2))).mpr h')
  · rw [hal, List.append_nil] at hq
    exact cap_alias hrs hb k _ q hq
  · rw [hbd, List.append_nil] at hq
    exact align_ok he (base_at hrs hb k _ (r := 0) (by decide) rfl) (base_at hrs hb k _ (r := 2) (by decide) rfl) q hq
  · exact absurd (hr7 (hreg h)) (Nat.not_lt.mpr hr)

omit [Host] in
theorem listsLeft_lt (g : Nat → BitVec 64) : listsLeft g < 2 ^ 60 := by
  unfold listsLeft
  have := (g 28 - g 27).isLt
  omega

theorem entry_ghosts (he : c.Entry) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 22 ≤ q.1) (e1 : gOf σ (entry.envAt k (gE c) c.m0) 22 = c.a.map)
    (e2 : gOf σ (entry.envAt k (gE c) c.m0) 23 = c.a.names) (e3 : gOf σ (entry.envAt k (gE c) c.m0) 24 = c.a.pr) :
    BaseG c (gOf σ (entry.envAt k (gE c) c.m0)) := by
  have h : ∀ {j : Nat}, j < 22 → gOf σ (entry.envAt k (gE c) c.m0) j = gE c j := fun hj ↦ gOf_lt hσ hj _
  have hf := (entry_at (k := k) he).at2.fixed
  exact ⟨(h (by decide)).trans hf.base_eq, (h (by decide)).trans (hf.regs .rdi), (h (by decide)).trans rfl,
    (h (by decide)).trans rfl, e1, e2, e3⟩

/-- **The entry** (`0`). -/
theorem s_entry {rt : Runtime} (he : c.Entry) (hp : Placed code k) :
    Goal rt k c c.blocks 0 (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨h22, h23, h24, h27, h28⟩ := iter_words (k := k) he
  obtain ⟨hm1, -, -, -, -, -, hihi, hhi, hfr, -⟩ := he.it
  have b1 : (entry.envAt k (gE c) c.m0).base 1 = c.it := by
    rw [Env.base, show (entry.envAt k (gE c) c.m0).regions = _ from entry_regions c]; rfl
  have hμ : ∀ g d, listsLeft g < 2 ^ 60 → μ 1 g d < μ 0 (gE c) c.m0 ∧ μ 2 g d < μ 0 (gE c) c.m0 := fun g d hl ↦ by
    unfold μ
    simp only [W, T]
    omega
  have bg : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 22 ≤ q.1) → gOf σ (entry.envAt k (gE c) c.m0) 22 = c.a.map →
      gOf σ (entry.envAt k (gE c) c.m0) 23 = c.a.names → gOf σ (entry.envAt k (gE c) c.m0) 24 = c.a.pr →
      BaseG c (gOf σ (entry.envAt k (gE c) c.m0)) := fun hσ e1 e2 e3 ↦ entry_ghosts he hσ e1 e2 e3
  refine (entry_at he).walk hp wEnt ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no list's hints
    have hc := hc.1
    simp only at hc
    rw [eval_isZero, decide_eq_true_eq] at hc
    have h0 : (entry.envAt k (gE c) c.m0).load 1 40 8 = 0#64 := hc
    have hpc : st'.pc = Host.addrOf (k + outer.i) := hpc
    suffices hrem : (IterPos.mk c.p.i c.p.hi none).rem c.ls = c.rem from
      Goal.to (j' := 2) (entry_edge (B := outer) (P' := fact c c.blocks 2) he rfl (by decide) rfl rfl rfl hm hpc ok_entry.1
        (bg (by decide) h22 h23 h24) fun hA ↦ ⟨hA, c.p.i, hihi, hhi, h27, h28, h0, hrem⟩) (hμ _ _ (listsLeft_lt _)).2
    rcases hf : c.p.front with _ | j
    · rw [NC.rem, ← hf]
    · rw [hf] at hfr
      obtain ⟨h1, h2, h3, -⟩ := hfr
      have h4 : hintAddr c.hp (c.p.i - 1) j = 0#64 := (load_wordAt' (by rw [b1]; exact h3)).symm.trans h0
      have hi : c.p.i - 1 < c.ls.length := by omega
      have h5 := he.lists.2.2.2 _ hi
      have h6 : (c.ls.getD (c.p.i - 1) ([], 0)).1.length = c.ls[c.p.i - 1].1.length := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have h7 : j = lenOf c.ls (c.p.i - 1) := hintAddr_zero (n := lenOf c.ls (c.p.i - 1))
        (by unfold lenOf; rw [h6]; exact h5.2.2.2.1) h5.2.1 h2 h4
      rw [← rem_some_len, ← h7, NC.rem, ← hf]
  · -- a list's hints
    have hc := hc.1
    simp only at hc
    rw [eval_isZero, decide_eq_false_iff_not] at hc
    rcases hf : c.p.front with _ | j
    · rw [hf] at hfr
      exact absurd (load_wordAt' (x := 0#64) (by rw [b1]; exact hfr)) hc
    · rw [hf] at hfr
      obtain ⟨h1, h2, h3, h4⟩ := hfr
      have hpc : st'.pc = Host.addrOf (k + front.i) := hpc
      have hrem : (IterPos.mk c.p.i c.p.hi (some j)).rem c.ls = c.rem := by rw [NC.rem, ← hf]
      have e25 : (entry.envAt k (gE c) c.m0).load 1 40 8 = hintAddr c.hp (c.p.i - 1) j := load_wordAt' (by rw [b1]; exact h3)
      have e26 : (entry.envAt k (gE c) c.m0).load 1 48 8 = hintAddr c.hp (c.p.i - 1) (lenOf c.ls (c.p.i - 1)) :=
        load_wordAt' (by rw [b1]; exact h4)
      exact Goal.to (j' := 1) (entry_edge (B := front) (P' := fact c c.blocks 1) he rfl (by decide) rfl rfl rfl hm hpc ok_entry.2
        (bg (by decide) h22 h23 h24) fun hA ↦ ⟨hA, c.p.i, j, h1, hihi, hhi, h2, e25, e26, h27, h28, hrem⟩)
        (hμ _ _ (listsLeft_lt _)).1

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
