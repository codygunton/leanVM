module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Pow
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Call
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: the leaves before the put, generic

Over any of the write's cuts (`Write.Cuts`) of a `k`:

- `gh_keep`: the kit's ghosts across an edge whose new ghosts are the write's (`59` on);
- `cov_leaf`: a leaf at a product's cut (the stride and the first power new);
- `w_leaf`: a leaf at a cut over the frame, the segment, the table and the lookup;
- `pow_eq`: the product of the stride's and the first power's words is `g^k`;
- `ins_leaf`: the cache's insert of `g^k` at `k`, to the cut after it with `g_note(k)` done.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt covers_iff
  gNote_covered pow_of_words word_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Gh PF Stepped WP keptGh cut_rsp)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {W : WCtx}

/-! ## Ghosts -/

/-- **The kit's ghosts across new ghosts** none of the kit's nor the write's own (`50` to `58`). -/
theorem gh_keep {g g' : Nat → BitVec 64} (hg : Gh (px W) g)
    (he : ∀ j, (j ∈ keptGh ∨ (50 ≤ j ∧ j ≤ 58)) → g' j = g j) : Gh (px W) g' := by
  have hk : ∀ j ∈ keptGh, g' j = g j := fun j hj ↦ he j (.inl hj)
  have hx : ∀ p ∈ (px W).ex, g' p.1 = p.2 := fun p hp ↦ by
    have := wEx_ok (W := W) p hp
    rw [he p.1 (.inr ⟨this.1, ?_⟩)]
    · exact hg.ex p hp
    · simp only [px, wEx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact ⟨(hk 17 (by decide)).trans hg.base, (hk 20 (by decide)).trans hg.sa,
    (hk 30 (by decide)).trans hg.v0, (hk 31 (by decide)).trans hg.v1,
    (hk 32 (by decide)).trans hg.v2, (hk 33 (by decide)).trans hg.t,
    (hk 40 (by decide)).trans hg.own0, (hk 41 (by decide)).trans hg.own1,
    (hk 42 (by decide)).trans hg.own2, (hk 43 (by decide)).trans hg.own3,
    (hk 44 (by decide)).trans hg.used, (hk 45 (by decide)).trans hg.pgt,
    (hk 46 (by decide)).trans hg.n, hx⟩

omit [Host] in
/-- A ghost an edge's `σ` does not name: as before. -/
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : σ.lookup j = none) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

/-- **The kit's ghosts across an edge** whose new ghosts are from `59` on. -/
theorem gh_over {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 59 ≤ q.1) {B : Cut2} {g : Nat → BitVec 64}
    (hg : Gh (px W) g) {d : MachineData} : Gh (px W) (gOf σ (B.envAt k g d)) := by
  refine gh_keep hg fun j hj ↦ gOf_none ?_
  rw [List.lookup_eq_none_iff]
  intro q hq
  have := hσ q hq
  rw [bne_iff_ne, ne_eq]
  intro he
  subst he
  rcases hj with hj | hj
  · simp only [keptGh, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  · omega

/-! ## Leaves at the cuts -/

/-- **A leaf at a product's cut** (over `rsCov`): the stride and the first power of `j` new
(regions 4 and 5, at the new ghosts 59 and 60), the lookup's alignment. -/
theorem cov_leaf (H : WPre W) {A B : Cut2} (hBrs : B.rs = rsCov) (hBro : B.ro = [2, 3, 4, 5])
    (hBb : B.born = []) (hBbd : B.bounds = lkBound)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A P g st) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 4 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) {j : Nat}
    (hj : j / 64 < W.s.mem.g.strides.size) (hg' : Gh (px W) (gOf σ (A.envAt k g st.data)))
    (h59 : gOf σ (A.envAt k g st.data) 59 = strideA W j)
    (h60 : gOf σ (A.envAt k g st.data) 60 = firstA W j)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k W.m 8 (Out (pctx W)) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  refine hA.next (H' := NoH) hm hpc hok
    (cov_fresh H hBrs hBro hBb hg' hj h59 h60 (hA.kept.trans (hm.kept_ro hA.wf))) hal
    (fun q hq ↦ ?_) (fun a ha ↦ .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) hP'
  rw [hBbd, lkBound, List.mem_singleton] at hq
  subst hq
  exact lk_bound H (Env.base_eq (by rw [regions_rsCov' (k := k) hBrs hg' h59 h60]; rfl))

/-- **A leaf at a cut over the frame, the segment, the table and the lookup** (`rsW`, no region
new), its bounds none or the lookup's alignment. -/
theorem w_leaf (H : WPre W) {A B : Cut2} (hBrs : B.rs = rsW)
    (hBbd : B.bounds = [] ∨ B.bounds = lkBound)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A P g st) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 4 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hg' : Gh (px W) (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k W.m 8 (Out (pctx W)) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  refine hA.next (H' := NoH) hm hpc hok (fresh2_none (by rw [hBrs]; rfl)) hal (fun q hq ↦ ?_)
    (fun a ha ↦ .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) hP'
  rcases hBbd with h | h
  · rw [h] at hq; cases hq
  · rw [h, lkBound, List.mem_singleton] at hq
    subst hq
    exact lk_bound H (base_rsW (k := k) hBrs hg').2.2.2

/-! ## The product -/

/-- A word of a region, the entry's memory there: as `load` reads it. -/
theorem load_word {env : Env} {r : Nat} {a : BitVec 64} {v : Nat} (hb : env.base r = a)
    (hw : WordAt W.m.dmem a 8 v) (hsame : ∀ i < 8, env.mem0.get? (a + BitVec.ofNat 64 i) =
      W.m.dmem.get? (a + BitVec.ofNat 64 i)) : env.load r 0 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero, ← hw.2]
  congr 1
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [hsame i (List.mem_range.1 hi)]

/-- **The stride's and the first power's words** at a product's cut, as the entry holds them. -/
theorem pow_words (H : WPre W) {A : Cut2} (hArs : A.rs = rsCov) (hAd : A.dirty = dirtyW)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH A P g st) (hg : Gh (px W) g) {j : Nat}
    (hj : j / 64 < W.s.mem.g.strides.size) (h59 : g 59 = strideA W j) (h60 : g 60 = firstA W j) :
    (A.envAt k g st.data).load 4 0 8 =
        BitVec.ofNat 64 W.s.mem.g.strides[j / 64].lane.toNat ∧
      (A.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 W.s.mem.g.first[j % 64]!.lane.toNat := by
  obtain ⟨hwS, hnS, haSF, haSS, hoS⟩ := stride_facts H hj
  obtain ⟨hwF, hnF, haFF, haFS, hoF⟩ := first_facts H j
  have hreg := regions_rsCov' (k := k) hArs hg h59 h60 (d := st.data)
  have hArs' : A.rs = rsW ++ [(59, 8), (60, 8)] := hArs
  have same : ∀ {a : BitVec 64} {v : Nat}, WordAt W.m.dmem a 8 v → NoWrap a 8 →
      Apart a 8 (frameReg W.c.R).1 (frameReg W.c.R).2 → Apart a 8 W.c.sa 272 →
      (∀ i < 8, ¬ Out (pctx W) (a + BitVec.ofNat 64 i)) → ∀ i < 8,
        (A.envAt k g st.data).mem0.get? (a + BitVec.ofNat 64 i) =
          W.m.dmem.get? (a + BitVec.ofNat 64 i) := fun hw hnw hF hS hO i hi ↦
    ro_same H hAd hArs' hA hg
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw H.frame.noWrap hF
        (ProverX64V3Clmul.Hints.inRange_off0 hi))
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw
        (H.on.held.disj.1 _ List.mem_cons_self) hS (ProverX64V3Clmul.Hints.inRange_off0 hi))
      (hO i hi) (hw.1 i hi)
  exact ⟨load_word (Env.base_eq (by rw [hreg]; rfl)) hwS (same hwS hnS haSF haSS hoS),
    load_word (Env.base_eq (by rw [hreg]; rfl)) hwF (same hwF hnF haFF haFS hoF)⟩

omit [Host] in
/-- **The product is `g^k`**: `mul64` of the stride's and the first power's words. -/
theorem pow_eq {a b : BitVec 64} {j : Nat}
    (ha : a = BitVec.ofNat 64 W.s.mem.g.strides[j / 64]!.lane.toNat)
    (hb : b = BitVec.ofNat 64 W.s.mem.g.first[j % 64]!.lane.toNat) :
    ProverAsm.FieldE.kOf (ProverAsm.FieldE.mul64 a b) = W.s.mem.g.pow j := by
  refine pow_of_words ?_ ?_
  · rw [ha, toNat_ofNat_lt (UInt64.toNat_lt_size _)]
  · rw [hb, toNat_ofNat_lt (UInt64.toNat_lt_size _)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
