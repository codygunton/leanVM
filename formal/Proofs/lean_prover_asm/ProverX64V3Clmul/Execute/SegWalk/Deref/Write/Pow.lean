module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cov
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverX64V3Clmul.Pool.Basic

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Pc`'s and `Fp`'s leaves before the put

`Pc` and `Fp` are one code with `k` (`pc + 2`, `fp`); these are its leaves, over any of the
write's cuts (`Write.Cuts`), as `PutKit`'s are over a put's:

- the facts at the cuts: `PCov` (`k` covered, the stride and the first power at ghosts 59 and 60),
  `PIns` (`g_note(k)` done), `POut` (`g^k` or `1` in ghost 61, `powOf`);
- `stepped_lim`: `Stepped` across a walk that wrote only `a3`'s copy at `24(%rsp)`;
- `ro_same`: a byte apart from the frame and the segment, no outer memory, data memory at the
  entry, as the entry held it;
- `cov_leaf`: a leaf at a product's cut (`cov_fresh`, the lookup's alignment);
- `pow_value`: the product the walk computes is `g^k`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Gh PF Stepped WP stepped_frame lim0_in cut_rsp)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- At a product's cut: `k` covered, the stride and the first power at ghosts 59, 60. -/
def PCov [Kraken.Labels] (W : WCtx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF (px W) frW W.s (fun _ ↦ True) g d ∧ W.s.mem.g.covers j = true ∧ g 59 = strideA W j ∧
    g 60 = firstA W j

/-- After the cache's insert: `g_note(k)` done, `k` covered, the g-power table at ghost 62. -/
def PIns [Kraken.Labels] (W : WCtx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF (px W) frW (W.s.gNote j) (fun _ ↦ True) g d ∧ W.s.mem.g.covers j = true ∧ g 62 = W.c.ga

/-- At the product after the insert: `PIns`, the stride and the first power at ghosts 59, 60. -/
def PPow [Kraken.Labels] (W : WCtx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PIns W j g d ∧ g 59 = strideA W j ∧ g 60 = firstA W j

/-- At `put`'s entry: `g_note(k)`, `g_pow(k)` done (`powOf`), the power's lane at ghost 61. -/
def POut [Kraken.Labels] (W : WCtx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF (px W) frW (powOf W.s j).2 (fun _ ↦ True) g d ∧ g 61 = (powOf W.s j).1.lane.toBitVec

end

public section

variable [Host] {k : Nat} {W : WCtx}

/-- `a3`'s copy at `24(%rsp)` (region 0's `32` to `40`): the write's frame range. -/
theorem lim24_in (H : WPre W) {a : BitVec 64} {lo hi : Nat} (hlo : 32 ≤ lo) (hhi : hi ≤ 40)
    (h1 : (W.c.R - 8#64).toNat + lo ≤ a.toNat) (h2 : a.toNat < (W.c.R - 8#64).toNat + hi) :
    InRange (frameReg W.c.R).1 (frameReg W.c.R).2 a ∧ WP (px W) frW a := by
  obtain ⟨hr, hf⟩ := lim0_in (X := px W) (hframe H) (by omega) (by omega) h1 h2
  refine ⟨hf, .inr (.inr ⟨(24, 8), List.mem_singleton_self _, ?_⟩)⟩
  have HF := hframe H
  have hnwF : NoWrap (W.c.R - 8#64) 2808 := H.frame.noWrap
  have h8 : 8 ≤ W.c.R.toNat := by
    have := H.on.rt.1.1
    rw [H.pre.rsp] at this
    omega
  unfold NoWrap at hnwF
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8] at h1 h2 hnwF
  have e : (W.c.R + BitVec.ofNat 64 24).toNat = W.c.R.toNat + 24 :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  show InRange (W.c.R + BitVec.ofNat 64 24) 8 a
  rw [ProverX64V3Clmul.Runtime.inRange_iff (show NoWrap _ 8 by unfold NoWrap; rw [e]; omega), e]
  omega

/-- **`Stepped` across a walk that wrote only `a3`'s copy** at `24(%rsp)` (`lim`, region 0's
ranges within `32` to `40`), RSP `R` before. -/
theorem stepped_lim (H : WPre W) {A : Cut2} {rest : List (Nat × Nat)} (hArs : A.rs = rsW ++ rest)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k W.m 8 (Out (pctx W)) NoH A P g st)
    (hg : Gh (px W) g) {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped (px W) frW s' Q st.data)
    (ho : s'.seg.own = W.s.seg.own) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 32 ≤ q.2.1 ∧ q.2.2 ≤ 40) : Stepped (px W) frW s' Q d' := by
  have hArs' : A.rs = PutKit.rs ++ ((50, 648) :: (51, 16) :: rest) := by rw [hArs]; rfl
  have hreg := PutKit.regions_eq (k := k) (B := A) hArs' hg (d := st.data)
  refine stepped_frame (hframe H) hst (cut_rsp hArs' hArsp hA hg) (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf hlim) (fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_) ho
  obtain ⟨hq0, hlo, hhi⟩ := hlimF q hq
  rcases q with ⟨r, lo, hi⟩
  dsimp only at hq0 hlo hhi h1 h2
  subst hq0
  rw [hreg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact lim24_in H hlo hhi h1 h2

/-- **A byte the write's cuts never write**: apart from the frame and the segment, no outer
memory, data memory at the entry: as at the entry. -/
theorem ro_same (H : WPre W) {A : Cut2} (hAd : A.dirty = dirtyW) {rest : List (Nat × Nat)}
    (hArs : A.rs = rsW ++ rest) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k W.m 8 (Out (pctx W)) NoH A P g st)
    (hg : Gh (px W) g) {a : BitVec 64} (hF : ¬ InRange (W.c.R - 8#64) 2808 a)
    (hS : ¬ InRange W.c.sa 272 a) (hO : ¬ Out (pctx W) a) (hM : (W.m.dmem.get? a).isSome) :
    st.data.dmem.get? a = W.m.dmem.get? a := by
  have hArs' : A.rs = PutKit.rs ++ ((50, 648) :: (51, 16) :: rest) := by rw [hArs]; rfl
  have hreg := PutKit.regions_eq (k := k) (B := A) hArs' hg (d := st.data)
  refine hA.frame a fun h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [hAd] at hq
    simp only [dirtyW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hreg] at hb
    rcases hq with rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only [px, pctx] at h1 h2
    · exact hF ((ProverX64V3Clmul.Runtime.inRange_iff
        (show NoWrap (W.c.R - 8#64) 2808 from H.frame.noWrap)).2 ⟨by omega, by omega⟩)
    · exact hF ((ProverX64V3Clmul.Runtime.inRange_iff
        (show NoWrap (W.c.R - 8#64) 2808 from H.frame.noWrap)).2 ⟨by omega, by omega⟩)
    · exact hS ((ProverX64V3Clmul.Runtime.inRange_iff
        (show NoWrap W.c.sa 272 from H.on.held.disj.1 _ List.mem_cons_self)).2
          ⟨by omega, by omega⟩)
  · exact h
  · exact hO h
  · exact absurd h (by unfold Unm; rw [Option.isNone_iff_eq_none]; intro h'; rw [h'] at hM; cases hM)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
