module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Steps
import ProverX64V3Clmul.Execute.SegWalk.ModelUses
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s allocation path (x86-64): `g_pow`, from `join1` to the next hint

At `join1` (4302) the machine is stepped to `noteS` (`g_grow`, `g_note`, `ensure`). `g_pow` is the
cover test of `next_free` again: not covered, the flag set and the word `1` (`join1_uncov`);
covered, the stride and the first power new at `cov2` (`CovKit`), their product the table's
power (`cov2_join`). Either way at `join2` (`PJ`) with `s1` the machine after `g_pow`, and
`join2_next` gives the path's end (`join1_end`).

- `PathEnd`: what `PathSpec` states at its end;
- `regions_cov`, `gCov_24`, `gCov_25`, `cov_at`: a cut over `covRs`, the edge to it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH edgeOk2_lim)
open LeanVM.Parameters (K ofK)

@[expose] public section

/-- **The path's end**, as `PathSpec` states it. -/
abbrev PathEnd [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr size nf : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 250) ∧ c.fp + ptr < maxCells ∧ nf + size ≤ maxCells ∧
      HandlerNext c (fw c) kept (allocTail c.s nf (nf + size) (c.fp + ptr)) st.data ∧
      NextFreeAt c (nf + size) st.data) ∨
    (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + ptr ∧
      ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st.data) ∨
    (st.pc = Host.addrOf (k + 9580) ∧ c.fp + ptr < maxCells ∧ maxCells < nf + size ∧
      ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
    ρ.Stp st

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

omit [Host] in
theorem σCov_eq : σCov = [(24, strideS), (25, firstS)] := rfl

/-- The regions of a cut over `covRs`, the stride and the first power of `next_free`. -/
theorem regions_cov {B : Cut2} (hrs : B.rs = covRs) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g)
    (h24 : g 24 = CovKit.strideAt c nf) (h25 : g 25 = CovKit.firstAt c nf) {d : MachineData} :
    (B.envAt k g d).regions = [(c.R - 8#64, frameBytes), (c.sa, 272), (c.ga, 648),
      (addrOf spillLabel, 16), (CovKit.strideAt c nf, 8), (CovKit.firstAt c nf, 8)] := by
  have e : (B.envAt k g d).regions = [(g 17, frameBytes), (g 20, 272), (g 22, 648), (g 23, 16),
      (g 24, 8), (g 25, 8)] := by
    simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, covRs, rs]
  rw [e, hg.base, hg.sa, hg.ga, hg.lk, h24, h25]

/-- **A product's cut is within the run's bytes.** -/
theorem cut_cov (hp : On ρ k c) (H : PathPre c ptr size nf) (hj : nf / 64 < c.s.mem.g.strides.size) {B : Cut2} (hrs : B.rs = covRs)
    (hro : B.ro = [2, 3, 4, 5]) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) (h24 : g 24 = CovKit.strideAt c nf) (h25 : g 25 = CovKit.firstAt c nf)
    (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_regs (regions_cov (k := 0) (d := c.m0) hrs hg h24 h25) (by
    rw [hro]
    exact ⟨(hp.frameR d).reg, (hp.segR d).reg, hp.hin.ga.reg (by decide), (hp.lookup (l := spillLabel) (by decide)).reg (by decide),
      (hp.stride H.toHFrame hj).reg (by decide), (hp.first H.toHFrame _).reg (by decide), trivial⟩)

omit [Host] in
/-- `noteS` keeps the segment's ranges. -/
theorem noteS_ranges (s : SegMem GPow) (nf nf' : Nat) : SegMem.SameRanges s (noteS s nf nf') := by
  unfold noteS
  split
  · exact ((SegMem.gGrow_ranges s nf').trans (SegMem.gNote_ranges _ nf)).trans (SegMem.ensure_ranges _ _)
  · exact (SegMem.gGrow_ranges s nf').trans (SegMem.gNote_ranges _ nf)

omit [Host] in
/-- `noteS` adds nothing to the segment's lists. -/
theorem noteS_uses (s : SegMem GPow) {nf nf' : Nat} (h : nf' ≤ maxCells) : ProverAsm.Model.Segments.Uses 0 0 s (noteS s nf nf') := by
  have h1 : ProverAsm.Model.Segments.Uses 0 0 s ((s.gGrow nf').gNote nf) := by
    refine ProverAsm.Model.Segments.Uses.trans (k := 0) (j := 0) ?_ (gNote_uses _ nf)
    unfold SegMem.gGrow
    split
    · exact .refl s
    · exact .abandon s
  unfold noteS
  split
  · exact h1.trans (.ensure _ (by omega))
  · exact h1

/-- The stride's address, ghost 24 at an edge to a product. -/
theorem gCov_24 (H : PathPre c ptr size nf) {E : Env} (hg : Gh c ptr size nf E.vars) :
    gOf σCov E 24 = CovKit.strideAt c nf := by
  show (sv σCov 24).eval E = _
  simp only [sv, σCov_eq, List.lookup, beq_self_eq_true, Option.getD_some]
  rw [strideS_eval hg.nf (nums H).2.2.1, hg.sp]

/-- The first power's address, ghost 25, the environment's region 2 the g-power table. -/
theorem gCov_25 (H : PathPre c ptr size nf) {E : Env} (hg : Gh c ptr size nf E.vars)
    (h2 : E.base 2 = c.ga) : gOf σCov E 25 = CovKit.firstAt c nf := by
  show (sv σCov 25).eval E = _
  simp only [sv, σCov_eq, List.lookup, show (25 == 24) = false from rfl, beq_self_eq_true,
    Option.getD_some]
  rw [firstS_eval hg.nf (nums H).2.2.1, h2]

/-- **The edge to a product**: a leaf from a cut `A` over `rs`, the table covering `next_free`,
at a cut `B` over `covRs` with the stride and the first power new, the machine stepped to `s'`
at the leaf. -/
theorem cov_at (H : PathPre c ptr size nf) {A B : Cut2} (hArs : A.rs = rs) (hBrs : B.rs = covRs)
    (hBro : B.ro = [2, 3, 4, 5]) (hBb : B.born = []) (hBal : B.aliases = covAl)
    (hBbd : B.bounds = [alignFact 3 16]) (hj : nf / 64 < c.s.mem.g.strides.size)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A P g st) (hg : Gh c ptr size nf g)
    (hdf : st.data.df = false) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σCov A B 4 S lim = true)
    (hcv : (A.dirty ++ lim).all (covered σCov [] A B) = true) {s' : SegMem GPow}
    (hst' : PutKit.Stepped (px c) frA s' (fun _ ↦ True) st'.data) :
    At2 k c.m0 8 (Out c) NoH B (PS c ptr size nf s') (gOf σCov (A.envAt k g st.data)) st' ∧
      gOf σCov (A.envAt k g st.data) 24 = CovKit.strideAt c nf ∧
      gOf σCov (A.envAt k g st.data) 25 = CovKit.firstAt c nf := by
  have hreg := regions_gh (k := k) (B := A) (d := st.data) hArs hg
  have hb2 : (A.envAt k g st.data).base 2 = c.ga := Env.base_eq (by rw [hreg]; rfl)
  have h24 := gCov_24 H (E := A.envAt k g st.data) hg
  have h25 := gCov_25 H (E := A.envAt k g st.data) hg hb2
  have hg' : Gh c ptr size nf (gOf σCov (A.envAt k g st.data)) := hg.over (by decide)
  have hreg' := regions_cov (k := k) (d := st'.data) hBrs hg' h24 h25
  have hb : ∀ r b n, (B.envAt k (gOf σCov (A.envAt k g st.data)) st'.data).regions[r]? =
      some (b, n) → (B.envAt k (gOf σCov (A.envAt k g st.data)) st'.data).base r = b :=
    fun _ _ _ h ↦ Env.base_eq h
  refine ⟨hA.next (B := B) (σ := σCov) (p := 4) (lim := lim) hm hpc hok
    (CovKit.fresh_cov (B := B) (g := gOf σCov (A.envAt k g st.data))
      (pre := [(c.R - 8#64, frameBytes), (c.sa, 272), (c.ga, 648), (addrOf spillLabel, 16)])
      H.toHFrame hj hreg' rfl rfl
      (fun r h2 h6 ↦ by have h6 : r < 6 := h6; rw [hBro]; interval_cases r <;> decide) hBb
      (hA.kept.trans (hm.kept_ro hA.wf)))
    (CovKit.alias_cov (p := 4) (s1 := strideS) (s2 := firstS) hBal
      (by rw [strideS_eval (env := B.envAt k (gOf σCov (A.envAt k g st.data)) st'.data) hg'.nf
            (nums H).2.2.1, hb 4 _ 8 (by rw [hreg']; rfl)]
          show gOf σCov (A.envAt k g st.data) 35 + _ = _
          rw [hg'.sp])
      (by rw [firstS_eval (env := B.envAt k (gOf σCov (A.envAt k g st.data)) st'.data) hg'.nf
            (nums H).2.2.1, hb 5 _ 8 (by rw [hreg']; rfl),
            hb 2 _ 648 (by rw [hreg']; rfl)]))
    (fun q hq ↦ by
      rw [hBbd, List.mem_singleton] at hq
      subst hq
      exact lk_bound H (Env.base_eq (by rw [hreg']; rfl)))
    (fun a ha ↦ .inl (covered_all (σ := σCov) (ex := []) (fun _ _ ↦ rfl) hcv
      (ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hst'⟩, h24, h25⟩


/-- **`g_pow` to the path's end**: from `join1`, the machine stepped to `noteS`, both checks passed:
the cover test of `next_free`, the word `1` (the flag set) or the product at `cov2`, then
`join2_next`. -/
theorem join1_end (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : PathPre c ptr size nf)
    (hpl : c.fp + ptr < maxCells) (hnl : nf + size ≤ maxCells) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH join1 (PS c ptr size nf (noteS c.s nf (nf + size))) g st) :
    Eventually ρ.tr (PathEnd ρ k c ptr size nf) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hreg := regions_gh (k := k) (B := join1) (d := st.data) rfl hg
  have hnf := (nums H).2.2.1
  have hns : c.s.mem.g.strides.size < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt H.on.held.gpow.1.2.2.1; simpa using this
  have hcov : covS.eval (join1.envAt k g st.data) = decide (nf / 64 < c.s.mem.g.strides.size) :=
    covS_eval hg.nf hnf hg.ns hns
  have hsr := noteS_ranges c.s nf (nf + size)
  have hown := hsr.1
  have hroom : Room ρ (noteS c.s nf (nf + size)) 1 1 := hp.hin.room.uses (n := 1) (k := 0) (r := 1) (j := 0) (noteS_uses c.s hnl)
  -- At `join2` in `PJ`, `join2_next` ends the path.
  have hfin : ∀ {s1 : SegMem GPow} {w : K}, SegMem.SameRanges c.s s1 → Room ρ s1 1 1 →
      allocTail c.s nf (nf + size) (c.fp + ptr) = s1.put (c.fp + ptr) (ofK w) →
      ∀ {g' : Nat → BitVec 64} {st' : MachineState},
        At2 k c.m0 8 (Out c) NoH join2 (PJ c ptr size nf s1 w) g' st' →
        Eventually ρ.tr (PathEnd ρ k c ptr size nf) st' := fun _ hr he _ _ hA2 ↦
    (join2_next hp hO hG hSp H hA2 hr).monoR fun _ h ↦
      h.elim (fun ⟨h1, h2, h3⟩ ↦ .inl ⟨h1, hpl, hnl, he ▸ h2, h3⟩) (.inr ∘ .inr ∘ .inr)
  refine hp.walk hA (cut_rs hp (B := join1) rfl rfl hg _) wJoin1 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- The table not covering `next_free`: the flag, the word `1`.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hnc : ¬ nf / 64 < c.s.mem.g.strides.size := by
      have : (!(covS.eval (join1.envAt k g st.data))) = true := hc.1
      rw [hcov] at this
      simpa using this
    have hcs : (noteS c.s nf (nf + size)).mem.g.covers nf = false := by
      rw [noteS_mem, covers_eq, decide_eq_false hnc]
    have hst' := write_step (E := join1.envAt k g st.data) (s' := (noteS c.s nf (nf + size)).abandon)
      H.toHFrame (by rw [hreg]; rfl) (by rw [hreg]; rfl) hst (cut_rsp rfl rfl hA hg)
      (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf (edgeOk2_lim ok_join1Join2.1))
      (fun q hq ↦ by simp only [limFlag, List.mem_singleton] at hq; exact .inr (.inr hq)) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hown (.inr ⟨by decide, rfl⟩)
      (.inl (ProverAsm.Runtime.LibcWitness.wordAt_of_write hm (by rw [hreg]; rfl) (by decide)
        ok_join1Join2_flag rfl))
    have hg' : Gh c ptr size nf (gOf [(27, .lit 1)] (join1.envAt k g st.data)) := hg.over (by decide)
    refine hfin (s1 := (noteS c.s nf (nf + size)).abandon) (w := 1) (hsr.trans (SegMem.abandon_ranges _))
      (hroom.uses (n := 1) (k := 0) (r := 1) (j := 0) (.abandon _))
      (by rw [allocTail_eq, gPow_uncovered hcs])
      (hA.next (B := join2) (σ := [(27, .lit 1)]) (p := 4) (lim := limFlag) hm hpc
        ok_join1Join2.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bound_rs H rfl rfl hg')
        (fun a ha ↦ .inl (covered_all (σ := [(27, .lit 1)]) (ex := []) (fun _ _ ↦ rfl)
          ok_join1Join2.2 (ha.elim id False.elim)))
        ⟨hg', hm.df.trans hdf, hsr.trans (SegMem.abandon_ranges _), ?_, hpl, hnl, stepped_W H.toHFrame hst'⟩)
    rw [CellAddress.lane_one]
    rfl
  · -- The table covering `next_free`: the product at `cov2`.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hj : nf / 64 < c.s.mem.g.strides.size := by
      have : (!(covS.eval (join1.envAt k g st.data))) = false := hc.1
      rw [hcov] at this
      simpa using this
    have hst' := write_step (E := join1.envAt k g st.data) (s' := noteS c.s nf (nf + size))
      H.toHFrame (by rw [hreg]; rfl) (by rw [hreg]; rfl) hst (cut_rsp rfl rfl hA hg)
      (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf (edgeOk2_lim ok_join1Cov2.1))
      (fun q hq ↦ by cases hq) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hown
      (.inr ⟨by simp, rfl⟩) (.inr ⟨by simp, rfl⟩)
    obtain ⟨hA2, h24, h25⟩ := cov_at (B := cov2) H rfl rfl rfl rfl rfl rfl hj hA hg hdf hm hpc
      ok_join1Cov2.1 (by rw [List.append_nil]; exact ok_join1Cov2.2) hst'
    refine hp.walk hA2 (cut_cov hp H hj (B := cov2) rfl rfl hA2.p.1 h24 h25 _) wCov2 ⟨trivial, trivial⟩ ⟨fun st'' hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    obtain ⟨hg2, hdf2, hst2⟩ := hA2.p
    have hreg2 := regions_cov (k := k) (d := st'.data) (B := cov2) rfl hg2 h24 h25
    have hr2 : rspOf st'.data = c.R := by
      show st'.data.regs.get64 .rsp = _
      rw [hA2.m.regs .rsp _ rfl]
      show (cov2.envAt k _ st'.data).base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq (by rw [hreg2]; rfl)]
      exact BitVec.sub_add_cancel _ _
    have hst3 := write_step (E := cov2.envAt k (gOf σCov (join1.envAt k g st.data)) st'.data)
      (s' := noteS c.s nf (nf + size)) H.toHFrame (by rw [hreg2]; rfl) (by rw [hreg2]; rfl) hst2 hr2
      (hm2.kept_ro hA2.wf) (hm2.sameOutside_within hA2.wf (edgeOk2_lim ok_cov2Join2.1))
      (fun q hq ↦ by cases hq) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hown
      (.inr ⟨by simp, rfl⟩) (.inr ⟨by simp, rfl⟩)
    obtain ⟨σ2, h2, tb2, hs2, -⟩ := hst2
    have hj' : nf / 64 < (noteS c.s nf (nf + size)).mem.g.strides.size := by rw [noteS_mem]; exact hj
    have hcs : (noteS c.s nf (nf + size)).mem.g.covers nf = true := by
      rw [covers_eq, decide_eq_true hj']
    have hpow := CovKit.pow_eval (env := cov2.envAt k (gOf σCov (join1.envAt k g st.data)) st'.data)
      (r := 4) (r' := 5) hs2.held.gpow hj' (Env.base_eq (by rw [hreg2]; rfl))
      (Env.base_eq (by rw [hreg2]; rfl))
    have hg3 : Gh c ptr size nf (gOf σProd (cov2.envAt k (gOf σCov (join1.envAt k g st.data))
        st'.data)) := hg2.over (by decide)
    refine hfin (s1 := noteS c.s nf (nf + size))
      (w := (noteS c.s nf (nf + size)).mem.g.pow nf) hsr hroom
      (by rw [allocTail_eq, gPow_covered hcs])
      (hA2.next (B := join2) (σ := σProd) (p := 4) (lim := []) hm2 hpc2 ok_cov2Join2.1
        (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bound_rs H rfl rfl hg3)
        (fun a ha ↦ .inl (covered_all (σ := σProd) (ex := []) (fun _ _ ↦ rfl) ok_cov2Join2.2
          (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
        ⟨hg3, hm2.df.trans hdf2, hsr, ?_, hpl, hnl, stepped_W H.toHFrame hst3⟩)
    rw [← hpow]
    exact (CellAddress.kOf_lane _).symm

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
