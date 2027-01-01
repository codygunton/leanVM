module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Ins
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): to the power

From the entry (`entry_at`), the entry walk's three leaves:

- `abandon_pw`: `c < MAX_CELLS`, the table not covering `c`: the segment gives up
  (`movb $1, 264(%r10)`), the power `1`, at `pw`;
- `cov_at`, then `cov_pw`: the table covering `c`: the stride and the first power (new read-only
  regions at `cov`), their product in R14 at `pw`;
- `c ≥ MAX_CELLS`: `ExecError::new` (`CellAddress.Err`).

At `pw` (`PW`): the machine stepped to `growPow`'s, the power in ghost 41.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH frameBytes spillLabel kHi kSum kLt_eval cover_eval strideSym firstSym
  strideSym_eval firstSym_eval load_entry lk_bound strideA firstA
  covers_iff pow_of_words edgeOk2_lim toNat_ofNat_lt wordAt_lt toNat_ofNat_of_wordAt)

@[expose] public section

/-- The ghosts `Gh` names. -/
def ghK : List Nat := [17, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 36, 43, 46]

/-- The cell `c = fp + cell`. -/
abbrev cc (c : HCtx) (cell : Nat) : Nat := c.fp + cell

/-- **At the power** (`pw`, 1436): the ghosts, the direction flag, `c < MAX_CELLS`; the power
`growPow`'s (ghost 41); the machine stepped from the entry to `growPow`'s. -/
def PW [Kraken.Labels] (c : HCtx) (ptr cell : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c ptr cell g ∧ d.df = false ∧ cc c cell < maxCells ∧
    g 41 = (growPow c.s (cc c cell)).1.lane.toBitVec ∧
    ∃ σ1 h1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1
      (growPow c.s (cc c cell)).2 tb1 c.m0 d

end

public section

theorem growPow_uncovered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = false) :
    growPow s k = (1, s.abandon) := by
  simp [growPow, h]

theorem growPow_covered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = true) :
    growPow s k = (s.mem.g.pow k, s) := by
  simp [growPow, h]

theorem growPow_own (s : SegMem GPow) (k : Nat) : (growPow s k).2.seg.own = s.seg.own := by
  unfold growPow; split <;> rfl

variable [Host] {k : Nat} {c : HCtx} {ptr cell : Nat}

theorem Gh.of_eq {g g' : Nat → BitVec 64} (hg : Gh c ptr cell g) (he : ∀ j ∈ ghK, g' j = g j) :
    Gh c ptr cell g' :=
  ⟨(he 17 (by decide)).trans hg.base, (he 20 (by decide)).trans hg.sa,
    (he 21 (by decide)).trans hg.q, (he 22 (by decide)).trans hg.ga,
    (he 23 (by decide)).trans hg.lk, (he 30 (by decide)).trans hg.fp,
    (he 31 (by decide)).trans hg.prog, (he 32 (by decide)).trans hg.pc,
    (he 33 (by decide)).trans hg.cell, (he 34 (by decide)).trans hg.ns,
    (he 35 (by decide)).trans hg.sp, (he 36 (by decide)).trans hg.ptr,
    (he 43 (by decide)).trans hg.pgt, (he 46 (by decide)).trans hg.n⟩

/-- The kept ghosts across an edge whose new ghosts `σ` are none of them. -/
theorem Gh.over {g : Nat → BitVec 64} (hg : Gh c ptr cell g) {σ : List (Nat × Sym)}
    (hσ : ∀ j ∈ ghK, σ.lookup j = none) {B : Cut2} {d : MachineData} :
    Gh c ptr cell (gOf σ (B.envAt k g d)) :=
  hg.of_eq fun j hj ↦ by
    simp only [gOf, sv, hσ j hj, Option.getD_none]
    rfl

/-- The entry's environment. -/
abbrev E0 (k : Nat) (c : HCtx) (ptr cell : Nat) : Env := entry.envAt k (gE c ptr cell) c.m0

theorem E0_regions (H : HandlerPre c) :
    (E0 k c ptr cell).regions = [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, hintRead),
      (c.ga, 648), (addrOf spillLabel, 16)] := by
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  rw [regions_rs (k := k) (B := entry) rfl, hg.base, hg.sa, hg.q, hg.ga, hg.lk]

/-- The numbers the code tests: `fp`, `cell`, `ptr`, the strides' count. -/
theorem nums (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell) :
    c.fp < 2 ^ 32 ∧ cell < 2 ^ 32 ∧ ptr < 2 ^ 32 ∧ c.s.mem.g.strides.size < 2 ^ 64 := by
  refine ⟨H.locals.fpLt, ?_, ?_, ?_⟩
  · have := wordAt_lt hh.2; simpa using this
  · have := wordAt_lt hh.1; simpa using this
  · have := wordAt_lt H.on.held.gpow.1.2.2.1; simpa using this

/-- **A step to the machine itself**, memory as at the entry. -/
theorem step_refl (H : HandlerPre c) {d : MachineData}
    (hsame : ∀ p, d.dmem.get? p = c.m0.dmem.get? p) :
    SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h c.s c.tb
      c.m0 d :=
  SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1
    H.on.held.live (fun p hp ↦ by rw [hsame]; exact hp) (fun p _ ↦ hsame p) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) (H.on.held.agree (fun p hp ↦ by rw [hsame]; exact hp)
      fun p _ ↦ hsame p) rfl (fun _ h ↦ h.elim)

/-! ## The table not covering `c` -/

omit [Host] in
theorem lane_one : (1 : LeanVM.Parameters.K).lane.toBitVec = BitVec.ofNat 64 1 := rfl

/-- **The entry to the power, the table not covering `c`**: the segment gives up, the power
`1`. -/
theorem abandon_pw (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell) {st' : MachineState}
    (hm : Match (E0 k c ptr cell) wEntry.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 1436))
    (hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c ptr cell) = false)
    (hc2 : (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval (E0 k c ptr cell) = true) :
    At2 k c.m0 8 (Out c) NoH pw (PW c ptr cell) (gOf σOne (E0 k c ptr cell)) st' := by
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  obtain ⟨hfp, hcl, -, hns⟩ := nums H hh
  rw [kLt_eval hg.fp hg.cell hfp hcl] at hc2
  have hk : c.fp + cell < 268435456 := of_decide_eq_true hc2
  rw [cover_eval hg.fp hg.cell hfp hcl hk hg.ns hns] at hc1
  have hnc : ¬ (c.fp + cell) / 64 < c.s.mem.g.strides.size := of_decide_eq_false hc1
  have hcov : c.s.mem.g.covers (c.fp + cell) = false := by
    cases h : c.s.mem.g.covers (c.fp + cell)
    · rfl
    · exact absurd ((covers_iff _ _).1 h) hnc
  have hreg := E0_regions (k := k) (ptr := ptr) (cell := cell) H
  have hA := entry_at (k := k) H hh
  have hwf : (E0 k c ptr cell).WFRo := hA.wf
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  -- The walk wrote only the flag.
  have hlim : SameOutside c.m0.dmem st'.data.dmem (InRange (c.sa + 264#64) 1) := by
    refine (hm.sameOutside_within hwf (edgeOk2_lim ok_entryPw.1)).mono
      fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [limAbandon, List.mem_singleton] at hq
    subst hq
    rw [hreg] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have e : (c.sa + 264#64).toNat = c.sa.toNat + 264 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 264) (by unfold NoWrap at hnwS; omega)
    have hnw1 : NoWrap (c.sa + 264#64) 1 := by
      unfold NoWrap at hnwS ⊢; rw [e]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw1, e]
    dsimp only at h1 h2
    omega
  have hseg : ∀ a, InRange (c.sa + 264#64) 1 a → InRange c.sa segBytes a := fun a ha ↦
    inRange_of_off (o := 264) (k := 1) hnwS (by decide) ha
  have hk' := hm.kept_ro hwf
  have hflag : st'.data.dmem.get? (c.sa + 264#64) = some 1 := by
    have hb := hm.bytesAt_write (r := 1) (o := 264) (n := 1) (v := .lit 1)
      (b := c.sa) (sz := 272) (by rw [hreg]; rfl) (by decide) ok_entry_flag
    have := hb 0 (by simp)
    rw [show BitVec.ofNat 64 264 = 264#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] at this
    rw [this]
    simp only [List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero, Sym.eval]
    rfl
  have hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h
      c.s.abandon c.tb c.m0 st'.data :=
    SegStep.of_writes (X := InRange c.sa segBytes) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live hk' (hlim.mono fun a ha ↦ hseg a ha)
      (fun p hp ↦ .inl (.inl hp))
      (fun p hp ↦ H.on.held.notOwned p ⟨_, List.mem_cons_self, hp⟩)
      (fun l hl i hi hp ↦ H.on.held.got _ List.mem_cons_self l hl i hi hp)
      (H.on.held.abandon hk' hlim hflag) rfl
      fun p hp ↦ mapped_byte (H.on.held.mapped _ List.mem_cons_self) hp
  have hg' : Gh c ptr cell (gOf σOne (E0 k c ptr cell)) :=
    hg.over (B := entry) (by decide)
  refine hA.next (B := pw) (σ := σOne) (p := 5) (lim := limAbandon) hm hpc ok_entryPw.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by
      rw [show pw.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
      subst hq
      exact lk_bound H (Env.base_eq (by rw [regions_rs (k := k) rfl, hg'.lk]; rfl)))
    (fun a ha ↦ .inl (covered_all (σ := σOne) (ex := []) (fun _ _ ↦ rfl) ok_entryPw.2
      (ha.elim id False.elim)))
    ⟨hg', hm.df.trans H.on.df.df, by unfold maxCells; omega, ?_, ?_⟩
  · rw [growPow_uncovered hcov, lane_one]
    rfl
  · rw [growPow_uncovered hcov]
    exact ⟨c.σ, c.h, c.tb, hs⟩

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
