module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.B5

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(b)` from `J`

From `J` (7620): `a`'s code stored at `64(%rsp)`, `b`'s own ranges' tests: the first range's slot
(`PB1`), the second's (`PB2`), `Segment::over` (`OB`); the bounds panic is dead (`ownPaged_page_lt`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `J`**: `b`'s own ranges' tests. -/
theorem from_J (Y : r.Run ρ) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S) (P : r.Pre)
    (hA : AtP k r J (QJ r) g st)
    (hPB1 : ∀ {g' st'}, AtP k r PB1 (QPB r) g' st' → Eventually ρ.tr (TX ρ k r) st')
    (hPB2 : ∀ {g' st'}, AtP k r PB2 (QPB2 r) g' st' → Eventually ρ.tr (TX ρ k r) st')
    (hOB : ∀ {g' st'}, AtP k r OB (QOB r) g' st' → Eventually ρ.tr (TX ρ k r) st') :
    Eventually ρ.tr (TX ρ k r) st := by
  obtain ⟨hg, M, hX⟩ := hA.p
  have hX' : XJ r g := hX
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hx : Lo32 ((J.envAt k g st.data).vars 7) r.ab := lo_ab P hA
  obtain ⟨hlo, hhi, hlo', hhi'⟩ := own2_loads (k := k) J_ok hg M
  set o2 := (decide ((r.s.observe r.aa).2.seg.own.2.1 ≤ r.ab) && decide (r.ab < (r.s.observe r.aa).2.seg.own.2.2)) with ho2
  have hbl : (SBool.not (.cmp .eq .W8 (blS 7 (.var 64)) (.lit 1))).eval (J.envAt k g st.data) =
      o2 := bl_eval hx (.var 64) hlo hhi hlo' hhi'
  simp only [blS, bitS] at hbl
  have hblow := bl_low hx (.var 64) hlo hhi hlo' hhi'
  rw [← ho2] at hblow
  have hB1 := above32 hx (seg_load (k := k) J_ok.rs hg W.2.2.1) (lt32_of_word4 W.2.2.1)
  have hP1 := atLeast32 hx (seg_load (k := k) J_ok.rs hg W.2.2.2.1) (lt32_of_word4 W.2.2.2.1)
  have hn := nat_lt_of_wordAt8 W.2.1
  have hpage := pageLt_eval hx (seg_load (k := k) (A := J) J_ok.rs hg W.2.1) hn
  have hpage' : (SBool.not (SBool.cmp .ult .W64 (hiS 7) (.load 1 80 8))).eval
      (J.envAt k g st.data) = decide (r.c.n ≤ r.ab / 65536) := by
    simp only [SBool.eval] at hpage ⊢; rw [hpage]
    by_cases h : r.ab / 65536 < r.c.n
    · simp [h, show ¬ r.c.n ≤ r.ab / 65536 by omega]
    · simp [h, show r.c.n ≤ r.ab / 65536 by omega]
  simp only [hiS, lo32] at hpage'
  have hpt : (Sym.load 1 72 8).eval (J.envAt k g st.data) = r.c.pgt := by
    rw [seg_load J_ok.rs hg W.1, ofNat_toNat]
  have hown2 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false → (r.s.observe r.aa).2.own r.ab = o2 := own_eq
  have hown1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = true → (r.s.observe r.aa).2.own r.ab = true := fun h ↦ by
    simp [SegMem.own, h]
  -- A leaf's memory: changed only at `64(%rsp)`.
  have hsJ : ∀ {st1 : MachineState} {S : SState}, Match (J.envAt k g st.data) S st1.data →
      writesWithin S limJ = true → SameOutside st.data.dmem st1.data.dmem (backW r.c) :=
    fun hm hw p hp ↦ leaf_same hA hm hw p fun h ↦ hp (lim_backW P hg J_ok.rs (by decide) h)
  have toPB2 : ∀ {st1 : MachineState}, Match (J.envAt k g st.data) wJ.S1 st1.data →
      st1.pc = Host.addrOf (k + PB2.i) → r.ab / 65536 < r.c.n → (r.s.observe r.aa).2.own r.ab = true →
      o2 = true → Eventually ρ.tr (TX ρ k r) st1 := by
    intro st1 hm hpc hi ho h2
    have h60 : gOf ((65, blS 7 (.var 64)) :: σslot 7) (J.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.ab / 65536)) := slotS_eval hx hpt
    refine hPB2 (AtP.toNew hA J_ok PB2_ok hg hm hpc ok_J_PB2.1 ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slot_alias rfl rfl (by rw [gOf_var rfl]; exact hx) hpt h60)
      fun hr hdf h12 hbp h15 ↦ ⟨⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩,
        MulMid.frame P.op M (leaf_kept' hA hm) (hsJ hm wr_J.2.1) hr (hdf.trans M.df) h12 hbp h15,
        ho, hi, h60, xj_of rfl hX'⟩, ?_⟩)
    show low .W8 ((blS 7 (.var 64)).eval (J.envAt k g st.data)) = 0#8
    rw [hblow, h2]; rfl
  have toOB : ∀ {st1 : MachineState}, Match (J.envAt k g st.data) wJ.S2 st1.data →
      Stop.Ok (J.envAt k g st.data) k st1
        (.call ProverX64V3Clmul.Execute.SegWalk.overLabel OB.i) →
      (r.s.observe r.aa).2.own r.ab = false → o2 = false → Eventually ρ.tr (TX ρ k r) st1 := by
    intro st1 hm hpc ho h2
    have hok := ok_J_OB.1
    have hrsp := ok_J_OB.2.2.1
    have hrdi := ok_J_OB.2.2.2.1
    have hrsi := ok_J_OB.2.2.2.2
    have hk := call_keep wJ.S2 (by simp)
    have hsi : u32Arg st1.data .rsi = r.ab :=
      u32_of_lo hx.lt ((hm.regs .rsi _ hrsi).trans (trunc32_eval hx))
    exact AtP.callOver Y (SegMem.observe_ranges _ _) hO P hA J_ok OB_ok hg M hm hpc hok ⟨rfl, rfl, rfl, rfl⟩ (by decide)
      hrsp hk.1 hk.2.1 hk.2.2 hrdi ho hsi rfl
      (fun st2 hB ↦ hOB (hB.withQ ⟨hB.p, by rw [gC_sv (by decide) rfl, hblow, h2]; rfl, ho, by
        unfold XJ; rw [gC_var (by decide) rfl]; exact hX'⟩))
      fun st2 h ↦ .done _ (.inr (.inr h))
  -- The page past the table: dead, an own cell's page is one of the `n`.
  have hpo := ownPaged_of_own M.ownPaged M.own
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wJ ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hbl, hB1, hP1, hpage', decide_eq_true_eq,
    decide_eq_false_iff_not, and_true] at hc
  · obtain ⟨hi, h2, hb⟩ := hc
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact absurd (ownPaged_page_lt hpo ((hown2 hr1).trans h2)) (by simp only [pageCells]; omega)
  · obtain ⟨hi, h2, hb⟩ := hc
    have hi : r.ab / 65536 < r.c.n := by omega
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toPB2 hm hpc hi ((hown2 hr1).trans h2) h2
  · obtain ⟨h2, hb⟩ := hc
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toOB hm hpc ((hown2 hr1).trans h2) h2
  · obtain ⟨hi, h2, hpst, hb⟩ := hc
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact absurd (ownPaged_page_lt hpo ((hown2 hr1).trans h2)) (by simp only [pageCells]; omega)
  · obtain ⟨hi, h2, hpst, hb⟩ := hc
    have hi : r.ab / 65536 < r.c.n := by omega
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toPB2 hm hpc hi ((hown2 hr1).trans h2) h2
  · obtain ⟨h2, hpst, hb⟩ := hc
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toOB hm hpc ((hown2 hr1).trans h2) h2
  · obtain ⟨hi, hpst, hb⟩ := hc
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact absurd (ownPaged_page_lt hpo (hown1 hr1)) (by simp only [pageCells]; omega)
  · obtain ⟨hi, hpst, hb⟩ := hc
    have hi : r.ab / 65536 < r.c.n := by omega
    have hr1 : inRange (r.s.observe r.aa).2.seg.own.1 r.ab = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have h60 : gOf (σslot 7) (J.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.ab / 65536)) := slotS_eval hx hpt
    exact hPB1 (AtP.toNew hA J_ok PB1_ok hg hm hpc ok_J_PB1.1 ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slot_alias rfl rfl (by rw [gOf_var rfl]; exact hx) hpt h60)
      fun hr hdf h12 hbp h15 ↦ ⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩,
        MulMid.frame P.op M (leaf_kept' hA hm) (hsJ hm wr_J.2.2.2) hr (hdf.trans M.df) h12 hbp h15,
        hown1 hr1, hi, h60, xj_of rfl hX'⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
