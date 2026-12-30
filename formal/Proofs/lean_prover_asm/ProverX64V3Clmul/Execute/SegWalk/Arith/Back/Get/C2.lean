module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.C1

/-!
# `MUL`'s `get(c)` (x86-64): the second own range, `Segment::over`

From `CT` (8573, `c` outside the first own range): BL the second range's test; in it, its page's
bound and its slot (`CS`), then the cell (`CV`); outside, `Segment::over(c)` (`CR`), then the cell
(`CV`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM.Parameters
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)
open ObsAB hiding jt panicI low8_merge call_keep wr_ev wr_ab

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {ha : Bool} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `CT`**: BL the second range's test; in it, the page's bound and the slot (`CS`) or
the bounds panic (dead: `ownPaged_page_lt`); outside, `Segment::over` (`CR`). -/
theorem from_CT (Y : r.Run ρ) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S) (P : r.Pre)
    (hA : AtP k r CT (QCT r ha) g st)
    (hCS : ∀ {g' st'}, AtP k r CS (QCS r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hCR : ∀ {g' st'}, AtP k r CR (QCR r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hout1, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hc := ac_lt P
  have he : (Sym.var 58).eval (CT.envAt k g st.data) = BitVec.ofNat 64 r.ac := hX.1.2
  obtain ⟨hlo, hhi, hlo', hhi'⟩ := own2_loads (k := k) CT_ok hg M
  have hown := own_eq (s := s1 r ha) hout1
  have hbl := Get.own2_eval (x := .reg .rbx) (y := .reg .rax) hlo hhi he hlo' hhi' hc
  rw [← hown] at hbl
  have hblow := Get.own2B_low (x := .reg .rbx) (y := .reg .rax) hlo hhi he hlo' hhi' hc
  rw [← hown] at hblow
  have hn := nat_lt_of_wordAt8 W.2.1
  have hpage := Get.page_eval he (seg_load (k := k) CT_ok.rs hg W.2.1) hc hn
  have hpage' : (SBool.not (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 58))
      (.lit 16)) (.load 1 80 8))).eval (CT.envAt k g st.data) = decide (r.c.n ≤ r.ac / 65536) := by
    simp only [SBool.eval] at hpage ⊢; rw [hpage, pageCells_eq]
    by_cases h : r.ac / 65536 < r.c.n
    · simp [h, show ¬ r.c.n ≤ r.ac / 65536 by omega]
    · simp [h, show r.c.n ≤ r.ac / 65536 by omega]
  have hpt : (Sym.load 1 72 8).eval (CT.envAt k g st.data) = r.c.pgt := by
    rw [seg_load CT_ok.rs hg W.1, ofNat_toNat]
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wCT ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc', hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hbl, hpage', decide_eq_true_eq, decide_eq_false_iff_not,
    and_true] at hc'
  · -- own, the page past the table: dead, an own cell's page is one of the `n`
    obtain ⟨hi, ho⟩ := hc'
    exact absurd (ownPaged_page_lt (ownPaged_of_own M.ownPaged M.own) ho)
      (by simp only [pageCells]; omega)
  · -- own, the page in range: its slot
    obtain ⟨hi, ho⟩ := hc'
    have hi : r.ac / 65536 < r.c.n := by omega
    have hsame := leaf_none hA hm (edgeOk2_writes ok_CT_CS)
    have hg' : r.Gh (gOf [(65, ownC), (60, slotG 58)] (CT.envAt k g st.data)) :=
      gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    have h60 : gOf [(65, ownC), (60, slotG 58)] (CT.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) :=
      slotAt_eval (e := .var 58) he hc hpt
    have h58 : gOf [(65, ownC), (60, slotG 58)] (CT.envAt k g st.data) 58 =
        BitVec.ofNat 64 r.ac := (gOf_var rfl).trans hX.1.2
    refine hCS (AtP.toNew hA CT_ok CS_ok hg hm hpc ok_CT_CS ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slotG_alias rfl rfl h58 hc (pt_load CS_ok hg' M hsame) h60)
      fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
        (hdf.trans M.df) h12 hbp h15, ho, hi, h60, ?_,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)
    show low .W8 (ownC.eval (CT.envAt k g st.data)) = 0#8
    rw [ownC, hblow, ho]; rfl
  · -- not own: `Segment::over`
    have ho : (s1 r ha).own r.ac = false := hc'
    have hk := call_keep wCT.S1 (by simp)
    have hsi : u32Arg st1.data .rsi = r.ac :=
      ObsAB.u32_of_lo hc ((hm.regs .rsi _ ok_CT_CR.2.2.2).trans hX.1.2)
    exact AtP.callOver Y (SegMem.observe_ranges _ _) hO P hA CT_ok CR_ok hg M hm hpc ok_CT_CR.1 ⟨rfl, rfl, rfl, rfl⟩ (by decide)
      ok_CT_CR.2.1 hk.1 hk.2.1 hk.2.2 ok_CT_CR.2.2.1 ho hsi rfl
      (fun st2 hB ↦ hCR (hB.withQ ⟨hB.p, by rw [gC_sv (by decide) rfl, ownC, hblow, ho]; rfl, ho,
        hX.of (gC_var (by decide) rfl) (gC_var (by decide) rfl) (gC_var (by decide) rfl)
          (gC_var (by decide) rfl) (gC_var (by decide) rfl)⟩))
      fun st2 h ↦ .done _ (.inr (.inr h))

/-- **From `CS`**: the page's pointer, the cell (`CV`). -/
theorem from_CS (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CS (QCS r ha) g st)
    (hCV : ∀ {g' st'}, AtP k r CV (QCV r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hown, hi, h60, hbl, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, hcell, hsl⟩ := slot_own H hown hi
  have hc := ac_lt P
  have hptr : (Sym.load 2 0 8).eval (CS.envAt k g st.data) = r.c.pg (r.ac / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.ac / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 CS_ok.rs) hw, ofNat_toNat]
  have hca : (cellA 58).eval (CS.envAt k g st.data) = cellAddr r.c.pg r.ac :=
    (cellA_eval hptr hX.1.2 (by omega)).trans (cellAddr_eq _ _).symm
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wCS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm (edgeOk2_writes ok_CS_CV)
  refine hCV (AtP.toNew hA CS_ok CV_ok hg hm hpc ok_CS_CV ⟨rfl, rfl, rfl, rfl⟩ hca
    (cell_region H hF hi) (no_alias rfl) fun hr hdf h12 hbp h15 ↦
      ⟨⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, .inl ⟨hown, hi, hca⟩⟩,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)
  · rw [hsl]
    exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15
  · show CellAt _ ((cellA 58).eval (CS.envAt k g st.data)) _
    rw [hca]
    exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
  · show low .W8 (g 65) = _
    rw [hbl, hown]; rfl

/-- **From `CR`**: the cell (`CV`). -/
theorem from_CR (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CR (QCR r ha) g st)
    (hCV : ∀ {g' st'}, AtP k r CV (QCV r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  have hQ : QCR r ha g st.data := hA.p
  obtain ⟨hQO, hbl, ho, hX⟩ := hQ
  obtain ⟨hg, M, -, hcell, hcl⟩ := hQO
  refine At2.walkE Y.ok hp hA (Y.cut_cell (Y.ranges.trans (SegMem.observe_ranges _ _)) hg rfl hcl) wCR ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm (edgeOk2_writes ok_CR_CV)
  have hg' : r.Gh (gOf [] (CR.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf [] (CR.envAt k g st.data) 63 = g 63 := gOf_var rfl
  have h65 : gOf [] (CR.envAt k g st.data) 65 = g 65 := gOf_var rfl
  have hfr := fresh_le (B := CV) (d := st1.data) (g' := gOf [] (CR.envAt k g st.data))
    (p := 3) (by decide)
  exact hCV (AtP.step (B := CV) (Q' := QCV r ha) (σ := []) (p := 3) hA hm hpc ok_CR_CV CR_ok
    CV_ok hfr (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦
      ⟨⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12
        hbp h15,
        by rw [h63]; exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _,
        by rw [h65, ho]; exact hbl, h63 ▸ hcl.of_same hsame⟩,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
