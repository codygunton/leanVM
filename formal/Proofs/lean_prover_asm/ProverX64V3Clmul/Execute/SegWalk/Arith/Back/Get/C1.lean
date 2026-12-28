module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.K3

/-!
# `MUL`'s `get(c)` (x86-64): the first own range

From `CE` (8551, `get(c)`'s entry): `k`'s lane 1 stored at `144(%rsp)`, the first own range's
tests on `c` (`48(%rsp)`, ghost 58); in it, its page's bound and its slot (`CO`), its cell (`CC`):
the quotient's entry (`XI`, kept or given up on); outside it, `CT`. And `to_XI`, a leaf at the
quotient's entry.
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

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {ha : Bool} {A : Cut2}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

theorem ac_lt (P : r.Pre) : r.ac < 2 ^ 32 := cells_lt P.pre.acLt

/-- **A leaf at the quotient's entry** (`XI`, 8641): `InvPre`. -/
theorem to_XI (hA : AtP k r A Q g st) {more : List (Nat × Nat)} (hAk : CutOk A more)
    (hg : r.Gh g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + XI.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A XI 2 S lim = true)
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (hQ : r.Gh (gOf σ (A.envAt k g st.data)) → rspOf st1.data = r.c.R →
      st1.data.df = st.data.df → reg st1.data .r12 = reg st.data .r12 →
      reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 → QXI r ha (gOf σ (A.envAt k g st.data)) st1.data) :
    Eventually ρ.tr (TG ρ k r ha) st1 :=
  .done _ (exitI (AtP.plain hA hAk XI_ok rfl hg hm hpc hok hσ hQ))

/-- **From `CE`**: the first own range's tests on `c`; the page's bound and the slot (`CO`), or
the bounds panic (dead: `ownPaged_page_lt`); outside, `CT`. -/
theorem from_CE (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CE (QCE r ha) g st)
    (hCO : ∀ {g' st'}, AtP k r CO (QCO r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hCT : ∀ {g' st'}, AtP k r CT (QCT r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hc := ac_lt P
  have he : (Sym.var 58).eval (CE.envAt k g st.data) = BitVec.ofNat 64 r.ac := hX.1.2
  have hB1 := Get.below_eval (seg_load (k := k) CE_ok.rs hg W.2.2.1) he (lt32_of_word4 W.2.2.1) hc
  have hP1 := Get.past_eval (seg_load (k := k) CE_ok.rs hg W.2.2.2.1) he (lt32_of_word4 W.2.2.2.1) hc
  have hn := nat_lt_of_wordAt8 W.2.1
  have hpage := Get.page_eval he (seg_load (k := k) CE_ok.rs hg W.2.1) hc hn
  have hpage' : (SBool.not (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 58))
      (.lit 16)) (.load 1 80 8))).eval (CE.envAt k g st.data) = decide (r.c.n ≤ r.ac / 65536) := by
    simp only [SBool.eval] at hpage ⊢; rw [hpage, pageCells_eq]
    by_cases h : r.ac / 65536 < r.c.n
    · simp [h, show ¬ r.c.n ≤ r.ac / 65536 by omega]
    · simp [h, show r.c.n ≤ r.ac / 65536 by omega]
  have hpt : (Sym.load 1 72 8).eval (CE.envAt k g st.data) = r.c.pgt := by
    rw [seg_load CE_ok.rs hg W.1, ofNat_toNat]
  have hX' : ∀ {σ : List (Nat × Sym)}, σ.lookup 64 = none → σ.lookup 58 = none →
      σ.lookup 80 = none → σ.lookup 81 = none → σ.lookup 82 = none →
      GXC r ha (gOf σ (CE.envAt k g st.data)) :=
    fun h64 h58 h80 h81 h82 ↦ hX.of (gOf_var h64) (gOf_var h58) (gOf_var h80) (gOf_var h81)
      (gOf_var h82)
  have toCT : ∀ {st1 : MachineState} {S : SState}, Match (CE.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + CT.i) → edgeOk2 [] CE CT 2 S limK1 = true →
      inRange (s1 r ha).seg.own.1 r.ac = false → Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S hm hpc hok hout
    exact hCT (AtP.plain hA CE_ok CT_ok rfl hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      fun hg' hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm)
        (leaf_back P hA CE_ok hg hm (edgeOk2_writes hok) (by decide)) hr (hdf.trans M.df) h12
          hbp h15,
        hout, hX' rfl rfl rfl rfl rfl⟩)
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wCE ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc', hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hB1, hP1, hpage', decide_eq_true_eq,
    decide_eq_false_iff_not, and_true] at hc'
  · exact toCT hm hpc ok_CE_CT.1 (by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
  · exact toCT hm hpc ok_CE_CT.2 (by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have hin : inRange (s1 r ha).seg.own.1 r.ac = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact absurd (ownPaged_page_lt (ownPaged_of_own M.ownPaged M.own) (t := r.ac)
      (by simp [SegMem.own, hin])) (by simp only [pageCells]; omega)
  · obtain ⟨hi, h2, h1'⟩ := hc'
    have hi : r.ac / 65536 < r.c.n := by omega
    have hin : inRange (s1 r ha).seg.own.1 r.ac = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hown : (s1 r ha).own r.ac = true := by simp [SegMem.own, hin]
    have hsame := leaf_back P hA CE_ok hg hm (edgeOk2_writes ok_CE_CO) (by decide)
    have h60 : gOf [(60, slotG 58)] (CE.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) := slotAt_eval (e := .var 58) he hc hpt
    have hg' : r.Gh (gOf [(60, slotG 58)] (CE.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    have h58 : gOf [(60, slotG 58)] (CE.envAt k g st.data) 58 = BitVec.ofNat 64 r.ac :=
      (gOf_var rfl).trans hX.1.2
    have hpt' : (Sym.load 1 72 8).eval (CO.envAt k (gOf [(60, slotG 58)] (CE.envAt k g st.data))
        st1.data) = r.c.pgt := by
      obtain ⟨σ2, h2, tb2, H2, -⟩ := M.held
      rw [seg_load CO_ok.rs hg' (seg_word_kept (o := 72) (n := 8) P M hsame (by decide)
        (segWords H2).1), ofNat_toNat]
    refine hCO (AtP.toNew hA CE_ok CO_ok hg hm hpc ok_CE_CO ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slotG_alias rfl rfl h58 hc hpt' h60)
      fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) hsame hr
        (hdf.trans M.df) h12 hbp h15, hown, hi, h60, hX' rfl rfl rfl rfl rfl⟩)

/-- **From `CO`**: the page's pointer, the cell (`CC`). -/
theorem from_CO (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CO (QCO r ha) g st)
    (hCC : ∀ {g' st'}, AtP k r CC (QCC r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hown, hi, h60, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, -, -⟩ := slot_own H hown hi
  have hc := ac_lt P
  have hptr : (Sym.load 2 0 8).eval (CO.envAt k g st.data) = r.c.pg (r.ac / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.ac / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 CO_ok.rs) hw, ofNat_toNat]
  have hcell : (cellA 58).eval (CO.envAt k g st.data) = cellAddr r.c.pg r.ac :=
    (cellA_eval hptr hX.1.2 (by omega)).trans (cellAddr_eq _ _).symm
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wCO ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm (edgeOk2_writes ok_CO_CC)
  have hg' : r.Gh (gOf (σcell 58) (CO.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf (σcell 58) (CO.envAt k g st.data) 63 = cellAddr r.c.pg r.ac := hcell
  have h71 : gOf (σcell 58) (CO.envAt k g st.data) 71 = r.c.pg (r.ac / 65536) := hptr
  have h58 : gOf (σcell 58) (CO.envAt k g st.data) 58 = BitVec.ofNat 64 r.ac :=
    (gOf_var rfl).trans hX.1.2
  exact hCC (AtP.toNew hA CO_ok CC_ok hg hm hpc ok_CO_CC ⟨rfl, rfl, rfl, rfl⟩ h63
    (cell_region H hF hi) (cellAl_alias rfl rfl h58 (by omega) h71 (by rw [h63, cellAddr_eq]))
    fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
      (hdf.trans M.df) h12 hbp h15, hown, hi, h63,
      hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)

/-- **From `CC`**: the cell's state decides; linked, the segment given up on. `c`'s lanes
stored; the quotient's entry. -/
theorem from_CC (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CC (QCC r ha) g st) :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hown, hi, h63, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hi
  have hb2 : (CC.envAt k g st.data).base 2 = cellAddr r.c.pg r.ac := (base2 CC_ok.rs).trans h63
  obtain ⟨l0, l1, l2, hst⟩ := cell_lanes hb2 hcell
  have hobs := observe_own (s := s1 r ha) hown
  rw [← slot_own_fst hown] at hobs
  have hL : GXL ((s1 r ha).slot r.ac).1.word 83 (gOf σc (CC.envAt k g st.data)) := ⟨l0, l1, l2⟩
  have hXc : GXC r ha (gOf σc (CC.envAt k g st.data)) :=
    hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)
  refine At2.walkE Y.ok hp hA (Y.cut_own (Y.ranges.trans (SegMem.observe_ranges _ _)) hg rfl hown hi h63) wCC ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  · -- linked: given up on
    have h0 : (SBool.cmp .eq .W8 (.load 2 28 1) (.lit 1)).eval (CC.envAt k g st.data) = true := hc.1
    rw [Get.st1b_eval hst] at h0
    have hlk : ((s1 r ha).slot r.ac).1.state = .linked := of_decide_eq_true h0
    simp only [hlk, ↓reduceIte] at hobs
    have hs2 : s2 r ha = (s1 r ha).abandon := by rw [s2, hobs]
    have hv2 : vc r ha = ((s1 r ha).slot r.ac).1.word := by rw [vc, hobs]
    exact to_XI hA CC_ok hg hm hpc ok_CC_XI.1 ⟨rfl, rfl, rfl, rfl⟩ fun hg' hr hdf h12 hbp h15 ↦
      ⟨hg', hs2 ▸ MulMid.abandon P.op M (leaf_kept' hA hm)
        (leaf_mem P hA CC_ok hg hm (edgeOk2_writes ok_CC_XI.1) (by decide))
        (flag_byte CC_ok.rs hg hm wr_ab.2.2.2.1) hr (hdf.trans M.df) h12 hbp h15, hXc, hv2 ▸ hL⟩
  · -- not linked: kept
    have h0 : (SBool.cmp .eq .W8 (.load 2 28 1) (.lit 1)).eval (CC.envAt k g st.data) = false :=
      hc.1
    rw [Get.st1b_eval hst] at h0
    have hlk : ¬ ((s1 r ha).slot r.ac).1.state = .linked := of_decide_eq_false h0
    simp only [hlk, ↓reduceIte] at hobs
    have hs2 : s2 r ha = s1 r ha := by rw [s2, hobs]
    have hv2 : vc r ha = ((s1 r ha).slot r.ac).1.word := by rw [vc, hobs]
    exact to_XI hA CC_ok hg hm hpc ok_CC_XI.2 ⟨rfl, rfl, rfl, rfl⟩ fun hg' hr hdf h12 hbp h15 ↦
      ⟨hg', hs2 ▸ MulMid.frame P.op M (leaf_kept' hA hm)
        (leaf_back P hA CC_ok hg hm (edgeOk2_writes ok_CC_XI.2) (by decide)) hr (hdf.trans M.df)
        h12 hbp h15, hXc, hv2 ▸ hL⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
