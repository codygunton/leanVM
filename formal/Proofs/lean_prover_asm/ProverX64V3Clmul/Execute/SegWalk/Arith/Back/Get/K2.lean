module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.K1

/-!
# `MUL`'s `get(k)` (x86-64): the second own range, `Segment::over`

From `KA` (7737, `k` outside the first own range): R14B the second range's test; in it, its page's
bound and its slot (`KS`), then the cell (`KV`); outside, `Segment::over(k)` (`KR`), then the cell
(`KV`).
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

/-- **From `KA`**: R14B the second range's test; in it, the page's bound and the slot (`KS`) or
the bounds panic (dead: `ownPaged_page_lt`); outside, `Segment::over` (`KR`). -/
theorem from_KA (Y : r.Run ρ) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S) (P : r.Pre)
    (hA : AtP k r KA (QKA r ha) g st)
    (hKS : ∀ {g' st'}, AtP k r KS (QKS r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hKR : ∀ {g' st'}, AtP k r KR (QKR r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hout1, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hc := kc_lt r ha P.pre.aaLt P.pre.abLt
  have he : (Sym.var 75).eval (KA.envAt k g st.data) = BitVec.ofNat 64 (kc r ha) := hX.2
  obtain ⟨hlo, hhi, hlo', hhi'⟩ := own2_loads (k := k) KA_ok hg M
  have hown := own_eq (s := r.s) hout1
  have hbl := Get.own2_eval (x := .reg .r14) (y := .reg .rax) hlo hhi he hlo' hhi' hc
  rw [← hown] at hbl
  have hblow := Get.own2B_low (x := .reg .r14) (y := .reg .rax) hlo hhi he hlo' hhi' hc
  rw [← hown] at hblow
  have hn := nat_lt_of_wordAt8 W.2.1
  have hpage := Get.page_eval he (seg_load (k := k) KA_ok.rs hg W.2.1) hc hn
  have hpage' : (SBool.not (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 75))
      (.lit 16)) (.load 1 80 8))).eval (KA.envAt k g st.data) =
      decide (r.c.n ≤ kc r ha / 65536) := by
    simp only [SBool.eval] at hpage ⊢; rw [hpage, pageCells_eq]
    by_cases h : kc r ha / 65536 < r.c.n
    · simp [h, show ¬ r.c.n ≤ kc r ha / 65536 by omega]
    · simp [h, show r.c.n ≤ kc r ha / 65536 by omega]
  have hpt : (Sym.load 1 72 8).eval (KA.envAt k g st.data) = r.c.pgt := by
    rw [seg_load KA_ok.rs hg W.1, ofNat_toNat]
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wKA ⟨trivial, trivial, rfl, trivial⟩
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
    have hi : kc r ha / 65536 < r.c.n := by omega
    have hsame := leaf_none hA hm (edgeOk2_writes ok_KA_KS)
    have hg' : r.Gh (gOf [(65, ownK), (60, slotG 75)] (KA.envAt k g st.data)) :=
      gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    have h60 : gOf [(65, ownK), (60, slotG 75)] (KA.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (kc r ha / 65536)) :=
      slotAt_eval (e := .var 75) he hc hpt
    have h75 : gOf [(65, ownK), (60, slotG 75)] (KA.envAt k g st.data) 75 =
        BitVec.ofNat 64 (kc r ha) := (gOf_var rfl).trans hX.2
    refine hKS (AtP.toNew hA KA_ok KS_ok hg hm hpc ok_KA_KS ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slotG_alias rfl rfl h75 hc (pt_load KS_ok hg' M hsame) h60)
      fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
        (hdf.trans M.df) h12 hbp h15, ho, hi, h60, ?_,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)
    show low .W8 (ownK.eval (KA.envAt k g st.data)) = 0#8
    rw [ownK, hblow, ho]; rfl
  · -- not own: `Segment::over`
    have ho : r.s.own (kc r ha) = false := hc'
    have hok := ok_KA_KR.1
    have hk := call_keep wKA.S1 List.mem_cons_self
    have hsi : u32Arg st1.data .rsi = kc r ha :=
      ObsAB.u32_of_lo hc ((hm.regs .rsi _ ok_KA_KR.2.2.2).trans (by
        show UnOp.apply .trunc .W32 (g 75) = _
        rw [hX.2, Get.trunc32 hc]))
    exact AtP.callOver Y (.refl _) hO P hA KA_ok KR_ok hg M hm hpc hok ⟨rfl, rfl, rfl, rfl⟩ (by decide)
      ok_KA_KR.2.1 hk.1 hk.2.1 hk.2.2 ok_KA_KR.2.2.1 ho hsi rfl
      (fun st2 hB ↦ hKR (hB.withQ ⟨hB.p, by rw [gC_sv (by decide) rfl, ownK, hblow, ho]; rfl, ho,
        hX.of (gC_var (by decide) rfl) (gC_var (by decide) rfl) (gC_var (by decide) rfl)⟩))
      fun st2 h ↦ .done _ (.inr (.inr h))

/-- **From `KS`**: the page's pointer, the cell (`KV`). -/
theorem from_KS (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KS (QKS r ha) g st)
    (hKV : ∀ {g' st'}, AtP k r KV (QKV r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hown, hi, h60, hbl, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, hcell, hsl⟩ := slot_own H hown hi
  have hc := kc_lt r ha P.pre.aaLt P.pre.abLt
  have hptr : (Sym.load 2 0 8).eval (KS.envAt k g st.data) = r.c.pg (kc r ha / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8
        (r.c.pg (kc r ha / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 KS_ok.rs) hw, ofNat_toNat]
  have hca : (Sym.bin .add .W64 (.load 2 0 8) offK).eval (KS.envAt k g st.data) =
      cellAddr r.c.pg (kc r ha) := by
    show BinOp.apply .add .W64 _ _ = _
    rw [hptr, offK_eval (env := KS.envAt k g st.data) hX.2 hc, cellAddr_eq]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wKS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm (edgeOk2_writes ok_KS_KV)
  have hs1 : (r.s.slot (kc r ha)).2 = r.s := hsl
  refine hKV (AtP.toNew hA KS_ok KV_ok hg hm hpc ok_KS_KV ⟨rfl, rfl, rfl, rfl⟩ hca
    (cell_region H hF hi) (no_alias rfl) fun hr hdf h12 hbp h15 ↦
      ⟨⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, .inl ⟨hown, hi, hca⟩⟩,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)
  · rw [hs1]
    exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15
  · show CellAt _ ((Sym.bin .add .W64 (.load 2 0 8) offK).eval (KS.envAt k g st.data)) _
    rw [hca]
    exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
  · show low .W8 (g 65) = _
    rw [hbl, hown]; rfl

/-- **From `KR`**: the cell (`KV`). -/
theorem from_KR (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KR (QKR r ha) g st)
    (hKV : ∀ {g' st'}, AtP k r KV (QKV r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  have hQ : QKR r ha g st.data := hA.p
  obtain ⟨hQO, hbl, ho, hX⟩ := hQ
  obtain ⟨hg, M, -, hcell, hcl⟩ := hQO
  refine At2.walkE Y.ok hp hA (Y.cut_cell Y.ranges hg rfl hcl) wKR ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm (edgeOk2_writes ok_KR_KV)
  have hg' : r.Gh (gOf [] (KR.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf [] (KR.envAt k g st.data) 63 = g 63 := gOf_var rfl
  have h65 : gOf [] (KR.envAt k g st.data) 65 = g 65 := gOf_var rfl
  have hfr := fresh_le (B := KV) (d := st1.data) (g' := gOf [] (KR.envAt k g st.data))
    (p := 3) (by decide)
  exact hKV (AtP.step (B := KV) (Q' := QKV r ha) (σ := []) (p := 3) hA hm hpc ok_KR_KV KR_ok
    KV_ok hfr (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦
      ⟨⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12
        hbp h15,
        by rw [h63]; exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _,
        by rw [h65, ho]; exact hbl, h63 ▸ hcl.of_same hsame⟩, hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
