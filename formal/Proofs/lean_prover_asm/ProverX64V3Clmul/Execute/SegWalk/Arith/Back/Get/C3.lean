module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.C2

/-!
# `MUL`'s `get(c)` (x86-64): the cell's state, the event

From `CV` (8593, `QCV`), `observe(c)`'s decision on the cell's state (`observe_eq`): kept, given
up on, or an `Unwritten` event (`CG0`, `CGS`, after `grow_one` if the events are full); `c`'s
lanes stored at `160(%rsp)`, `168(%rsp)`, `472(%rsp)`; then the quotient's entry (`XI`).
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

/-- **From `CV`**: the cell's state decides. -/
theorem from_CV (Y : r.Run ρ) (hp : Placed code k) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align r.c.rt r.c.S)
    (P : r.Pre) (hA : AtP k r CV (QCV r ha) g st)
    (hCG0 : ∀ {g' st'}, (s1 r ha).observe r.ac = (((s1 r ha).slot r.ac).1,
        ((s1 r ha).slot r.ac).2.event (.unwritten r.ac)) →
      AtP k r CG0 (QCG0 r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨⟨hg, M, hcell, hbl, hIn⟩, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, -, -, -, -, -, hn1, hn2, hcap, -, hsz, hle⟩ := segWords H
  have hc := ac_lt P
  have hx : Lo32 ((CV.envAt k g st.data).vars 58) r.ac := by
    show Lo32 (g 58) _; rw [hX.1.2]; exact Lo32.ofNat hc
  set t := ((s1 r ha).slot r.ac).2 with ht
  set cl := ((s1 r ha).slot r.ac).1 with hcl
  obtain ⟨l0, l1, l2, hst⟩ := cell_lanes (base2 CV_ok.rs) hcell
  have hU := Get.st0_eval (x := Sym.load 2 28 1) hst
  have hL := Get.st1_eval (x := Sym.load 2 28 1) hst
  have hO := blv_eval (env := CV.envAt k g st.data) (j := 65) (f := !((s1 r ha).own r.ac)) hbl
  rw [Bool.not_not] at hO
  have hszW : (Sym.load 1 16 8).eval (CV.envAt k g st.data) =
      BitVec.ofNat 64 t.seg.events.size := seg_load CV_ok.rs hg hsz
  have hcapW : (Sym.load 1 0 8).eval (CV.envAt k g st.data) =
      BitVec.ofNat 64 h1.x.events.cap.toNat :=
    seg_load (off := 0) CV_ok.rs hg (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
  have hFl : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).eval (CV.envAt k g st.data) =
      decide (t.seg.events.size = h1.x.events.cap.toNat) :=
    Get.cap_eval hszW hcapW (lt_of_le_of_lt hle h1.x.events.cap.isLt) h1.x.events.cap.isLt
  have hFn : (SBool.not (.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (CV.envAt k g st.data) =
      !decide (t.seg.events.size = h1.x.events.cap.toNat) := by
    simp only [SBool.eval] at hFl ⊢; rw [hFl]
  have hB := above32 hx (seg_load (k := k) CV_ok.rs hg hn1) (lt32_of_word4 hn1)
  have hP := atLeast32 hx (seg_load (k := k) CV_ok.rs hg hn2) (lt32_of_word4 hn2)
  have hLc : GXL cl.word 83 (gOf σc (CV.envAt k g st.data)) := ⟨l0, l1, l2⟩
  have hXc : GXC r ha (gOf σc (CV.envAt k g st.data)) :=
    hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)
  -- the leaves to `XI`: `c`'s lanes stored
  have toXI : ∀ {st1 : MachineState} {S : SState} {lim : List (Nat × Nat × Nat)} {t' : SegMem GPow},
      Match (CV.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + XI.i) →
      edgeOk2 σc CV XI 2 S lim = true → (s1 r ha).observe r.ac = (cl, t') →
      (rspOf st1.data = r.c.R → st1.data.df = st.data.df →
        reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
        reg st1.data .r15 = reg st.data .r15 →
        MulMid r.c r.aa r.ab r.ac t' st1.data) → Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S lim t' hm hpc hok hobs hM
    have hs2 : s2 r ha = t' := by rw [s2, hobs]
    have hv2 : vc r ha = cl.word := by rw [vc, hobs]
    exact to_XI hA CV_ok hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩ fun hg' hr hdf h12 hbp h15 ↦
      ⟨hg', hs2 ▸ hM hr hdf h12 hbp h15, hXc, hv2 ▸ hLc⟩
  -- the direct pushes' room
  have toCG0 : ∀ {st1 : MachineState} {S : SState}, Match (CV.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + CG0.i) →
      edgeOk2 (σc ++ [(66, .load 1 16 8)]) CV CG0 2 S limCL = true →
      t.seg.events.size ≠ h1.x.events.cap.toNat →
      (s1 r ha).observe r.ac = (cl, t.event (.unwritten r.ac)) →
      Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S hm hpc hok hne hev
    have hsame := leaf_back P hA CV_ok hg hm (edgeOk2_writes hok) (by decide)
    have hg' : r.Gh (gOf (σc ++ [(66, .load 1 16 8)]) (CV.envAt k g st.data)) :=
      gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    exact hCG0 hev (AtP.plain hA CV_ok CG0_ok rfl hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      fun _ hr hdf h12 hbp h15 ↦ ⟨⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) hsame hr
          (hdf.trans M.df) h12 hbp h15, ⟨h1.x.events.cap.toNat, by
            have := seg_word_kept (o := 0) (n := 8) P M hsame (by decide) (by
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
            rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this,
            lt_of_le_of_ne hle hne⟩, hszW⟩,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl), l0, l1, l2⟩)
  -- `grow_one`'s pushes
  have toGrow : ∀ {st1 : MachineState} {S : SState},
      Match (CV.envAt k g st.data) S st1.data →
      t.seg.events.size = h1.x.events.cap.toNat →
      Stop.Ok (CV.envAt k g st.data) k st1
        (.call ProverAsm.Statement.RawVec.eventGrowOneSym CG0.i) →
      callOk2 (σc ++ [(66, .load 1 16 8)]) [] [] CV CG0 2 S (limR ++ limCL) climC [] = true →
      S.reg .rsp = some (.ptr 0 0) → S.reg .rdi = some (.ptr 1 0) →
      S.reg .r12 = some (.var 12) → S.reg .rbp = some (.var 7) → S.reg .r15 = some (.var 15) →
      (s1 r ha).observe r.ac = (cl, t.event (.unwritten r.ac)) →
      Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S hm hfe hpc hok hrsp hrdi h12 hbp h15 hev
    refine AtP.callGrow Y hG P hA CV_ok CG0_ok hg M ((Y.room.uses (n := 1) (k := 1) (r := 1) (j := 0) (.observe r.s (kc r ha))).uses (n := 1) (k := 0) (r := 1) (j := 0) (.slot (s1 r ha) r.ac)) (hfe ▸ hcap) hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      (by decide) hrsp h12 hbp h15 hrdi rfl (fun st2 hB ↦ ?_) fun st2 h ↦ .done _ (.inr (.inr h))
    obtain ⟨hg2, M2, hroom⟩ := hB.p
    refine hCG0 hev (hB.withQ ⟨⟨hg2, M2, hroom, ?_⟩,
      hX.of (gC_var (by decide) rfl) (gC_var (by decide) rfl) (gC_var (by decide) rfl)
        (gC_var (by decide) rfl) (gC_var (by decide) rfl),
      (gC_sv (by decide) rfl).trans l0, (gC_sv (by decide) rfl).trans l1,
      (gC_sv (by decide) rfl).trans l2⟩)
    rw [gC_sv (by decide) rfl]; exact hszW
  refine At2.walkE Y.ok hp hA (Y.cut_cell (Y.ranges.trans (SegMem.observe_ranges _ _)) hg rfl hIn) wCV ⟨trivial, trivial, rfl, trivial, trivial, trivial, rfl, trivial, rfl,
    trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc', hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hU, hL, hO, hFn, hB, hP, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false', and_true] at hc'
  · -- own, unwritten: kept
    obtain ⟨ho, hu⟩ := hc'
    exact toXI hm hpc ok_CV_XI.1 (obs_unwritten_own hu ho) fun hr hdf h12 hbp h15 ↦
      MulMid.frame P.op M (leaf_kept' hA hm)
        (leaf_back P hA CV_ok hg hm (edgeOk2_writes ok_CV_XI.1) (by decide)) hr (hdf.trans M.df)
        h12 hbp h15
  · obtain ⟨hne, ho, hu⟩ := hc'
    exact toCG0 hm hpc ok_CV_CG0.1 hne (obs_event (.inl hu) ho)
  · obtain ⟨hfe, ho, hu⟩ := hc'
    have hk := call_keep wCV.S2 (by simp)
    exact toGrow hm hfe hpc ok_CV_CG0c.1 ok_CV_CG0c.2.2.1 ok_CV_CG0c.2.2.2.1 hk.1 hk.2.1 hk.2.2
      (obs_event (.inl hu) ho)
  · -- written: kept
    obtain ⟨hnl, hnu⟩ := hc'
    have hw : cl.state = .written := by
      cases h : cl.state <;> simp_all
    exact toXI hm hpc ok_CV_XI.2.1 (obs_written hw) fun hr hdf h12 hbp h15 ↦
      MulMid.frame P.op M (leaf_kept' hA hm)
        (leaf_back P hA CV_ok hg hm (edgeOk2_writes ok_CV_XI.2.1) (by decide)) hr (hdf.trans M.df)
        h12 hbp h15
  · -- own, linked: given up on
    obtain ⟨ho, hl, -⟩ := hc'
    exact toXI hm hpc ok_CV_XI.2.2.1 (obs_linked_own hl ho) fun hr hdf h12 hbp h15 ↦
      MulMid.abandon P.op M (leaf_kept' hA hm)
        (leaf_mem P hA CV_ok hg hm (edgeOk2_writes ok_CV_XI.2.2.1) (by decide))
        (flag_byte CV_ok.rs hg hm wr_ab.2.2.2.2.1) hr (hdf.trans M.df) h12 hbp h15
  · obtain ⟨hne, hb1, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next r.ac = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toCG0 hm hpc ok_CV_CG0.2 hne (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hfe, hb1, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next r.ac = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wCV.S6 (by simp)
    exact toGrow hm hfe hpc ok_CV_CG0c.2.1 ok_CV_CG0c.2.2.2.2.1 ok_CV_CG0c.2.2.2.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hne, hp2, -, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next r.ac = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toCG0 hm hpc ok_CV_CG0.2 hne (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hfe, hp2, -, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next r.ac = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wCV.S6 (by simp)
    exact toGrow hm hfe hpc ok_CV_CG0c.2.1 ok_CV_CG0c.2.2.2.2.1 ok_CV_CG0c.2.2.2.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · -- linked, in the next segment's first frame: given up on
    obtain ⟨hp2, hp1, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next r.ac = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact toXI hm hpc ok_CV_XI.2.2.2 (obs_linked_next hl ho hin) fun hr hdf h12 hbp h15 ↦
      MulMid.abandon P.op M (leaf_kept' hA hm)
        (leaf_mem P hA CV_ok hg hm (edgeOk2_writes ok_CV_XI.2.2.2) (by decide))
        (flag_byte CV_ok.rs hg hm wr_ab.2.2.2.2.2) hr (hdf.trans M.df) h12 hbp h15

/-- **From `CG0`**: to the event's slot (`CGS`). -/
theorem from_CG0 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CG0 (QCG0 r ha) g st)
    (hCGS : ∀ {g' st'}, AtP k r CGS (QCGS r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hQE, hX, hL⟩ := hA.p
  refine At2.walkE Y.ok hp hA (Y.cut0 hQE.1 rfl) wCG0 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hCGS (AtP.toEvent P hA hQE CG0_ok CGS_ok rfl hm hpc ok_CG0_CGS
    (edgeOk2_writes ok_CG0_CGS) fun d h ↦ ⟨h,
      hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl),
      hL.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)

/-- **From `CGS`**: the event pushed, the quotient's entry. -/
theorem from_CGS (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre)
    (hev : (s1 r ha).observe r.ac = (((s1 r ha).slot r.ac).1,
      ((s1 r ha).slot r.ac).2.event (.unwritten r.ac)))
    (hA : AtP k r CGS (QCGS r ha) g st) :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hQS, hX, hL⟩ := hA.p
  have hg := hQS.1
  have hc := ac_lt P
  refine At2.walkE Y.ok hp hA (Y.cut_ev hQS rfl) wCGS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hv : ((Sym.un .trunc .W32 (.var 58)).eval (CGS.envAt k g st.data)).toNat = r.ac := by
    show (UnOp.apply .trunc .W32 (g 58)).toNat = _
    rw [hX.1.2, Get.trunc32 hc, toNat_ofNat_lt (by omega)]
  have hs2 : s2 r ha = ((s1 r ha).slot r.ac).2.event (.unwritten r.ac) := by rw [s2, hev]
  have hv2 : vc r ha = ((s1 r ha).slot r.ac).1.word := by rw [vc, hev]
  have wr := wr_ev.2.2.2
  exact .done _ (exitI (AtP.pushEvent (σ := []) P hA hQS CGS_ok XI_ok rfl hm hpc ok_CGS_XI
    ⟨rfl, rfl, rfl, rfl⟩ (edgeOk2_writes ok_CGS_XI) wr.1 wr.2.1 wr.2.2 hv hc
    fun M2 ↦ ⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩, hs2 ▸ M2,
      hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl) (gOf_var rfl),
      hv2 ▸ hL.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩))

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
