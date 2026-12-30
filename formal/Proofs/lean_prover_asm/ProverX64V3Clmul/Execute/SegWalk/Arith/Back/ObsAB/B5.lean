module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.B4

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(b)`'s cell's state

From `CB` (7667), `observe(ab)`'s decision on the cell's state (`observe_eq`): kept or given up
on, then the exits on `a`'s code; or an `Unwritten` event (`GB0`, after `grow_one` if full).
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

/-- **From `CB`**: the cell's state decides; the exits. -/
theorem from_CB (Y : r.Run ρ) (hp : Placed code k) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align r.c.rt r.c.S)
    (P : r.Pre) (hA : AtP k r CB (QCB r) g st)
    (hGB0 : ∀ {g' st'}, EvB r →
      AtP k r GB0 (fun g d ↦ QE r ((sA r).slot r.ab).2 g d ∧ XJ r g) g' st' →
      Eventually ρ.tr (TX ρ k r) st') :
    Eventually ρ.tr (TX ρ k r) st := by
  obtain ⟨⟨hg, M, hcell, hbl, hIn⟩, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, -, -, -, -, -, hn1, hn2, hcap, -, hsz, hle⟩ := segWords H
  have hx : Lo32 ((CB.envAt k g st.data).vars 7) r.ab := lo_ab P hA
  set t := ((sA r).slot r.ab).2 with ht
  set cl := ((sA r).slot r.ab).1 with hcl
  have hst : (Sym.load 2 28 1).eval (CB.envAt k g st.data) = BitVec.ofNat 64 (stateCode cl.state) :=
    Get.load_of (base2 CB_ok.rs) hcell.state
  have hz := zext8_eval hst (stateCode_lt _)
  have hC2 := code2_eval (env := CB.envAt k g st.data) (r := r) (by rw [envAt_vars]; exact hX)
  have hBs := hasB_slot r
  have hU := Get.st0_eval (x := Sym.load 2 28 1) hst
  have hL := Get.st1_eval (x := Sym.load 2 28 1) hst
  have hO := blv_eval (env := CB.envAt k g st.data) (j := 65) (f := !((sA r).own r.ab)) hbl
  rw [Bool.not_not] at hO
  have hszW : (Sym.load 1 16 8).eval (CB.envAt k g st.data) =
      BitVec.ofNat 64 t.seg.events.size := seg_load CB_ok.rs hg hsz
  have hcapW : (Sym.load 1 0 8).eval (CB.envAt k g st.data) =
      BitVec.ofNat 64 h1.x.events.cap.toNat :=
    seg_load (off := 0) CB_ok.rs hg (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
  have hF : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).eval (CB.envAt k g st.data) =
      decide (t.seg.events.size = h1.x.events.cap.toNat) :=
    Get.cap_eval hszW hcapW (lt_of_le_of_lt hle h1.x.events.cap.isLt) h1.x.events.cap.isLt
  have hFn : (SBool.not (.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (CB.envAt k g st.data) =
      !decide (t.seg.events.size = h1.x.events.cap.toNat) := by
    simp only [SBool.eval] at hF ⊢; rw [hF]
  have hB := above32 hx (seg_load (k := k) CB_ok.rs hg hn1) (lt32_of_word4 hn1)
  have hP := atLeast32 hx (seg_load (k := k) CB_ok.rs hg hn2) (lt32_of_word4 hn2)
  -- The direct pushes' room.
  have toGA0 : ∀ {st1 : MachineState} {S : SState},
      Match (CB.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + GB0.i) →
      edgeOk2 [(66, .load 1 16 8)] CB GB0 2 S CB.dirty = true → writesWithin S [] = true →
      t.seg.events.size ≠ h1.x.events.cap.toNat →
      EvB r →
      Eventually ρ.tr (TX ρ k r) st1 := by
    intro st1 S hm hpc hok hw hne hev
    have hsame := leaf_none hA hm hw
    have hg' : r.Gh (gOf [(66, .load 1 16 8)] (CB.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    exact hGB0 hev (AtP.step (σ := [(66, .load 1 16 8)]) (p := 2) hA hm hpc hok CB_ok GB0_ok (fresh_le (by decide))
      (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦
        ⟨⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df)
          h12 hbp h15, ⟨_, hcap.of_agree fun i _ ↦ hsame _, by omega⟩, hszW⟩, xj_of rfl hX⟩)
  -- `grow_one`'s pushes.
  have toGrow : ∀ {st1 : MachineState} {S : SState},
      Match (CB.envAt k g st.data) S st1.data →
      t.seg.events.size = h1.x.events.cap.toNat →
      Stop.Ok (CB.envAt k g st.data) k st1
        (.call ProverAsm.Statement.RawVec.eventGrowOneSym GB0.i) →
      callOk2 [(66, .load 1 16 8)] [] [] CB GB0 2 S limR climC [] = true →
      S.reg .rsp = some (.ptr 0 0) → S.reg .rdi = some (.ptr 1 0) →
      S.reg .r12 = some (.var 12) → S.reg .rbp = some (.var 7) → S.reg .r15 = some (.var 15) →
      EvB r →
      Eventually ρ.tr (TX ρ k r) st1 := by
    intro st1 S hm hfe hpc hok hrsp hrdi h12 hbp h15 hev
    refine AtP.callGrow Y hG P hA CB_ok GB0_ok hg M ((Y.room.uses (n := 1) (k := 1) (r := 1) (j := 0) (.observe r.s r.aa)).uses (n := 1) (k := 0) (r := 1) (j := 0) (.slot (sA r) r.ab)) (hfe ▸ hcap) hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      (by decide) hrsp h12 hbp h15 hrdi rfl (fun st2 hB ↦ ?_) fun st2 h ↦ .done _ (.inr (.inr h))
    obtain ⟨hg2, M2, hroom⟩ := hB.p
    refine hGB0 hev (hB.withQ ⟨⟨hg2, M2, hroom, ?_⟩, ?_⟩)
    · rw [gC_sv (by decide) rfl]; exact hszW
    · unfold XJ
      rw [gC_var (by decide) rfl]; exact hX
  -- kept leaves
  have keptQ : ∀ {st1 : MachineState} {S : SState}, Match (CB.envAt k g st.data) S st1.data →
      writesWithin S [] = true → ((sA r).observe r.ab).2 = t →
      rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 →
      MulMid r.c r.aa r.ab r.ac (obsAB r.s r.aa r.ab) st1.data := by
    intro st1 S hm hw ht' hr hdf h12 hbp h15
    rw [obsAB_eq, ht']
    exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ leaf_none hA hm hw p) hr
      (hdf.trans M.df) h12 hbp h15
  have abQ : ∀ {st1 : MachineState}, Match (CB.envAt k g st.data) wCB.S3 st1.data →
      ((sA r).observe r.ab).2 = t.abandon →
      rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 →
      MulMid r.c r.aa r.ab r.ac (obsAB r.s r.aa r.ab) st1.data := by
    intro st1 hm ht' hr hdf h12 hbp h15
    rw [obsAB_eq, ht']
    exact MulMid.abandon P.op M (leaf_kept' hA hm)
      ((flag_same hA CB_ok.rs hg hm wr_ab.2.2.2.2.1).mono fun _ h ↦ .inr h)
      (flag_byte CB_ok.rs hg hm wr_ab.2.2.2.2.2) hr (hdf.trans M.df) h12 hbp h15
  have wn := wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- The leaves: the exits on `a`'s code, or the event's push.
  refine At2.walkE Y.ok hp hA (Y.cut_cell (Y.ranges.trans (SegMem.observe_ranges _ _)) hg rfl hIn) wCB ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial,
    trivial, rfl, trivial, rfl, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hC2, hU, hL, hO, hFn, hB, hP, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false', and_true] at hc
  · obtain ⟨ha, ho, hu⟩ := hc
    exact to_XK hA CB_ok hg hX hm hpc ok_CB_XK0.1
      (keptQ hm wn (by rw [obs_unwritten_own hu ho])) (by rw [ha, hBs, hu]; decide)
  · obtain ⟨ha, ho, hu⟩ := hc
    exact to_XR hA CB_ok hg hX hm hpc ok_CB_XR0.1
      (keptQ hm wn (by rw [obs_unwritten_own hu ho])) (by rw [ha, hBs, hu]; decide)
  · obtain ⟨hne, ho, hu⟩ := hc
    exact toGA0 hm hpc ok_CB_GB0.1 wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne
      ⟨obs_event (.inl hu) ho, by rw [hu]; decide⟩
  · obtain ⟨hfe, ho, hu⟩ := hc
    have hk := call_keep wCB.S2 (by simp)
    exact toGrow hm hfe hpc ok_CB_GB0c.1 ok_CB_GB0c.2.2.1 ok_CB_GB0c.2.2.2 hk.1 hk.2.1 hk.2.2
      ⟨obs_event (.inl hu) ho, by rw [hu]; decide⟩
  · obtain ⟨ha, hnl, hnu⟩ := hc
    have hw : cl.state = .written := by cases h : cl.state <;> simp_all
    exact to_XR hA CB_ok hg hX hm hpc ok_CB_XR0.1
      (keptQ hm wn (by rw [obs_written hw])) (by rw [ha, hBs, hw]; decide)
  · obtain ⟨ha, hnl, hnu⟩ := hc
    have hw : cl.state = .written := by cases h : cl.state <;> simp_all
    exact to_XK hA CB_ok hg hX hm hpc ok_CB_XK0.1
      (keptQ hm wn (by rw [obs_written hw])) (by rw [ha, hBs, hw]; decide)
  · obtain ⟨ha, ho, hl, -⟩ := hc
    exact to_XK hA CB_ok hg hX hm hpc ok_CB_XK3.1
      (abQ hm (by rw [obs_linked_own hl ho])) (by rw [ha, hBs, hl]; decide)
  · obtain ⟨ha, ho, hl, -⟩ := hc
    exact to_XR hA CB_ok hg hX hm hpc ok_CB_XR3.1
      (abQ hm (by rw [obs_linked_own hl ho])) (by rw [ha, hBs, hl]; decide)
  · obtain ⟨hne, hb1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toGA0 hm hpc ok_CB_GB0.1 wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne
      ⟨obs_event (.inr ⟨hl, hin⟩) ho, by rw [hl]; decide⟩
  · obtain ⟨hfe, hb1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wCB.S2 (by simp)
    exact toGrow hm hfe hpc ok_CB_GB0c.1 ok_CB_GB0c.2.2.1 ok_CB_GB0c.2.2.2 hk.1 hk.2.1 hk.2.2
      ⟨obs_event (.inr ⟨hl, hin⟩) ho, by rw [hl]; decide⟩
  · obtain ⟨hne, hp2, -, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toGA0 hm hpc ok_CB_GB0.1 wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne
      ⟨obs_event (.inr ⟨hl, hin⟩) ho, by rw [hl]; decide⟩
  · obtain ⟨hfe, hp2, -, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.ab = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wCB.S2 (by simp)
    exact toGrow hm hfe hpc ok_CB_GB0c.1 ok_CB_GB0c.2.2.1 ok_CB_GB0c.2.2.2 hk.1 hk.2.1 hk.2.2
      ⟨obs_event (.inr ⟨hl, hin⟩) ho, by rw [hl]; decide⟩
  · obtain ⟨ha, hp2, hb1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.ab = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact to_XK hA CB_ok hg hX hm hpc ok_CB_XK3.1
      (abQ hm (by rw [obs_linked_next hl ho hin])) (by rw [ha, hBs, hl]; decide)
  · obtain ⟨ha, hp2, hb1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.ab = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact to_XR hA CB_ok hg hX hm hpc ok_CB_XR3.1
      (abQ hm (by rw [obs_linked_next hl ho hin])) (by rw [ha, hBs, hl]; decide)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
