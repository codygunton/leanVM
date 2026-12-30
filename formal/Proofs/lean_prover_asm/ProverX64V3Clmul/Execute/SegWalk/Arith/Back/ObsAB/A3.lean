module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.A2

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, the cell's state

From `CA` (6974, `QC`), `observe(aa)`'s decision on the cell's state (`observe_eq`): kept
(written, or own and unwritten), given up on (linked, own or in the next segment's first frame),
or an `Unwritten` event (`GA0`, after `grow_one` if the events are full).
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

@[expose] public section

/-- `a`'s state code in ghost 68 (R14 at the push). -/
def XA (r : PC) (g : Nat → BitVec 64) : Prop :=
  (g 68).toNat % 256 = stateCode (r.s.slot r.aa).1.state

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem code_lit [Kraken.Labels] {env : Env} (a : Sym) {n : Nat} (hn : n < 256) :
    ((Sym.bin .merge .W8 a (.lit n)).eval env).toNat % 256 = n := by
  rw [mod256_low]
  show (low .W8 (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 n))).toNat = n
  rw [low8_merge]
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **From `CA`**: the cell's state decides. -/
theorem from_CA (Y : r.Run ρ) (hp : Placed code k) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align r.c.rt r.c.S)
    (P : r.Pre) (hA : AtP k r CA (QC r r.s r.aa) g st)
    (hGA0 : ∀ {g' st'}, r.s.observe r.aa = ((r.s.slot r.aa).1,
        (r.s.slot r.aa).2.event (.unwritten r.aa)) →
      AtP k r GA0 (fun g d ↦ QE r (r.s.slot r.aa).2 g d ∧ XA r g) g' st' →
      Eventually ρ.tr (TA ρ k r) st') :
    Eventually ρ.tr (TA ρ k r) st := by
  obtain ⟨hg, M, hcell, hbl, hIn⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, -, -, -, -, -, hn1, hn2, hcap, -, hsz, hle⟩ := segWords H
  have hx : Lo32 ((CA.envAt k g st.data).vars 12) r.aa := lo_aa P hA
  set t := (r.s.slot r.aa).2 with ht
  set cl := (r.s.slot r.aa).1 with hcl
  have hst : (Sym.load 2 28 1).eval (CA.envAt k g st.data) = BitVec.ofNat 64 (stateCode cl.state) :=
    Get.load_of (base2 CA_ok.rs) hcell.state
  have hz := zext8_eval hst (stateCode_lt _)
  have hzS : (stS 2).eval (CA.envAt k g st.data) = BitVec.ofNat 64 (stateCode cl.state) := hz
  have hU := Get.st0_eval (x := Sym.load 2 28 1) hst
  have hL := Get.st1_eval (x := Sym.load 2 28 1) hst
  have hO := blv_eval (env := CA.envAt k g st.data) (j := 65) (f := !(r.s.own r.aa)) hbl
  rw [Bool.not_not] at hO
  have hszW : (Sym.load 1 16 8).eval (CA.envAt k g st.data) =
      BitVec.ofNat 64 t.seg.events.size := seg_load CA_ok.rs hg hsz
  have hcapW : (Sym.load 1 0 8).eval (CA.envAt k g st.data) =
      BitVec.ofNat 64 h1.x.events.cap.toNat :=
    seg_load (off := 0) CA_ok.rs hg (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
  have hF : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).eval (CA.envAt k g st.data) =
      decide (t.seg.events.size = h1.x.events.cap.toNat) :=
    Get.cap_eval hszW hcapW (lt_of_le_of_lt hle h1.x.events.cap.isLt) h1.x.events.cap.isLt
  have hFn : (SBool.not (.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (CA.envAt k g st.data) =
      !decide (t.seg.events.size = h1.x.events.cap.toNat) := by
    simp only [SBool.eval] at hF ⊢; rw [hF]
  have hB := above32 hx (seg_load (k := k) CA_ok.rs hg hn1) (lt32_of_word4 hn1)
  have hP := atLeast32 hx (seg_load (k := k) CA_ok.rs hg hn2) (lt32_of_word4 hn2)
  -- The direct pushes' room.
  have toGA0 : ∀ {st1 : MachineState} {S : SState},
      Match (CA.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + GA0.i) →
      edgeOk2 σlenA CA GA0 2 S CA.dirty = true → writesWithin S [] = true →
      t.seg.events.size ≠ h1.x.events.cap.toNat →
      r.s.observe r.aa = (cl, t.event (.unwritten r.aa)) →
      Eventually ρ.tr (TA ρ k r) st1 := by
    intro st1 S hm hpc hok hw hne hev
    have hsame := leaf_none hA hm hw
    have hg' : r.Gh (gOf σlenA (CA.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    exact hGA0 hev (AtP.step (σ := σlenA) (p := 2) hA hm hpc hok CA_ok GA0_ok (fresh_le (by decide))
      (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦
        ⟨⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df)
          h12 hbp h15, ⟨_, hcap.of_agree fun i _ ↦ hsame _, by omega⟩, hszW⟩, by
          show ((stS 2).eval (CA.envAt k g st.data)).toNat % 256 = _
          rw [hzS, toNat_ofNat_lt (by have := stateCode_lt cl.state; omega)]
          exact Nat.mod_eq_of_lt (stateCode_lt _)⟩)
  -- `grow_one`'s pushes.
  have toGrow : ∀ {st1 : MachineState} {S : SState},
      Match (CA.envAt k g st.data) S st1.data →
      t.seg.events.size = h1.x.events.cap.toNat →
      Stop.Ok (CA.envAt k g st.data) k st1
        (.call ProverAsm.Statement.RawVec.eventGrowOneSym GA0.i) →
      callOk2 σlenA [] [] CA GA0 2 S limR climC [] = true →
      S.reg .rsp = some (.ptr 0 0) → S.reg .rdi = some (.ptr 1 0) →
      S.reg .r12 = some (.var 12) → S.reg .rbp = some (.var 7) → S.reg .r15 = some (.var 15) →
      r.s.observe r.aa = (cl, t.event (.unwritten r.aa)) →
      Eventually ρ.tr (TA ρ k r) st1 := by
    intro st1 S hm hfe hpc hok hrsp hrdi h12 hbp h15 hev
    refine AtP.callGrow Y hG P hA CA_ok GA0_ok hg M ((Y.room.uses (n := 2) (k := 0) (r := 1) (j := 0) (.slot r.s r.aa)).mono (by decide) (Nat.le_refl _)) (hfe ▸ hcap) hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      (by decide) hrsp h12 hbp h15 hrdi rfl (fun st2 hB ↦ ?_) fun st2 h ↦ .done _ (.inr h)
    obtain ⟨hg2, M2, hroom⟩ := hB.p
    refine hGA0 hev (hB.withQ ⟨⟨hg2, M2, hroom, ?_⟩, ?_⟩)
    · rw [gC_sv (by decide) rfl]; exact hszW
    · show (gC σlenA [] [] (CA.envAt k g st.data) st2.data 68).toNat % 256 = _
      rw [gC_sv (by decide) rfl]
      show ((stS 2).eval (CA.envAt k g st.data)).toNat % 256 = _
      rw [hzS, toNat_ofNat_lt (by have := stateCode_lt cl.state; omega)]
      exact Nat.mod_eq_of_lt (stateCode_lt _)
  -- The leaves to `J`: the machine `observe` leaves and the code.
  refine At2.walkE Y.ok hp hA (Y.cut_cell Y.ranges hg rfl hIn) wCA ⟨trivial, trivial, rfl, trivial, trivial, trivial, rfl, trivial, rfl,
    trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hU, hL, hO, hFn, hB, hP, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false', and_true] at hc
  · -- own, unwritten: kept, code 0
    obtain ⟨ho, hu⟩ := hc
    have hobs := obs_unwritten_own hu ho
    refine .done _ (to_J hA CA_ok hg hm hpc ok_CA_J0.1 fun hr hdf h12 hbp h15 ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.frame P.op M (leaf_kept' hA hm)
        (fun p _ ↦ leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.1 p) hr (hdf.trans M.df) h12 hbp h15
    · rw [hobs]; dsimp only; rw [hu]; rfl
  · obtain ⟨hne, ho, hu⟩ := hc
    exact toGA0 hm hpc ok_CA_GA0.1 wr_none.2.2.2.2.2.2.2.2.2.1 hne (obs_event (.inl hu) ho)
  · obtain ⟨hfe, ho, hu⟩ := hc
    have hk := call_keep wCA.S2 (by simp)
    exact toGrow hm hfe hpc ok_CA_GA0c.1 ok_CA_GA0c.2.2.1 ok_CA_GA0c.2.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inl hu) ho)
  · -- written: kept, code 2
    obtain ⟨hnl, hnu⟩ := hc
    have hw : cl.state = .written := by
      cases h : cl.state <;> simp_all
    have hobs := obs_written hw
    refine .done _ (to_J hA CA_ok hg hm hpc ok_CA_J3.1 fun hr hdf h12 hbp h15 ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.frame P.op M (leaf_kept' hA hm)
        (fun p _ ↦ leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.2.2.1 p) hr (hdf.trans M.df) h12 hbp h15
    · rw [hobs, code_lit _ (by decide)]; dsimp only; rw [hw]; rfl
  · -- own, linked: given up on, code 1
    obtain ⟨ho, hl, -⟩ := hc
    have hobs := obs_linked_own hl ho
    refine .done _ (to_J hA CA_ok hg hm hpc ok_CA_J4.1 fun hr hdf h12 hbp h15 ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA CA_ok.rs hg hm wr_ab.2.1.1).mono fun _ h ↦ .inr h)
        (flag_byte CA_ok.rs hg hm wr_ab.2.1.2) hr (hdf.trans M.df) h12 hbp h15
    · rw [hobs, code_lit _ (by decide)]; dsimp only; rw [hl]; rfl
  · obtain ⟨hne, hb1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.aa = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toGA0 hm hpc ok_CA_GA5.1 wr_none.2.2.2.2.2.2.2.2.2.2.2.1 hne
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hfe, hb1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.aa = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wCA.S6 (by simp)
    exact toGrow hm hfe hpc ok_CA_GA6.1 ok_CA_GA6.2.2.1 ok_CA_GA6.2.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hne, hp2, -, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.aa = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toGA0 hm hpc ok_CA_GA5.1 wr_none.2.2.2.2.2.2.2.2.2.2.2.1 hne
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hfe, hp2, -, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.aa = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wCA.S6 (by simp)
    exact toGrow hm hfe hpc ok_CA_GA6.1 ok_CA_GA6.2.2.1 ok_CA_GA6.2.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · -- linked, in the next segment's first frame: given up on, code 1
    obtain ⟨hp2, hp1, ho, hl, -⟩ := hc
    have hin : inRange t.seg.next r.aa = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hobs := obs_linked_next hl ho hin
    refine .done _ (to_J hA CA_ok hg hm hpc ok_CA_J7.1 fun hr hdf h12 hbp h15 ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA CA_ok.rs hg hm wr_ab.2.2.1.1).mono fun _ h ↦ .inr h)
        (flag_byte CA_ok.rs hg hm wr_ab.2.2.1.2) hr (hdf.trans M.df) h12 hbp h15
    · rw [hobs, code_lit _ (by decide)]; dsimp only; rw [hl]; rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
