module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.K2

/-!
# `MUL`'s `get(k)` (x86-64): the cell's state, the event, the zero test

From `KV` (7760, `QKV`), `observe(k)`'s decision on the cell's state (`observe_eq`): kept, given
up on, or an `Unwritten` event (`KG0`, `KGS`, after `grow_one` if the events are full); `k`'s
lanes stored at `144(%rsp)`, `160(%rsp)`. Then `KZ` (7808): the zero test, the zero's path or
`get(c)`'s entry (`CE`).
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

/-- **A segment's word kept** by a leaf that writes only the frame's `backW`. -/
theorem seg_word_kept (P : r.Pre) {s0 : SegMem GPow} {m m' : MachineData}
    (M : MulMid r.c r.aa r.ab r.ac s0 m) (hs : SameOutside m.dmem m'.dmem (backW r.c))
    {o n v : Nat} (hon : o + n ≤ 272) (hw : WordAt m.dmem (r.c.sa + BitVec.ofNat 64 o) n v) :
    WordAt m'.dmem (r.c.sa + BitVec.ofNat 64 o) n v := by
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  refine hw.of_agree fun i hi ↦ hs _ fun hb ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap hnwS
    (hF.seg _ List.mem_cons_self) (backW_frame P.op hb) (inRange_of_off (o := o) (k := n) hnwS hon ?_)
  unfold InRange
  rw [add_sub_cancel_left, BitVec.toNat_ofNat]
  omega

/-- **From `KV`**: the cell's state decides. -/
theorem from_KV (Y : r.Run ρ) (hp : Placed code k) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align r.c.rt r.c.S)
    (P : r.Pre) (hA : AtP k r KV (QKV r ha) g st)
    (hKZ : ∀ {g' st'}, AtP k r KZ (QKZ r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hCE : ∀ {g' st'}, AtP k r CE (QCE r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hKG0 : ∀ {g' st'}, r.s.observe (kc r ha) = ((r.s.slot (kc r ha)).1,
        (r.s.slot (kc r ha)).2.event (.unwritten (kc r ha))) →
      AtP k r KG0 (QKG0 r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨⟨hg, M, hcell, hbl, hIn⟩, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, -, -, -, -, -, hn1, hn2, hcap, -, hsz, hle⟩ := segWords H
  have hc := kc_lt r ha P.pre.aaLt P.pre.abLt
  have hx : Lo32 ((KV.envAt k g st.data).vars 75) (kc r ha) := by
    show Lo32 (g 75) _; rw [hX.2]; exact Lo32.ofNat hc
  set t := (r.s.slot (kc r ha)).2 with ht
  set cl := (r.s.slot (kc r ha)).1 with hcl
  obtain ⟨l0, l1, l2, hst⟩ := cell_lanes (base2 KV_ok.rs) hcell
  have hU := Get.st0_eval (x := Sym.load 2 28 1) hst
  have hL := Get.st1_eval (x := Sym.load 2 28 1) hst
  have hO := blv_eval (env := KV.envAt k g st.data) (j := 65) (f := !(r.s.own (kc r ha))) hbl
  rw [Bool.not_not] at hO
  have hszW : (Sym.load 1 16 8).eval (KV.envAt k g st.data) =
      BitVec.ofNat 64 t.seg.events.size := seg_load KV_ok.rs hg hsz
  have hcapW : (Sym.load 1 0 8).eval (KV.envAt k g st.data) =
      BitVec.ofNat 64 h1.x.events.cap.toNat :=
    seg_load (off := 0) KV_ok.rs hg (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
  have hFl : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).eval (KV.envAt k g st.data) =
      decide (t.seg.events.size = h1.x.events.cap.toNat) :=
    Get.cap_eval hszW hcapW (lt_of_le_of_lt hle h1.x.events.cap.isLt) h1.x.events.cap.isLt
  have hFn : (SBool.not (.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (KV.envAt k g st.data) =
      !decide (t.seg.events.size = h1.x.events.cap.toNat) := by
    simp only [SBool.eval] at hFl ⊢; rw [hFl]
  have hB := above32 hx (seg_load (k := k) KV_ok.rs hg hn1) (lt32_of_word4 hn1)
  have hP := atLeast32 hx (seg_load (k := k) KV_ok.rs hg hn2) (lt32_of_word4 hn2)
  have hz := Get.zero_eval (env := KV.envAt k g st.data) (v := cl.word) l1 l0 l2
  have hLk : GXL cl.word 80 (gOf σk (KV.envAt k g st.data)) := ⟨l0, l1, l2⟩
  have hX0 : GX0 r ha (gOf σk (KV.envAt k g st.data)) := hX.1.of (gOf_var rfl) (gOf_var rfl)
  have hgk : r.Gh (gOf σk (KV.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  -- the leaves to `KZ`: `k`'s lanes stored
  have toKZ : ∀ {st1 : MachineState} {S : SState} {lim : List (Nat × Nat × Nat)} {t' : SegMem GPow},
      Match (KV.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + KZ.i) →
      edgeOk2 σk KV KZ 2 S lim = true → r.s.observe (kc r ha) = (cl, t') →
      (rspOf st1.data = r.c.R → st1.data.df = st.data.df →
        reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
        reg st1.data .r15 = reg st.data .r15 →
        MulMid r.c r.aa r.ab r.ac t' st1.data) → Eventually ρ.tr (TG ρ k r ha) st1 :=
    fun hm hpc hok hobs hM ↦ hKZ (AtP.plain hA KV_ok KZ_ok rfl hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      fun _ hr hdf h12 hbp h15 ↦ ⟨hgk, (by rw [s1, hobs]; exact hM hr hdf h12 hbp h15), hX0,
        (by rw [vk, hobs]; exact hLk)⟩)
  -- the direct pushes' room
  have toKG0 : ∀ {st1 : MachineState} {S : SState}, Match (KV.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + KG0.i) →
      edgeOk2 (σk ++ [(66, .load 1 16 8)]) KV KG0 2 S limKL = true →
      t.seg.events.size ≠ h1.x.events.cap.toNat →
      r.s.observe (kc r ha) = (cl, t.event (.unwritten (kc r ha))) →
      Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S hm hpc hok hne hev
    have hsame := leaf_back P hA KV_ok hg hm (edgeOk2_writes hok) (by decide)
    have hg' : r.Gh (gOf (σk ++ [(66, .load 1 16 8)]) (KV.envAt k g st.data)) :=
      gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    exact hKG0 hev (AtP.plain hA KV_ok KG0_ok rfl hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      fun _ hr hdf h12 hbp h15 ↦ ⟨⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) hsame hr
          (hdf.trans M.df) h12 hbp h15, ⟨h1.x.events.cap.toNat, by
            have := seg_word_kept (o := 0) (n := 8) P M hsame (by decide) (by
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
            rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this,
            lt_of_le_of_ne hle hne⟩, hszW⟩,
        hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl), l0, l1, l2⟩)
  -- `grow_one`'s pushes
  have toGrow : ∀ {st1 : MachineState} {S : SState},
      Match (KV.envAt k g st.data) S st1.data →
      t.seg.events.size = h1.x.events.cap.toNat →
      Stop.Ok (KV.envAt k g st.data) k st1
        (.call ProverAsm.Statement.RawVec.eventGrowOneSym KG0.i) →
      callOk2 (σk ++ [(66, .load 1 16 8)]) [] [] KV KG0 2 S (limR ++ limKL) climC [] = true →
      S.reg .rsp = some (.ptr 0 0) → S.reg .rdi = some (.ptr 1 0) →
      S.reg .r12 = some (.var 12) → S.reg .rbp = some (.var 7) → S.reg .r15 = some (.var 15) →
      r.s.observe (kc r ha) = (cl, t.event (.unwritten (kc r ha))) →
      Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S hm hfe hpc hok hrsp hrdi h12 hbp h15 hev
    refine AtP.callGrow Y hG P hA KV_ok KG0_ok hg M ((Y.room.uses (n := 2) (k := 0) (r := 1) (j := 0) (.slot r.s (kc r ha))).mono (by decide) (Nat.le_refl _)) (hfe ▸ hcap) hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      (by decide) hrsp h12 hbp h15 hrdi rfl (fun st2 hB ↦ ?_) fun st2 h ↦ .done _ (.inr (.inr h))
    obtain ⟨hg2, M2, hroom⟩ := hB.p
    refine hKG0 hev (hB.withQ ⟨⟨hg2, M2, hroom, ?_⟩,
      hX.of (gC_var (by decide) rfl) (gC_var (by decide) rfl) (gC_var (by decide) rfl),
      (gC_sv (by decide) rfl).trans l0, (gC_sv (by decide) rfl).trans l1,
      (gC_sv (by decide) rfl).trans l2⟩)
    rw [gC_sv (by decide) rfl]; exact hszW
  -- own and linked: given up on, then the zero test
  have hAbM : ∀ {st1 : MachineState}, Match (KV.envAt k g st.data) wKV.S4 st1.data →
      rspOf st1.data = r.c.R → st1.data.df = st.data.df → reg st1.data .r12 = reg st.data .r12 →
      reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 → MulMid r.c r.aa r.ab r.ac t.abandon st1.data :=
    fun hm hr hdf h12 hbp h15 ↦ MulMid.abandon P.op M (leaf_kept' hA hm)
      (leaf_mem P hA KV_ok hg hm exit_leaves.2.1 (by decide)) (flag_byte KV_ok.rs hg hm wr_ab.2.1)
      hr (hdf.trans M.df) h12 hbp h15
  refine At2.walkE Y.ok hp hA (Y.cut_cell Y.ranges hg rfl hIn) wKV ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, rfl, trivial,
    rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc', hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hU, hL, hO, hFn, hB, hP, hz, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false', and_true] at hc'
  · -- own, unwritten: kept
    obtain ⟨ho, hu⟩ := hc'
    exact toKZ hm hpc ok_KV_KZ.1 (obs_unwritten_own hu ho) fun hr hdf h12 hbp h15 ↦
      MulMid.frame P.op M (leaf_kept' hA hm)
        (leaf_back P hA KV_ok hg hm (edgeOk2_writes ok_KV_KZ.1) (by decide)) hr (hdf.trans M.df)
        h12 hbp h15
  · obtain ⟨hne, ho, hu⟩ := hc'
    exact toKG0 hm hpc ok_KV_KG0 hne (obs_event (.inl hu) ho)
  · obtain ⟨hfe, ho, hu⟩ := hc'
    have hk := call_keep wKV.S2 (by simp)
    exact toGrow hm hfe hpc ok_KV_KG0c.1 ok_KV_KG0c.2.1 ok_KV_KG0c.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inl hu) ho)
  · -- written: kept
    obtain ⟨hnl, hnu⟩ := hc'
    have hw : cl.state = .written := by
      cases h : cl.state <;> simp_all
    exact toKZ hm hpc ok_KV_KZ.2.1 (obs_written hw) fun hr hdf h12 hbp h15 ↦
      MulMid.frame P.op M (leaf_kept' hA hm)
        (leaf_back P hA KV_ok hg hm (edgeOk2_writes ok_KV_KZ.2.1) (by decide)) hr (hdf.trans M.df)
        h12 hbp h15
  · -- own, linked, zero: the zero's path
    obtain ⟨hz1, ho, hl, -⟩ := hc'
    have hobs := obs_linked_own hl ho
    exact to_zero hA KV_ok hg hm hpc (exit_leaves.2.2.2 _ (by simp))
      (by rw [vk, hobs]; exact hz1) fun hr hdf h12 hbp h15 ↦ by
        rw [s1, hobs]; exact hAbM hm hr hdf h12 hbp h15
  · -- own, linked, not zero: `get(c)`
    obtain ⟨hz1, ho, hl, -⟩ := hc'
    have hobs := obs_linked_own hl ho
    exact hCE (AtP.plain hA KV_ok CE_ok rfl hg hm hpc ok_KV_CE ⟨rfl, rfl, rfl, rfl⟩
      fun _ hr hdf h12 hbp h15 ↦ ⟨hgk, (by rw [s1, hobs]; exact hAbM hm hr hdf h12 hbp h15), hX0,
        (by rw [vk, hobs]; exact hLk), (by rw [vk, hobs]; exact hz1)⟩)
  · obtain ⟨hne, hb1, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next (kc r ha) = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toKG0 hm hpc ok_KV_KG0 hne (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hfe, hb1, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next (kc r ha) = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wKV.S2 (by simp)
    exact toGrow hm hfe hpc ok_KV_KG0c.1 ok_KV_KG0c.2.1 ok_KV_KG0c.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hne, hp2, -, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next (kc r ha) = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact toKG0 hm hpc ok_KV_KG0 hne (obs_event (.inr ⟨hl, hin⟩) ho)
  · obtain ⟨hfe, hp2, -, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next (kc r ha) = false := by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hk := call_keep wKV.S2 (by simp)
    exact toGrow hm hfe hpc ok_KV_KG0c.1 ok_KV_KG0c.2.1 ok_KV_KG0c.2.2 hk.1 hk.2.1 hk.2.2
      (obs_event (.inr ⟨hl, hin⟩) ho)
  · -- linked, in the next segment's first frame: given up on
    obtain ⟨hp2, hp1, ho, hl, -⟩ := hc'
    have hin : inRange t.seg.next (kc r ha) = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact toKZ hm hpc ok_KV_KZ.2.2 (obs_linked_next hl ho hin) fun hr hdf h12 hbp h15 ↦
      MulMid.abandon P.op M (leaf_kept' hA hm)
        (leaf_mem P hA KV_ok hg hm (edgeOk2_writes ok_KV_KZ.2.2) (by decide))
        (flag_byte KV_ok.rs hg hm wr_ab.2.2.1) hr (hdf.trans M.df) h12 hbp h15

/-- **From `KG0`**: to the event's slot (`KGS`). -/
theorem from_KG0 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KG0 (QKG0 r ha) g st)
    (hKGS : ∀ {g' st'}, AtP k r KGS (QKGS r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hQE, hX, hL⟩ := hA.p
  refine At2.walkE Y.ok hp hA (Y.cut0 hQE.1 rfl) wKG0 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hKGS (AtP.toEvent P hA hQE KG0_ok KGS_ok rfl hm hpc ok_KG0_KGS
    (edgeOk2_writes ok_KG0_KGS) fun d h ↦ ⟨h, hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl),
      hL.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)

/-- **From `KGS`**: the event pushed, `KZ`. -/
theorem from_KGS (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre)
    (hev : r.s.observe (kc r ha) = ((r.s.slot (kc r ha)).1,
      (r.s.slot (kc r ha)).2.event (.unwritten (kc r ha))))
    (hA : AtP k r KGS (QKGS r ha) g st)
    (hKZ : ∀ {g' st'}, AtP k r KZ (QKZ r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hQS, hX, hL⟩ := hA.p
  have hg := hQS.1
  have hc := kc_lt r ha P.pre.aaLt P.pre.abLt
  refine At2.walkE Y.ok hp hA (Y.cut_ev hQS rfl) wKGS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : r.Gh (gOf [] (KGS.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have hv : ((Sym.un .trunc .W32 (.var 75)).eval (KGS.envAt k g st.data)).toNat = kc r ha := by
    show (UnOp.apply .trunc .W32 (g 75)).toNat = _
    rw [hX.2, Get.trunc32 hc, toNat_ofNat_lt (by omega)]
  exact hKZ (AtP.pushEvent (σ := []) P hA hQS KGS_ok KZ_ok rfl hm hpc ok_KGS_KZ
    ⟨rfl, rfl, rfl, rfl⟩ (edgeOk2_writes ok_KGS_KZ) wr_ev.1 wr_ev.2.1 wr_ev.2.2.1 hv hc
    fun M2 ↦ ⟨hg', (by rw [s1, hev]; exact M2), hX.1.of (gOf_var rfl) (gOf_var rfl),
      (by rw [vk, hev]; exact hL.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl))⟩)

/-- **From `KZ`**: the zero test of `k`'s lanes: the zero's path, or `get(c)`'s entry. -/
theorem from_KZ (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KZ (QKZ r ha) g st)
    (hCE : ∀ {g' st'}, AtP k r CE (QCE r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hX0, hL⟩ := hA.p
  have hz := Get.zero_eval (env := KZ.envAt k g st.data) (v := vk r ha) (y := .var 81)
    (x := .var 80) (e := .var 82) hL.2.1 hL.1 hL.2.2
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wKZ ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc', hpc⟩ := hl
  all_goals
    have h0 : (!(SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.var 81) (.var 80)) (.var 82))
      (.lit 0)).eval (KZ.envAt k g st.data)) = _ := hc'.1
    rw [hz] at h0
  · have hsame := leaf_none hA hm (edgeOk2_writes ok_KZ_CE)
    exact hCE (AtP.plain hA KZ_ok CE_ok rfl hg hm hpc ok_KZ_CE ⟨rfl, rfl, rfl, rfl⟩
      fun hg' hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p)
        hr (hdf.trans M.df) h12 hbp h15, hX0.of (gOf_var rfl) (gOf_var rfl),
        hL.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl), by simpa using h0⟩)
  · have hsame := leaf_none hA hm exit_leaves.2.2.1
    exact to_zero hA KZ_ok hg hm hpc (exit_leaves.2.2.2 _ (by simp)) (by simpa using h0)
      fun hr hdf h12 hbp h15 ↦
      MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
