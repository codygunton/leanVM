module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsB

/-!
# `segments::run`'s dispatch's preparation (x86-64): the outputs' block, to the launch

The steps `1960` to `2006`:

- `put_next`: the closure's captures stored; `584 segs` past `isize::MAX` stops the run
  (`handle_error`, `4927`), else `__rust_alloc(584 segs, 8)` returns to `cOuts` (`segs` is at least
  `2`, so the branch for an empty `Vec` is not taken);
- `outs_next`: a null block stops the run (`4929`), else the outputs' `Vec` and the closure's
  environment are stored, to `cLaunch`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- At `cOuts`: the outputs' block at ghost `58`, or null. -/
def POuts [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' nh ob, Mid c r (ob ++ newBlks r nh g) σ' g m ∧ Tabs c r nh g m.dmem ∧
    ((g 58 = 0 ∧ ob = []) ∨ (g 58 ≠ 0 ∧ ob = [(g 58, 584 * r.segs)]))

/-- At `cLaunch`: the outputs' block at ghost `58`, their capacity at `61`. -/
def PLaunch [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' nh, Mid c r ((g 58, 584 * r.segs) :: newBlks r nh g) σ' g m ∧ Tabs c r nh g m.dmem ∧
    g 61 = BitVec.ofNat 64 r.segs

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {E : Env}

/-- A value tested against `0`. -/
theorem cond_nzS {s : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = b) :
    s.eval E = 0#64 ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self] at h
  subst h
  simp

/-- `584 segs`. -/
theorem outsSize_eval {n : Nat} (h : E.vars 46 = BitVec.ofNat 64 n) :
    outsSize.eval E = BitVec.ofNat 64 (584 * n) := by
  show BinOp.apply .mul .W64 (E.vars 46) (BitVec.ofNat 64 584) = _
  rw [h, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]

/-- The outputs' size is at most `isize::MAX` on the branch past the test. -/
theorem segs_le {n : Nat} (h : E.vars 46 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hc : (SBool.and (.not (.cmp .ult .W64 (.var 46) (.lit 15793445268586944)))
      (.not (.cmp .eq .W64 (.var 46) (.lit 15793445268586944)))).eval E = false) :
    n ≤ 15793445268586944 := by
  have hc' : (!(CmpOp.apply .ult .W64 (E.vars 46) (BitVec.ofNat 64 15793445268586944)) &&
      !(CmpOp.apply .eq .W64 (E.vars 46) (BitVec.ofNat 64 15793445268586944))) = false := hc
  have hN : 15793445268586944 < 2 ^ 64 := by norm_num
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn hN, ProverX64V3Clmul.Trace.eq_apply hn hN] at hc'
  by_contra hgt
  have h1 : ¬ n < 15793445268586944 := fun h' ↦ hgt (Nat.le_of_lt h')
  have h2 : ¬ n = 15793445268586944 := fun h' ↦ hgt (Nat.le_of_eq h')
  rw [decide_eq_false h1, decide_eq_false h2] at hc'
  exact absurd hc' (by decide)

end

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}

/-! ## The tables across a leaf and `__rust_alloc` -/

/-- **The tables across a leaf** that writes the frame below `R + 1744`. -/
theorem Tabs.leaf (hL : Layout c) (hr : FxOk c r yp es bl) {nh : GPowHdr}
    {g g' : Nat → BitVec 64} {d d1 : DataMem} (h : Tabs c r nh g d) {ob : List Region}
    {σ : RtState} (hso : Sofar c σ (ob ++ newBlks r nh g ++ r.lv) r.tb d)
    {lim : List (Nat × Nat × Nat)}
    (hl : Leaf c σ (ob ++ newBlks r nh g ++ r.lv) r.tb lim d d1)
    (hq : ∀ q ∈ lim, q.2.2 ≤ 1752) (h57 : g' 57 = g 57) (h59 : g' 59 = g 59)
    (h60 : g' 60 = g 60) : Tabs c r nh g' d1 := by
  have hnb : ∀ b ∈ newBlks r nh g, b ∈ σ.live := fun b hb ↦
    hso.live_of_lv (List.mem_append_left _ (List.mem_append_right _ hb))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ParOk
    rw [h59, h60]
    exact h.par
  · rw [h57]
    exact h.copy.leaf hso hl fun b hb ↦ hnb b (List.mem_append_right _ hb)
  · exact gpow_obj_leaf hL h.mem (fun b hb ↦ hnb b (List.mem_append_left _ hb)) hso hl
  · exact gpow_leaf (o := 1744) h.out (by decide)
      (fun b hb ↦ hso.live_of_lv (List.mem_append_right _ (hr.tableLv b hb))) hso hl
      fun q hq' ↦ .inl (hq q hq')

/-- **The tables across a callee** that is given nothing. -/
theorem Tabs.call (hL : Layout c) (hr : FxOk c r yp es bl) {nh : GPowHdr}
    {g g' : Nat → BitVec 64} {m1 m2 : MachineData} (h : Tabs c r nh g m1.dmem)
    {σ1 σ2 : RtState} (hso : Sofar c σ1 (newBlks r nh g ++ r.lv) r.tb m1.dmem)
    (hrsp : rspOf m1 = c.R - 8#64)
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ1 σ2 (fun _ ↦ False) m1 m2)
    (h57 : g' 57 = g 57) (h59 : g' 59 = g 59) (h60 : g' 60 = g 60) : Tabs c r nh g' m2.dmem := by
  have hnb : ∀ b ∈ newBlks r nh g, b ∈ σ1.live := fun b hb ↦
    hso.live_of_lv (List.mem_append_left _ hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ParOk
    rw [h59, h60]
    exact h.par
  · rw [h57]
    exact h.copy.call hso hrsp hpost (fun b hb ↦ hnb b (List.mem_append_right _ hb))
      fun _ _ _ _ h ↦ h
  · exact gpow_obj_call hL h.mem (fun b hb ↦ hnb b (List.mem_append_left _ hb)) hso hrsp hpost
  · exact gpow_call (o := 1744) h.out (by decide)
      (fun b hb ↦ hso.live_of_lv (List.mem_append_right _ (hr.tableLv b hb))) hso hrsp hpost
      (fun _ _ h ↦ h) fun _ _ _ _ h ↦ h

/-! ## `1960`: the outputs' block -/

/-- **From `cPut`**: the captures stored, `__rust_alloc(584 segs, 8)` returns to `cOuts`, or a
stop. -/
theorem put_next (hp : Placed code c.k) (hL : Layout c)
    (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame)) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cPut (PPut c r) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cOuts (POuts c r) g' st') st := by
  obtain ⟨σ', nh, hM, hT⟩ := hA.p
  obtain ⟨-, rs0, -, -, hok, hcv, hrsp⟩ := ok_Put
  obtain ⟨-, -, -, -, -, -, -, hw, -⟩ := prep_within
  obtain ⟨rd, rs⟩ := wPut_callRegs
  have h46 : (cPut.envAt c.k g st.data).vars 46 = BitVec.ofNat 64 r.segs := hM.ghosts.segs
  have h2 := hr.segs2
  have hsize : r.segs ≤ 15793445268586944 →
      (outsSize.eval (cPut.envAt c.k g st.data)).toNat = 584 * r.segs := fun hle ↦ by
    rw [outsSize_eval h46, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 584 hle) (by norm_num))]
  refine At2.walk hp hA wPut ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
    fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4927`: the size past `isize::MAX`
    obtain ⟨lf, l, ri, hw, hs, hl⟩ := wStop4927_ok
    exact (Merge.stop_leaf_frame hp hA (pc_sc _ _ _ _) hM.sofar hm rs0 hw hs hl hpc).mono
      fun _ h ↦ .inl h
  · -- no segment: at least two
    have h0 := (cond_nzS (s := outsSize) hc.1).mpr rfl
    have h1 := hsize (segs_le h46 hr.segsLt hc.2.1)
    rw [h0] at h1
    exact absurd h1 (by rw [show (0#64).toNat = 0 from rfl]; omega)
  · -- the allocation
    have hle := segs_le h46 hr.segsLt hc.2.1
    refine (alloc_next hL hRA hr (A := cPut) (B := cOuts) rfl rfl hA hM hm hrsp hw lim_cap rfl hpc
      (n := 584 * r.segs) (by omega) ((congrArg BitVec.toNat (hm.regs .rdi _ rd)).trans (hsize hle))
      (hm.regs .rsi _ rs) (σ := []) (x := 58) (fun q hq ↦ by cases hq) (by decide) hok hcv
      (P' := POuts c r) fun st2 σ2 ob hl1 hrsp1 hM1 hpost hM2 hcase ↦ ?_).mono fun _ h ↦ h.symm
    have hoff : ∀ j, j ≠ 58 → gC [] [(.rax, 58)] [] (cPut.envAt c.k g st.data) st2.data j = g j :=
      fun j hj ↦ gC_off (fun _ ↦ rfl) (fun q hq ↦ by cases hq) fun q hq ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        exact Ne.symm hj
    refine ⟨σ2, nh, ob, ?_, ?_, hcase⟩
    · unfold newBlks
      rw [hoff 57 (by decide)]
      exact hM2
    · exact (hT.leaf hL hr (ob := []) (g' := g) hM.sofar hl1 (by decide) rfl rfl rfl).call hL hr
        hM1.sofar hrsp1 hpost (hoff 57 (by decide)) (hoff 59 (by decide)) (hoff 60 (by decide))

/-! ## `1988`: to the launch -/

/-- **From `cOuts`**: a null block stops the run, else `cLaunch`. -/
theorem outs_next (hp : Placed code c.k) (hL : Layout c) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cOuts (POuts c r) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cLaunch (PLaunch c r) g' st') st := by
  obtain ⟨σ', nh, ob, hM, hT, hcase⟩ := hA.p
  obtain ⟨-, rs0, hok, hcv⟩ := ok_Outs
  obtain ⟨-, -, -, -, -, -, -, -, hw⟩ := prep_within
  refine At2.walk hp hA wOuts ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4929`: the block is null
    obtain ⟨lf, l, ri, hw, hs, hl⟩ := wStop4929_ok
    exact (Merge.stop_leaf_frame hp hA (pc_sc _ _ _ _) hM.sofar hm rs0 hw hs hl hpc).mono
      fun _ h ↦ .inl h
  · have hnz : g 58 ≠ 0 := fun h ↦ absurd ((Merge.cond_nz hc.1).mp h) (by decide)
    obtain rfl : ob = [(g 58, 584 * r.segs)] := hcase.elim (fun h ↦ absurd h.1 hnz) fun h ↦ h.2
    refine .done _ (.inr ⟨_, pc_next hL (A := cOuts) (B := cLaunch) rfl rfl hA hM hm hw lim_env.1
      lim_env.2 hpc (σ := σOuts1) (by decide) hok hcv (P' := PLaunch c r) fun hM1 hl ↦ ?_⟩)
    have hoff : ∀ j, j ≠ 61 → gOf σOuts1 (cOuts.envAt c.k g st.data) j = g j := fun j hj ↦
      gOf_off (fun _ ↦ rfl) fun q hq ↦ by
        simp only [σOuts1, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact Ne.symm hj
    refine ⟨σ', nh, ?_, ?_, ?_⟩
    · unfold newBlks
      rw [hoff 57 (by decide), hoff 58 (by decide)]
      exact hM1
    · exact hT.leaf hL hr hM.sofar hl (by decide) (hoff 57 (by decide)) (hoff 59 (by decide))
        (hoff 60 (by decide))
    · exact (show gOf σOuts1 (cOuts.envAt c.k g st.data) 61 = g 46 from rfl).trans hM.ghosts.segs

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
