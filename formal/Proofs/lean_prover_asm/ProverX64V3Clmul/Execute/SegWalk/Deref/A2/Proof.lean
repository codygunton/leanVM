module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Deref.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Seg
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public import ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA.Spec
public import ProverX64V3Clmul.Execute.SegWalk.GLog.DerefB.Spec
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a2`: `A2Spec`

From `a2`'s entry (5456) under `A2Pre`, on the copies' contracts (`CopySpec`, `GLog.Spec` at every
cut of the handler; `GLog.DerefA.spec` and `GLog.DerefB.spec` give them from the callees'):

`a2_spec_of` takes `derefA`'s from `GLog.DerefA.spec` (`derefA_copy`) and `derefB`'s from
`GLog.DerefB.spec` (`derefB_copy`).

1. `derefA`, `g_log_below(p, MAX_CELLS)`: at its join (6305) the logarithm `e` in R12, then
   `join_run`: `e + o2` below `MAX_CELLS` to `a3`'s entry (6485) with `A3Pre`
   (`a2Res_lt`), else on to the power (6312, `a2Res_ge`); at its miss the power (`a2Res_none`);
2. `tail_spec`: from 6312, `p · g^o2` (`pow_entry`, `prod_run`) and `derefB` at 6372: its join is
   `a3`'s entry with `A3Pre`, its miss (9913) `miss_spec`'s error exit (9580) with `WildPointer`.

The machine between the cuts is the kit's (`Seg.lean`); the model's terms on `SegMem` change only
by `rw` with `Model.lean`'s lemmas over `[Machine M]` and the copies' equations.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells Fault)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back (Keeps frame_nums)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC pctx)
open ProverX64V3Clmul.Execute.SegWalk.GLog (GWords GLogEnd)
open ProverX64V3Clmul.Pool.GPowers (powAcc kOf_powAcc)
open ProverX64V3Clmul.Execute.SegWalk (gLogRes)

@[expose] public section

/-- **A copy's contract at every cut of the handler**: at the handler's context on the machine
`s'` at `m` (`pctx`), from a handler's frame there, the words `GWords`, RDI the segment (if `rdi`),
the key `x` at the copy's place: `GLog.Spec` with the bound `MAX_CELLS`. -/
def CopySpec [Host] (E : RunCfg) (k : Nat) (cp : GLog.Copy) (c : OpCtx) (rdi : Bool) : Prop :=
  ∀ (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow) (tb' : Option GPowHdr) (m : MachineData)
    (x : K), HIn E (pctx c σ' h' s' tb' m) → CacheSound s' → HFrame (pctx c σ' h' s' tb' m) → GWords (pctx c σ' h' s' tb' m) m.dmem →
    (rdi = true → reg m .rdi = c.sa) → cp.key.Key (pctx c σ' h' s' tb' m) m x →
    GLog.Spec E k cp (pctx c σ' h' s' tb' m) x maxCells

/-- `A2Spec`'s end: `a3`'s entry with `A3Pre`, the error exit, or a stop entry. -/
def A2Post [Host] [Kraken.Labels] (ρ : RunCfg) (k : Nat) (c : OpCtx) (o2 o3 : Nat) (mode : DerefMode) (pAddr : K)
    (p : E) (s : SegMem GPow) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 6485) ∧ ∃ a2 s2,
    a2Res (s.gLogBelow pAddr maxCells) pAddr o2 p = .ok (a2, s2) ∧
    A3Pre c o3 mode a2 s2 st.data) ∨
  (st.pc = Host.addrOf (k + 9580) ∧ ∃ f,
    a2Res (s.gLogBelow pAddr maxCells) pAddr o2 p = .error f ∧
    OpErrOut c (fw c) (faultTag f) 9580 st.data) ∨ ρ.Stp st

end

public section

/-- The handler's context's machine. -/
theorem pctx_s (c : OpCtx) (σ : RtState) (h : SegHdrs) (s : SegMem GPow) (tb : Option GPowHdr)
    (m : MachineData) : (pctx c σ h s tb m).s = s := rfl

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx}

/-- **A dirty byte of the miss's error path is `fw`'s**: the return slot, `48(%rsp)`, `112`, the
error, the fault (its tag and `p`'s coordinates, `528` to `560`). -/
theorem dirty_fw (H : OpPre c) {p : BitVec 64} (hp : ErrCall.DirtyN 32 c.R p) : fw c p := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  have hfn := frame_nums H
  simp only [ErrCall.dirtyE, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
  · left
    have e : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · exact .inr ⟨(48, 8), by simp, frame_mem H (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(112, 8), by simp, frame_mem H (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(192, errBytes), by simp, frame_mem H (by decide) (by decide) (by omega)
      (by simp only [errBytes]; omega)⟩
  · exact .inr ⟨(528, 32), by simp, frame_mem H (by decide) (by decide) (by omega) (by omega)⟩

/-- `e + o2`'s store at 6309 is `aW`'s. -/
theorem store_aW (H : OpPre c) {q : BitVec 64} (h1 : (c.R - 8#64).toNat + 40 ≤ q.toNat)
    (h2 : q.toNat < (c.R - 8#64).toNat + 48) : aW c q := by
  have hfn := frame_nums H
  have e : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
  rw [e] at h1 h2
  exact .inr (frame_mem H (o := 32) (by decide) (by decide) (by omega) (by omega))

/-- **`derefB`'s miss** (9913) under `Early`: `ExecError::new` of `WildPointer`, the error exit
(9580) with `OpErrOut`. -/
theorem miss_spec (hpl : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    {mode : DerefMode} {s2 : SegMem GPow} {d : MachineData} (E : Early c mode s2 d) (hroom : Room ρ s2 1 1) :
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9580) ∧ OpErrOut c (fw c) 1 9580 st.data) ∨ ρ.Stp st)
      ⟨d, Host.addrOf (k + 9913)⟩ := by
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := E.step
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_E
  refine ErrCall.err_spec hR hF (i := 9913) (ret := 9926) (x := 9580) (o := 528) (t := 1) hpl hE H
    (by decide) (fun _ ↦ dirty_fw H) E.toOpEnd hs0 hra hOn hFr hlk hro (E.toMid.hin H hI hs0 hroom) E.entry E.own E.progW
    (pc_kept H E.toOpEnd) (by decide) (by decide) (by decide) (by decide) wE
    ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ (fun env d' hreg _ _ hm ↦ ?_)
    (.inr ⟨_, _, _, wEX, ok_EX⟩) fun _ ↦ trivial
  -- `WildPointer`'s tag `1`, stored by the walk at `528(%rsp)`.
  have hbw := hm.bytesAt_write (r := 0) (o := 536) (n := 4) (v := .lit 1)
    (b := c.R - 8#64) (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_E_tag
  show WordAt d'.dmem (c.R + BitVec.ofNat 64 528) 4 1
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  rw [show c.R + BitVec.ofNat 64 528 = c.R - 8#64 + BitVec.ofNat 64 536 from
    (FrameAddress.sub8_add _ 536 (by decide)).symm, hbw i (by simpa using hi)]
  interval_cases i <;> rfl

/-- **From the power's start** (6312), the machine `s1` at a cut after `derefA`: `p · g^o2`,
`derefB` at 6372, its join `a3`'s entry with `A3Pre`, its miss the error exit; the model's `a2`
the second logarithm's (`hmod`). -/
theorem tail_spec (hpl : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hB : CopySpec ρ k GLog.derefB c false) {o2 o3 : Nat} {mode : DerefMode} {pAddr : K} {p : E}
    {s : SegMem GPow} {m : MachineData} (A : A2Pre c o2 o3 mode pAddr p s m) {σ1 : RtState}
    {h1 : SegHdrs} {tb1 : Option GPowHdr} (hw : MidStep c s σ1 h1 tb1 m) {σc : RtState}
    {hc : SegHdrs} {s1 : SegMem GPow} {tbc : Option GPowHdr} {st : MachineState}
    (hS : (rcOf c s m σ1 h1 tb1).Seg σc hc s1 tbc st.data) (hr : rspOf st.data = c.R)
    (hdf : st.data.df = false) (hpc : st.pc = Host.addrOf (k + 6312))
    (hfr : ∀ q, InRange (frameReg c.R).1 (frameReg c.R).2 q → ¬ aW c q →
      st.data.dmem.get? q = m.dmem.get? q)
    (hbx : reg st.data .rbx = pAddr.lane.toBitVec) (ho2 : (reg st.data .r13).toNat % 2 ^ 32 = o2)
    (h15 : reg st.data .r15 = reg m .r15) (hbp : reg st.data .rbp = reg m .rbp) (hK : Keeps s s1)
    (hRg : SegMem.SameRanges s s1) (hcs : CacheSound s1) (hr0 : Room ρ s 1 1) (hr1 : Room ρ s1 1 1)
    (hmod : a2Res (s.gLogBelow pAddr maxCells) pAddr o2 p =
      gLogRes (s1.gLogBelow (pAddr * g ^ o2) maxCells) (.wildPointer p)) :
    Eventually ρ.tr (A2Post ρ k c o2 o3 mode pAddr p s) st := by
  have E := A.toEarly
  have P := pre_of H E.toMid hw
  have hL : LoopOk c.R st.data.dmem := loopOk_of_seg P hS hr hdf
    ⟨frame_word H hfr (by decide) (by decide) (by decide) E.c27.1,
      frame_word H hfr (by decide) (by decide) (by decide) E.c27.2⟩
  have hI0 := E.toMid.hin H hI hw.1 hr0
  refine pow_entry hpl hR hI0 rfl hL ⟨rfl, hr, hdf⟩ hpc ho2 fun st3 hpc3 Q3 hcx3 hk3 ↦
    prod_run hpl hR hI0 rfl hL Q3 hpc3 fun st4 hpc4 Q4 h12 hk4 ↦ ?_
  -- At `derefB`'s entry (6372): R12 `p · g^o2`.
  obtain ⟨d4, pc4⟩ := st4
  dsimp only at hpc4 Q4 h12 hk4 ⊢
  subst hpc4
  have hbx3 : reg st3.data .rbx = pAddr.lane.toBitVec := (hk3 .rbx (by simp [powKept])).trans hbx
  have hx : reg d4 .r12 = (pAddr * g ^ o2).lane.toBitVec := by
    have hk : ProverAsm.FieldE.kOf
        (ProverAsm.FieldE.mul64 pAddr.lane.toBitVec (powAcc 1#64 2#64 o2)) = pAddr * g ^ o2 := by
      rw [ProverAsm.FieldE.kOf_mul64, kOf_powAcc, ProverAsm.FieldE.kOf_lane]
      show pAddr * ((1 : K) * _) = _
      rw [one_mul]
      rfl
    rw [h12, hbx3, hcx3, ← hk]
    rfl
  have hr4 : rspOf d4 = c.R := Q4.2.1
  have hS4 := seg_congr (d' := d4) hS Q4.1
  have hz := RowKit.RC.Seg.hf P hS4 hr4 Q4.2.2
  have hfr4 : ∀ q, InRange (frameReg c.R).1 (frameReg c.R).2 q → ¬ aW c q →
      d4.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦ by rw [Q4.1]; exact hfr q h1 h2
  have h15' : reg d4 .r15 = reg m .r15 :=
    (hk4 .r15 (by simp [prodKept])).trans ((hk3 .r15 (by simp [powKept])).trans h15)
  have hbp' : reg d4 .rbp = reg m .rbp :=
    (hk4 .rbp (by simp [prodKept])).trans ((hk3 .rbp (by simp [powKept])).trans hbp)
  have hgw : GWords (pctx c σc hc s1 tbc d4) d4.dmem :=
    ⟨frame_word0 H hfr4 E.segW, frame_word H hfr4 (by decide) (by decide) (by decide) E.cacheW,
      hz.on.held.full.g⟩
  -- After `derefB`: `Early` at its end.
  have after : ∀ {s2 : SegMem GPow} {d5 : MachineData},
      GLogEnd (pctx c σc hc s1 tbc d4) GLog.derefB s2 d5 → Keeps s1 s2 → SegMem.SameRanges s1 s2 → CacheSound s2 → Early c mode s2 d5 :=
    fun G5 hK2 hR2 hC2 ↦ by
      obtain ⟨σ5, h5, tb5, hst5⟩ := G5.step
      have hS5 := seg_trans hF hI.rt P hS4 hr4 hst5 (fun q hq ↦ hq.elim
        (fun h : scratchRet d4 (c.S + 8) q ↦ Or.inl (by
          unfold scratchRet at h ⊢; rw [hr4] at h
          show InRange (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) q
          rw [E.rsp]; exact h))
        (fun h : InRange (c.R + BitVec.ofNat 64 32) 8 q ↦
          Or.inr ⟨aW_frame H (.inr h), aW_rows H (.inr h)⟩)) hK2.own
      exact early_of_seg H E hw hS5 G5.rsp G5.df ((G5.saved .r15 (by simp [GLog.derefB])).trans h15')
        ((G5.saved .rbp (by simp [GLog.derefB])).trans hbp')
        (fun q h1 h2 ↦ (G5.keep q h1 (fun h ↦ h2 (.inl h)) (fun h ↦ h2 (.inr h))).trans
          (hfr4 q h1 h2)) (hK.trans hK2) (hRg.trans hR2) hC2
  have hI4 : HIn ρ (pctx c σc hc s1 tbc d4) := (early_of_seg H E hw hS4 hr4 Q4.2.2 h15' hbp' hfr4 hK hRg hcs).toMid.hin H hI
    (midStep_of_seg H E.toMid hw hS4 hr4 Q4.2.2 hK).1 hr1
  have hR2 := SegMem.gLogBelow_ranges s1 (pAddr * g ^ o2) maxCells
  have hC2 := hcs.gLogBelow hz.on.held.inv (pAddr * g ^ o2) (b := maxCells) (by decide)
  refine (hB σc hc s1 tbc d4 (pAddr * g ^ o2) hI4 hcs hz hgw (fun h ↦ absurd h (by decide)) hx).bindR
    fun st5 h5 ↦ ?_
  rcases h5 with ⟨hpc5, e2, s2, hq2, hres, G5⟩ | ⟨hpc5, hnone, G5⟩ | hstop
  · -- The join: `a3`'s entry.
    rw [pctx_s] at hq2
    have hK2 : Keeps s1 s2 := by
      have := keeps_gLogBelow s1 (pAddr * g ^ o2) maxCells
      rw [hq2] at this
      exact this
    rw [hq2] at hR2 hC2
    have E5 := after G5 hK2 hR2 hC2
    refine .done _ (.inl ⟨hpc5, e2, s2, by rw [hmod, hq2, gLogRes_some],
      { E5 with
        a2Lt := gLogBelow_lt (s := s1) (x := pAddr * g ^ o2) (b := maxCells) (by rw [hq2])
        a2W := hres
        o3W := frame_word H (fun q h1 h2 ↦ (G5.keep q h1 (fun h ↦ h2 (.inl h))
          (fun h ↦ h2 (.inr h))).trans (hfr4 q h1 h2)) (by decide) (by decide) (by decide)
          A.o3W
        o3Lt := A.o3Lt }⟩)
  · -- The miss: `WildPointer`.
    rw [pctx_s] at hnone G5
    have E5 := after G5 (keeps_gLogBelow s1 (pAddr * g ^ o2) maxCells) hR2 hC2
    obtain ⟨d5, pc5⟩ := st5
    dsimp only at hpc5 E5 ⊢
    subst hpc5
    refine (miss_spec hpl hR hF hI hE H E5 (hr1.same (gLogBelow_uses _ _ _))).monoR fun st6 h6 ↦ ?_
    rcases h6 with ⟨hpc6, hO⟩ | hs
    · exact .inr (.inl ⟨hpc6, .wildPointer p, by rw [hmod]; exact gLogRes_none hnone _, hO⟩)
    · exact .inr (.inr hs)
  · exact .done _ (.inr (.inr hstop))

/-- **`a2`'s contract**, the code placed at `k`, `ExecError::new`'s and the copies' contracts
given. -/
theorem a2_spec (hpl : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hA : CopySpec ρ k GLog.derefA c true) (hB : CopySpec ρ k GLog.derefB c false) :
    A2Spec ρ k c := by
  intro o2 o3 mode pAddr p s m A hroom
  show Eventually ρ.tr (A2Post ρ k c o2 o3 mode pAddr p s) _
  have E := A.toEarly
  obtain ⟨σ1, h1, tb1, hw⟩ := E.step
  have P := pre_of H E.toMid hw
  have hS0 : (rcOf c s m σ1 h1 tb1).Seg σ1 h1 s tb1 m := RowKit.RC.Loc.seg P.toLoc
  have hz := RowKit.RC.Seg.hf P hS0 E.rsp E.df
  have hgw : GWords (pctx c σ1 h1 s tb1 m) m.dmem := ⟨E.segW, E.cacheW, hz.on.held.full.g⟩
  -- `derefA`'s step, its writes the callees' stack.
  have seg1 : ∀ {s1 : SegMem GPow} {d1 : MachineData},
      GLogEnd (pctx c σ1 h1 s tb1 m) GLog.derefA s1 d1 → Keeps s s1 →
      ∃ σ2 h2 tb2, (rcOf c s m σ1 h1 tb1).Seg σ2 h2 s1 tb2 d1 := fun G1 hK1 ↦ by
    obtain ⟨σ2, h2, tb2, hst1⟩ := G1.step
    exact ⟨σ2, h2, tb2, seg_trans hF hI.rt P hS0 E.rsp hst1
      (fun q hq ↦ hq.elim Or.inl fun h ↦ False.elim h) hK1.own⟩
  have keep1 : ∀ {s1 : SegMem GPow} {d1 : MachineData},
      GLogEnd (pctx c σ1 h1 s tb1 m) GLog.derefA s1 d1 →
      ∀ q, InRange (frameReg c.R).1 (frameReg c.R).2 q → ¬ aW c q →
        d1.dmem.get? q = m.dmem.get? q :=
    fun G1 q h1 h2 ↦ G1.keep q h1 (fun h ↦ h2 (.inl h)) fun h ↦ False.elim h
  have hI0 := E.toMid.hin H hI hw.1 hroom
  have hu := gLogBelow_uses s pAddr maxCells
  have hRg := SegMem.gLogBelow_ranges s pAddr maxCells
  have hCs := E.cache.gLogBelow hz.on.held.inv pAddr (b := maxCells) (by decide)
  refine (hA σ1 h1 s tb1 m pAddr hI0 E.cache hz hgw (fun _ ↦ A.rdi) A.rbx).bindR fun st1 h1' ↦ ?_
  rcases h1' with ⟨hpc1, e, s1, hq, hres, G1⟩ | ⟨hpc1, hnone, G1⟩ | hstop
  · -- `derefA`'s join (6305): `e + o2`.
    rw [pctx_s] at hq
    rw [hq] at hRg hCs hu
    have hK1 : Keeps s s1 := by
      have := keeps_gLogBelow s pAddr maxCells
      rw [hq] at this
      exact this
    obtain ⟨σ2, h2, tb2, hS1⟩ := seg1 G1 hK1
    have hfr1 := keep1 G1
    have hL1 : LoopOk c.R st1.data.dmem := loopOk_of_seg P hS1 G1.rsp G1.df
      ⟨frame_word H hfr1 (by decide) (by decide) (by decide) E.c27.1,
        frame_word H hfr1 (by decide) (by decide) (by decide) E.c27.2⟩
    have ho2 : (reg st1.data .r13).toNat % 2 ^ 32 = o2 := by
      rw [G1.saved .r13 (by simp [GLog.derefA])]; exact A.r13
    refine join_run hpl hR hI0 rfl hL1 G1.rsp G1.df hpc1 (gLogBelow_lt (s := s) (x := pAddr) (b := maxCells) (by rw [hq])) hres ho2
      fun st2 hcase r2 df2 w2 kp2 k2 kk2 ↦ ?_
    have hS2 := seg_frame P hS1 G1.rsp G1.df kp2 fun q hq ↦ k2 q fun ⟨a, b⟩ ↦
      hq ⟨aW_frame H (store_aW H a b), aW_rows H (store_aW H a b)⟩
    have hfr2 : ∀ q, InRange (frameReg c.R).1 (frameReg c.R).2 q → ¬ aW c q →
        st2.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦
      (k2 q fun ⟨a, b⟩ ↦ h2 (store_aW H a b)).trans (hfr1 q h1 h2)
    have h15 : reg st2.data .r15 = reg m .r15 :=
      (kk2 .r15 (by simp [powKept])).trans (G1.saved .r15 (by simp [GLog.derefA]))
    have hbp : reg st2.data .rbp = reg m .rbp :=
      (kk2 .rbp (by simp [powKept])).trans (G1.saved .rbp (by simp [GLog.derefA]))
    rcases hcase with ⟨hpc2, hsm⟩ | ⟨hpc2, hbig⟩
    · -- Below `MAX_CELLS`: `a3`'s entry.
      have E2 := early_of_seg H E hw hS2 r2 df2 h15 hbp hfr2 hK1 hRg hCs
      rw [FrameAddress.sub8_add _ 40 (by decide), Nat.mod_eq_of_lt (by omega)] at w2
      exact .done _ (.inl ⟨hpc2, e + o2, s1, by rw [hq, a2Res_lt s1 hsm],
        { E2 with
          a2Lt := hsm
          a2W := w2
          o3W := frame_word H hfr2 (by decide) (by decide) (by decide) A.o3W
          o3Lt := A.o3Lt }⟩)
    · -- Past it: the power.
      exact tail_spec hpl hR hF hI hE H hB A hw hS2 r2 df2 hpc2 hfr2
        ((kk2 .rbx (by simp [powKept])).trans ((G1.saved .rbx (by simp [GLog.derefA])).trans A.rbx))
        (by rw [kk2 .r13 (by simp [powKept]), G1.saved .r13 (by simp [GLog.derefA])]; exact A.r13) h15 hbp hK1 hRg hCs hroom (hroom.same hu)
        (by rw [hq, a2Res_ge s1 hbig, gLogBelow_seg])
  · -- `derefA`'s miss (6312): the power.
    rw [pctx_s] at hnone G1
    have hK1 := keeps_gLogBelow s pAddr maxCells
    obtain ⟨σ2, h2, tb2, hS1⟩ := seg1 G1 hK1
    exact tail_spec hpl hR hF hI hE H hB A hw hS1 G1.rsp G1.df hpc1 (keep1 G1)
      ((G1.saved .rbx (by simp [GLog.derefA])).trans A.rbx)
      (by rw [G1.saved .r13 (by simp [GLog.derefA])]; exact A.r13)
      (G1.saved .r15 (by simp [GLog.derefA])) (G1.saved .rbp (by simp [GLog.derefA])) hK1 hRg hCs hroom (hroom.same hu)
      (by rw [a2Res_none hnone, gLogBelow_seg])
  · exact .done _ (.inr (.inr hstop))

/-- **`derefA`'s contract at every cut**: `GLog.DerefA.spec`, `GPow::find`'s and the cache's insert's
contracts given. -/
theorem derefA_copy (hpl : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hFd : FindE ρ c.rt c.S)
    (hCi : CacheInsertE ρ c.rt c.S) : CopySpec ρ k GLog.derefA c true :=
  fun _ _ _ _ _ _ hI hcs hz hgw hrdi hx ↦ GLog.DerefA.spec hpl hR hF hI hFd hCi hcs hz hgw (hrdi rfl) hx

/-- **`derefB`'s contract at every cut**: `GLog.DerefB.spec`, `GPow::find`'s and the cache's insert's
contracts given. -/
theorem derefB_copy (hpl : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hFd : FindE ρ c.rt c.S)
    (hCi : CacheInsertE ρ c.rt c.S) : CopySpec ρ k GLog.derefB c false :=
  fun _ _ _ _ _ _ hI hcs hz hgw _ hx ↦ GLog.DerefB.spec hpl hR hF hI hFd hCi hcs hz hgw hx

/-- **`a2`'s contract** on the copies' proved contracts: the callees' contracts given. -/
theorem a2_spec_of (hR : ρ.Ok) (hF : ρ.Full) (hpl : Placed code k) (hI : HIn ρ c.toHCtx) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hFd : FindE ρ c.rt c.S) (hCi : CacheInsertE ρ c.rt c.S) :
    A2Spec ρ k c :=
  a2_spec hpl hR hF hI hE H (derefA_copy hpl hR hF hFd hCi) (derefB_copy hpl hR hF hFd hCi)

end

#guard_axioms a2_spec
#guard_axioms a2_spec_of

end ProverX64V3Clmul.Execute.SegWalk.Deref.A2
