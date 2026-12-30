module

public import ProverX64V3Clmul.Execute.SegWalk.ModelUses
public import ProverX64V3Clmul.Execute.SegWalk.RowIn
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Branch
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Env
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Row.End
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: `After` across the logarithms

The taken branch (`Taken/Spec.lean`) runs `g_log_below` twice, inlined, at the handler's context
`RowKit.pctx` of `After`'s machine: `GLog.jumpD` (`d` at `160(%rsp)` below the program's length)
then `GLog.jumpF` (`f` at `32(%rsp)` below `MAX_CELLS`). Here what it needs of the copies (`DLog`,
`FLog`: `GLog.Spec` for the two) and of the misses (`MissSpec`), and `After` across a copy:

- `After.glog`: `After` across a copy whose result's bytes are at most `124(%rsp)`'s `u32`;
- `After.opNext`, `After.lenW`, `After.hframe`, `After.gWords`: the back edge's `OpNext`, the
  program's length, and the copies' frame and words at `After`'s machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Plan Run maxCells)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (pctx)
open ProverX64V3Clmul.Execute.SegWalk.GLog (Copy GLogEnd)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- **`jumpD`'s contract** at any machine `m` of `c`'s context (`GLog.Spec`), its bound `b` the
word at the program's `16` (`lenAddr`), which its entry loads: not wrapping, apart from the walks'
regions, at most `MAX_INDEX`. -/
def DLog [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ σ' h' s tb' m x b, HIn E (pctx c σ' h' s tb' m) → CacheSound s → HFrame (pctx c σ' h' s tb' m) → GLog.GWords (pctx c σ' h' s tb' m) m.dmem →
    GLog.jumpD.key.Key (pctx c σ' h' s tb' m) m x →
    WordAt m.dmem (c.R + 88#64) 8 c.prog → WordAt m.dmem (lenAddr c) 8 b → NoWrap (lenAddr c) 8 →
    (∀ r ∈ GLog.gRegs (pctx c σ' h' s tb' m), Apart (lenAddr c) 8 r.1 r.2) →
    b ≤ ProverAsm.Model.Hints.maxIndex →
    GLog.Spec E k GLog.jumpD (pctx c σ' h' s tb' m) x b

/-- **`jumpF`'s contract** at any machine `m` of `c`'s context, below `MAX_CELLS`. -/
def FLog [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ σ' h' s tb' m x, HIn E (pctx c σ' h' s tb' m) → CacheSound s → HFrame (pctx c σ' h' s tb' m) → GLog.GWords (pctx c σ' h' s tb' m) m.dmem →
    GLog.jumpF.key.Key (pctx c σ' h' s tb' m) m x →
    GLog.Spec E k GLog.jumpF (pctx c σ' h' s tb' m) x maxCells

/-- **A miss's path** from its entry `i` under `After`: `NotAGPower` (tag `3`) at the error exit
9580 (`.LBB520_1586`), or a stop entry. -/
def MissSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (i : Nat) : Prop :=
  ∀ s m, OpPre c → SegMem.SameRanges c.s s → Room E s 1 1 → After c s m →
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9580) ∧ OpErrOut c (fw c) 3 9580 st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + i)⟩

end

public section

variable [Host] {k : Nat} {c : OpCtx} {s : SegMem GPow} {m : MachineData}

omit [Host] in
/-- **`124(%rsp)`'s `u32` is `fw`'s.** -/
theorem fw_124 {p : BitVec 64} (h : InRange (c.R + 124#64) 4 p) : fw c p :=
  .inr ⟨(124, 4), by simp, h⟩

/-- **A frame range off `124(%rsp)`'s `u32`** misses it. -/
theorem off_124 (H : OpPre c) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ 2800)
    (hsep : o + n ≤ 124 ∨ 128 ≤ o) {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 o) n p) :
    ¬ InRange (c.R + 124#64) 4 p := fun h ↦ by
  have h1 := Arith.frame_in H.toHFrame hn hon hp
  have h2 := Arith.frame_in H.toHFrame (o := 124) (k := 4) (by decide) (by decide) h
  omega

/-- **A frame byte from `R` on** is not the return slot `R - 8`. -/
theorem not_slot (H : OpPre c) {p : BitVec 64} (h1 : c.R.toNat ≤ p.toNat) :
    ¬ InRange (c.R - 8#64) 8 p := fun h ↦ by
  have hnw : NoWrap (c.R - 8#64) 8 := by
    have := H.frame.noWrap
    unfold NoWrap at this ⊢
    unfold frameReg frameRegBytes at this
    dsimp only at this
    omega
  have h8 := H.on.rt.1.1
  rw [H.rsp] at h8
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h
  omega

/-- **The bytes a copy writes**: below the frame, or `124(%rsp)`'s `u32`; none of the rows' area
or blocks, no read-only data, the handler's (`c.W`). -/
theorem glogW (H : OpPre c) {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    {rs' : Nat → RowTable} (hrsp : rspOf m = c.R)
    (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m)
    (hra : RowsAt σ' m.dmem c.R s.seg rs') (hro : RowsOffR c rs' h' s tb') {p : BitVec 64}
    (hW : scratchRet m (c.S + 8) p ∨ InRange (c.R + 124#64) 4 p) :
    (¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks rs') p) ∧ c.W p := by
  have h8 := H.on.rt.1.1
  rw [H.rsp] at h8
  obtain ⟨htop, he, -⟩ := Arith.frame_range H.toHFrame (o := 0) (k := 2800) (by decide) (by decide)
  unfold NoWrap at htop
  rw [he] at htop
  rcases hW with h | h
  · have hS := hOn.rt.1.1
    rw [hrsp] at hS
    have hstkNW : NoWrap (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) :=
      stack_noWrap hOn.rt.1
    have e : rspOf m - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
      rw [hrsp, BitVec.ofNat_add]; ring
    have e1 : (rspOf m - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
      rw [hrsp]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
    have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
    rw [e1] at h1
    refine ⟨⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ?_⟩, ?_⟩
    · have h2 := Arith.frame_in H.toHFrame (o := 1152) (k := 304) (by decide) (by decide)
        (rowsArea_wide ha)
      omega
    · have hap : Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
        rw [e, show c.S + 8 + 8 = c.S + 16 by omega]
        exact hro.stack b hb
      exact not_inRange_of_apart' (hra.live b hb).2.2 hstkNW hap hpb h
    · left
      unfold scratchRet at h ⊢
      rw [hrsp, ← H.rsp] at h
      exact h
  · have hF := (Arith.frame_range H.toHFrame (o := 124) (k := 4) (by decide) (by decide)).2.2 p h
    refine ⟨⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ?_⟩, .inr hF⟩
    · have h1 := Arith.frame_in H.toHFrame (o := 124) (k := 4) (by decide) (by decide) h
      have h2 := Arith.frame_in H.toHFrame (o := 1152) (k := 304) (by decide) (by decide)
        (rowsArea_wide ha)
      omega
    · exact not_inRange_of_apart' (hra.live b hb).2.2 H.frame.noWrap (hra.frame b hb) hpb hF

/-- **`After` across a copy of `g_log_below`** from `After`'s machine (`pctx`), its result's
bytes at most `124(%rsp)`'s `u32`, R15 kept, the machine's rows and owners kept. -/
theorem After.glog (H : OpPre c) (A : After c s m) {σ' : RtState} {h' : SegHdrs}
    {tb' : Option GPowHdr} {rs' : Nat → RowTable}
    (hs : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      (rowBlocks c.rs) σ' h' s tb' (rowBlocks rs') c.m0 m)
    (hra : RowsAt σ' m.dmem c.R s.seg rs')
    (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m)
    (hFr : FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb')
    (hlk : ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) (hro : RowsOffR c rs' h' s tb')
    (hnew : RowNew c.m0.dmem m.dmem c.rs rs' 4 (rowFs c)) {cp : Copy} {s' : SegMem GPow} {m' : MachineData}
    (E : GLogEnd (pctx c σ' h' s tb' m) cp s' m')
    (hdst : ∀ p, cp.dst.Bytes (pctx c σ' h' s tb' m) p → InRange (c.R + 124#64) 4 p)
    (h15 : .r15 ∈ cp.kept) (hrows : s'.seg.rows = s.seg.rows) (hown : s'.seg.own = s.seg.own) :
    After c s' m' := by
  have hrsp : rspOf m = c.R := A.rsp
  obtain ⟨σ2, h2, tb2, hS⟩ := E.step
  have hW : ∀ p, (scratchRet m (c.S + 8) p ∨ cp.dst.Bytes (pctx c σ' h' s tb' m) p) →
      (¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks rs') p) ∧ c.W p := fun p hp ↦
    glogW H hrsp hOn hra hro (hp.imp_right (hdst p))
  -- The frame's bytes off `fw` and the return slot: kept by the copy.
  have keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp hfw ↦
    E.keep p hp (fun h ↦ hfw (.inl h)) fun h ↦ hfw (fw_124 (hdst p h))
  have word : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 → o + n ≤ 124 ∨ 128 ≤ o →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v → WordAt m'.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun {o n v} hn hon hsep hw ↦ hw.of_agree fun i hi ↦ by
      have hin := inRange_of_lt (c.R + BitVec.ofNat 64 o) hi
      have h1 := Arith.frame_in H.toHFrame hn hon hin
      exact E.keep _ ((Arith.frame_range H.toHFrame hn hon).2.2 _ hin) (not_slot H (by omega))
        fun h ↦ off_124 H hn hon hsep hin (hdst _ h)
  -- The rows' tables after the copy, and the rows apart from the machine.
  obtain ⟨hra2, hro2⟩ := Arith.rows_of_step (c := { c with rs := rs' }) hS hOn.held hOn.rt.2.2.1 hFr hra
    ⟨hro.seg, hro.empty, hro.table, hro.stack⟩ hrows fun p hp ↦ (hW p hp).1
  have hnew2 : RowNew c.m0.dmem m'.dmem c.rs rs' 4 (rowFs c) :=
    hnew.keep (by decide) hra.tables (Arith.rowBytes_of_step (c := { c with rs := rs' }) hS hOn.held
      hOn.rt.2.2.1 hra ⟨hro.seg, hro.empty, hro.table, hro.stack⟩ fun p hp ↦ (hW p hp).1.2)
  have notTab : ∀ b ∈ rowBlocks rs', b ∉ h'.blocks := fun b hb hbh ↦ by
    have := apart_self_pos (hro.seg b hb b (mem_segRegions hbh))
    have := rowBlocks_pos hb
    omega
  have hst := (OpStep.trans_seg A.entry.2.1 A.entry.2.2 hs hS A.own (hrsp.trans A.entry.1.symm)
    (fun b hb ↦ (H.rows.live b hb).1) (fun b hb ↦ ⟨(hra.live b hb).1, notTab b hb⟩)
    fun b hb z hz ↦ by
      rcases List.mem_append.1 hz with hz | hz
      · exact hro2.seg b hb z (mem_segRegions hz)
      · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
        exact (hro2.table b hb).2 x hx z hzx).mono fun p hp ↦ hp.elim id fun h ↦ (hW p h).2
  obtain ⟨hF2, hlk2⟩ := FrameOk.of_step hOn hFr hlk hS
  exact {
    rsp := E.rsp
    df := E.df
    keep := fun p hp hfw ↦ (keep p hp hfw).trans (A.keep p hp hfw)
    r15 := (E.saved .r15 h15).trans A.r15
    step := ⟨σ2, h2, tb2, rs', hst, hra2,
      hOn.of_step hS (E.rsp.trans hrsp.symm) E.df fun p hp ↦ Row.W_ro H (hW p hp).2, hF2, hlk2,
      ⟨hro2.seg, hro2.empty, hro2.table, hro2.stack⟩, hnew2⟩
    entry := A.entry
    own := hown.trans A.own
    align := A.align
    segW := by
      have h := A.segW
      rw [show c.R = c.R + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at h ⊢
      exact word (by decide) (by decide) (by decide) h
    progW := word (o := 88) (by decide) (by decide) (by decide) A.progW
    cacheW := word (o := 496) (by decide) (by decide) (by decide) A.cacheW }

/-- **`OpNext` at `After`'s machine**: the pc `pc'` in EBP, `fp'` at `124(%rsp)`. -/
theorem After.opNext (A : After c s m) {pc' fp' : Nat} (hpc : (reg m .rbp).toNat % 2 ^ 32 = pc')
    (hfp : WordAt m.dmem (c.R + 124#64) 4 fp') : OpNext c (fw c) s pc' fp' 4 (rowFs c) m := by
  obtain ⟨σ', h', tb', rs', hs, hra, -, -, -, -, hnew⟩ := A.step
  exact { A.toOpEnd with pc := hpc, fp := hfp, step := ⟨σ', h', tb', rs', hs, hra, hnew⟩ }

/-- **The program's length after the handler's step**: none of its bytes the step writes. -/
theorem After.lenW {plan : Plan} (H : OpPre c) (A : After c s m) (hP : PlanLen c plan) :
    WordAt m.dmem (lenAddr c) 8 plan.prog.size := by
  obtain ⟨σ', h', tb', rs', hs, -⟩ := A.step
  refine hP.word.of_agree fun i hi ↦ ?_
  obtain ⟨ho, hsc, hseg, htb, hrb⟩ := hP.off i hi
  have hm : (c.m0.dmem.get? (lenAddr c + BitVec.ofNat 64 i)).isSome := hP.word.1 i hi
  -- Not the frame: the length is apart from it.
  have hfr : ¬ InRange (frameReg c.R).1 (frameReg c.R).2 (lenAddr c + BitVec.ofNat 64 i) :=
    fun h ↦ not_inRange_of_apart' hP.noWrap H.frame.noWrap hP.apart.1 (inRange_of_lt _ hi) h
  have hW : ¬ c.W (lenAddr c + BitVec.ofNat 64 i) := fun h ↦ h.elim hsc hfr
  exact hs.keeps hm ho hseg htb hW hrb

/-- **A copy's context at `After`'s machine** is a handler's frame. -/
theorem After.hframe (A : After c s m) (H : OpPre c) {σ' : RtState} {h' : SegHdrs}
    {tb' : Option GPowHdr}
    (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m)
    (hFr : FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb')
    (hlk : ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) :
    HFrame (pctx c σ' h' s tb' m) :=
  ⟨A.rsp, hOn, A.align, hFr, hlk, ownPaged_of_own H.ownPaged A.own⟩

/-- **The words a copy's walks know** at `After`'s machine. -/
theorem After.gWords (A : After c s m) {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m) :
    GLog.GWords (pctx c σ' h' s tb' m) m.dmem :=
  ⟨A.segW, A.cacheW, hOn.held.full.g⟩

end

#guard_axioms After.glog
#guard_axioms After.opNext
#guard_axioms After.lenW

end ProverX64V3Clmul.Execute.SegWalk.Jump
