module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Branch
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Env
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Step
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Row.End
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the jump taken

From 5155 under `Tail` (`c ≠ 0`), `g_log_below` twice, inlined: `GLog.jumpD` (`d` at `160(%rsp)`
below the program's length, the logarithm in EBP, join 6860, miss 10066) then `GLog.jumpF` (`f` at
`32(%rsp)` below `MAX_CELLS`, the logarithm at `124(%rsp)`, join the back edge 9534, miss 10111).
Each runs at the handler's context `RowKit.pctx` of `After`'s machine (`DLog`, `FLog`: `GLog.Spec`
for the two copies, as named hypotheses until `GLog` proves them); a miss stores `NotAGPower` and
calls `ExecError::new` on to the error exit 9580 (`MissSpec`).

- `After.glog`: `After` across a copy whose result's bytes are at most `124(%rsp)`'s `u32`;
- `taken_spec`: `TakenSpec` from `DLog`, `FLog` and the misses' `MissSpec`.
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
def DLog [Host] (k : Nat) (c : OpCtx) : Prop :=
  ∀ σ' h' s tb' m x b, HFrame (pctx c σ' h' s tb' m) → GLog.GWords (pctx c σ' h' s tb' m) m.dmem →
    GLog.jumpD.key.Key (pctx c σ' h' s tb' m) m x →
    WordAt m.dmem (c.R + 88#64) 8 c.prog → WordAt m.dmem (lenAddr c) 8 b → NoWrap (lenAddr c) 8 →
    (∀ r ∈ GLog.gRegs (pctx c σ' h' s tb' m), Apart (lenAddr c) 8 r.1 r.2) →
    b ≤ ProverAsm.Model.Hints.maxIndex →
    GLog.Spec k GLog.jumpD (pctx c σ' h' s tb' m) x b

/-- **`jumpF`'s contract** at any machine `m` of `c`'s context, below `MAX_CELLS`. -/
def FLog [Host] (k : Nat) (c : OpCtx) : Prop :=
  ∀ σ' h' s tb' m x, HFrame (pctx c σ' h' s tb' m) → GLog.GWords (pctx c σ' h' s tb' m) m.dmem →
    GLog.jumpF.key.Key (pctx c σ' h' s tb' m) m x →
    GLog.Spec k GLog.jumpF (pctx c σ' h' s tb' m) x maxCells

/-- **A miss's path** from its entry `i` under `After`: `NotAGPower` (tag `3`) at the error exit
9580 (`.LBB520_1586`), or a stop entry. -/
def MissSpec [Host] (k : Nat) (c : OpCtx) (i : Nat) : Prop :=
  ∀ s m, OpPre c → After c s m →
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + 9580) ∧ OpErrOut c (fw c) 3 9580 st.data) ∨ AtStop st)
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
  obtain ⟨h8, -⟩ := Arith.Back.frame_nums H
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
  obtain ⟨h8, htop⟩ := Arith.Back.frame_nums H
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
    {cp : Copy} {s' : SegMem GPow} {m' : MachineData}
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
      ⟨hro2.seg, hro2.empty, hro2.table, hro2.stack⟩⟩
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
    (hfp : WordAt m.dmem (c.R + 124#64) 4 fp') : OpNext c (fw c) s pc' fp' m := by
  obtain ⟨σ', h', tb', rs', hs, hra, -⟩ := A.step
  exact { A.toOpEnd with pc := hpc, fp := hfp, step := ⟨σ', h', tb', rs', hs, hra⟩ }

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
  refine hs.frame.2.2.2.1 _ fun h ↦ ?_
  rcases h with ho' | (hw | ht | hw | hb) | (hb | hb) | hn
  · exact ho ho'
  · exact hseg hw
  · rcases ht with ht | ⟨x, hx, hin⟩
    · exact htb (.inl ht)
    · cases htb' : c.tb with
      | some y =>
        rw [hs.table (by rw [htb']; rfl), htb'] at hx
        exact htb (.inr ⟨x, by rw [htb', hx], hin⟩)
      | none =>
        obtain ⟨b, hb, hpb⟩ := hin
        have hnew : b ∈ tableNew c.tb tb' := by rw [htb', hx]; exact hb
        rcases (handed_byte (hs.tableHanded b hnew) hpb).1 with ho' | hn | hb' | hb'
        · exact ho ho'
        · exact absurd hm (by simpa using hn)
        · exact hseg (segW_of_blocks hb')
        · exact hrb hb'
  · exact hW hw
  · exact hrb hb
  · exact hseg (segW_of_blocks hb)
  · exact hrb hb
  · exact absurd hm (by simpa using hn)

/-- **A copy's context at `After`'s machine** is a handler's frame. -/
theorem After.hframe (A : After c s m) {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m)
    (hFr : FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb')
    (hlk : ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) :
    HFrame (pctx c σ' h' s tb' m) :=
  ⟨A.rsp, hOn, A.align, hFr, hlk⟩

/-- **The words a copy's walks know** at `After`'s machine. -/
theorem After.gWords (A : After c s m) {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    (hOn : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m) :
    GLog.GWords (pctx c σ' h' s tb' m) m.dmem :=
  ⟨A.segW, A.cacheW, hOn.held.full.g⟩

omit [Host] in
/-- **`g_log_below`'s logarithm is below the bound.** -/
theorem gLogBelow_lt {s s' : SegMem GPow} {x : K} {b e : Nat}
    (h : s.gLogBelow x b = (some e, s')) : e < b := by
  unfold SegMem.gLogBelow at h
  split at h
  · rename_i k _
    by_cases hk : k < b
    · simp only [hk, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hk
    · simp only [hk, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, false_and] at h
  · split at h
    · simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h
    · rename_i k _
      by_cases hk : k < b
      · simp only [hk, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hk
      · simp only [hk, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, false_and] at h

omit [Host] in
/-- A `g_log_below` result with a logarithm: `gLogE`'s. -/
theorem gLogE_some {s s' : SegMem GPow} {x : K} {b e : Nat} {f : ProverAsm.Model.Execute.Fault}
    (h : s.gLogBelow x b = (some e, s')) : gLogE s x b f = .ok (e, s') := by
  rw [gLogE, h]
  rfl

omit [Host] in
/-- A `g_log_below` result without one: `gLogE`'s fault. -/
theorem gLogE_none {s : SegMem GPow} {x : K} {b : Nat} {f : ProverAsm.Model.Execute.Fault}
    (h : (s.gLogBelow x b).1 = none) : gLogE s x b f = .error f := by
  rw [gLogE]
  rcases e : s.gLogBelow x b with ⟨_ | _, _⟩
  · rfl
  · simp [e] at h

variable {plan : Plan} {ks : Array KeccakState} {r : Run}

/-- **The jump taken**: `TakenSpec` from the two copies' contracts and the misses' paths. -/
theorem taken_spec (hD : DLog k c) (hF : FLog k c) (hMD : MissSpec k c 10066)
    (hMF : MissSpec k c 10111) : TakenSpec k c plan ks r := by
  intro cv d f s m H hplan hcv T
  obtain ⟨σ', h', tb', rs', hs, hra, hOn, hFr, hlk, hro⟩ := T.step
  have hx1 : GLog.jumpD.key.Key (pctx c σ' h' s tb' m) m d := T.dW
  refine (hD σ' h' s tb' m d plan.prog.size (T.hframe hOn hFr hlk) (T.gWords hOn) hx1 T.progW
    (T.lenW H hplan) hplan.noWrap (by
      simp only [GLog.gRegs, pctx, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl)
      exacts [hplan.apart.1, hplan.apart.2.1, hplan.apart.2.2]) hplan.le).bind fun st h ↦ ?_
  obtain ⟨m2, pc2⟩ := st
  rcases h with ⟨hpc2, e1, s1, hg1, hres1, E1⟩ | ⟨hpc2, hnone1, E1⟩ | hst
  · -- `d`'s logarithm `e1` in EBP: `jumpF` from 6860
    dsimp only at hpc2 hres1 E1
    subst hpc2
    change s.gLogBelow d plan.prog.size = (some e1, s1) at hg1
    have hs1 : (s.gLogBelow d plan.prog.size).2 = s1 := by rw [hg1]
    have A1 : After c s1 m2 := T.glog H hs hra hOn hFr hlk hro E1 (fun p (h : False) ↦ h.elim) (by simp [GLog.jumpD])
      (by rw [← hs1]; exact gLogBelow_rows s d _) (by rw [← hs1]; exact gLogBelow_own s d _)
    obtain ⟨σ2, h2, tb2, rs2, hs2, hra2, hOn2, hFr2, hlk2, hro2⟩ := A1.step
    -- `f` at `32(%rsp)`, kept by `jumpD`.
    have hx2 : GLog.jumpF.key.Key (pctx c σ2 h2 s1 tb2 m2) m2 f := by
      show WordAt m2.dmem (c.R + BitVec.ofNat 64 32) 8 f.lane.toNat
      refine T.fW.of_agree fun i hi ↦ ?_
      have hin := inRange_of_lt (c.R + BitVec.ofNat 64 32) hi
      have h1 := Arith.frame_in H.toHFrame (o := 32) (k := 8) (by decide) (by decide) hin
      exact E1.keep _ ((Arith.frame_range H.toHFrame (o := 32) (k := 8) (by decide)
        (by decide)).2.2 _ hin) (not_slot H (by omega)) fun h ↦ h
    have hD1 : gLogE s d plan.prog.size (.notAGPower d) = .ok (e1, s1) := gLogE_some hg1
    refine (hF σ2 h2 s1 tb2 m2 f (A1.hframe hOn2 hFr2 hlk2) (A1.gWords hOn2) hx2).bind
      fun st h ↦ ?_
    obtain ⟨m3, pc3⟩ := st
    rcases h with ⟨hpc3, e2, s2, hg2, hres2, E2⟩ | ⟨hpc3, hnone2, E2⟩ | hst
    · -- the back edge: `f`'s logarithm `e2` at `124(%rsp)`
      dsimp only at hpc3 hres2 E2
      change s1.gLogBelow f maxCells = (some e2, s2) at hg2
      have hs2' : (s1.gLogBelow f maxCells).2 = s2 := by rw [hg2]
      have A2 : After c s2 m3 := A1.glog H hs2 hra2 hOn2 hFr2 hlk2 hro2 E2 (fun p h ↦ h)
        (by simp [GLog.jumpF]) (by rw [← hs2']; exact gLogBelow_rows s1 f _)
        (by rw [← hs2']; exact gLogBelow_own s1 f _)
      have he1 : e1 < 2 ^ 32 := lt_of_lt_of_le (gLogBelow_lt hg1)
        (hplan.le.trans (by unfold ProverAsm.Model.Hints.maxIndex; decide))
      refine .done _ (.inl ⟨hpc3, { r with pc := e1, fp := e2 }, s2, ?_, ?_⟩)
      · rw [takenE, hD1]
        simp only [ProverAsm.Model.Execute.Except.ok_bind']
        rw [gLogE_some hg2]
        rfl
      · show OpNext c (fw c) s2 e1 e2 m3
        refine A2.opNext ?_ hres2
        rw [E2.saved .rbp (by simp [GLog.jumpF]),
          show reg (pctx c σ2 h2 s1 tb2 m2).m0 .rbp = BitVec.ofNat 64 e1 from hres1,
          BitVec.toNat_ofNat]
        omega
    · -- `f` has no logarithm below `MAX_CELLS`
      dsimp only at hpc3 E2
      subst hpc3
      change (s1.gLogBelow f maxCells).1 = none at hnone2
      have A2 := A1.glog H hs2 hra2 hOn2 hFr2 hlk2 hro2 E2 (fun p h ↦ h) (by simp [GLog.jumpF])
        (gLogBelow_rows s1 f _) (gLogBelow_own s1 f _)
      refine (hMF _ _ H A2).mono fun st h ↦ h.elim (fun ⟨h1, hE⟩ ↦ .inr (.inl ⟨h1, .notAGPower f,
        ?_, hE⟩)) fun h ↦ .inr (.inr h)
      rw [takenE, hD1]
      simp only [ProverAsm.Model.Execute.Except.ok_bind']
      rw [gLogE_none hnone2]
      rfl
    · exact .done _ (.inr (.inr hst))
  · -- `d` has no logarithm below the program's length
    dsimp only at hpc2 E1
    subst hpc2
    change (s.gLogBelow d plan.prog.size).1 = none at hnone1
    have A1 := T.glog H hs hra hOn hFr hlk hro E1 (fun p (h : False) ↦ h.elim) (by simp [GLog.jumpD])
      (gLogBelow_rows s d _) (gLogBelow_own s d _)
    refine (hMD _ _ H A1).mono fun st h ↦ h.elim (fun ⟨h1, hE⟩ ↦ .inr (.inl ⟨h1, .notAGPower d,
      ?_, hE⟩)) fun h ↦ .inr (.inr h)
    rw [takenE, gLogE_none hnone1]
    rfl
  · exact .done _ (.inr (.inr hst))

end

#guard_axioms After.glog
#guard_axioms After.opNext
#guard_axioms After.lenW
#guard_axioms taken_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
