module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Step
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Env
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Pow
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Model

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a2`: the machine between the cuts

`a2` runs from `A2Pre` at its entry `m` as a row piece's kit does (`RowKit.RC` at `rcOf`, its
precondition `pre_of`): at each cut the machine is on its segment as a step from `m`
(`RC.Seg`). Beside the calls (`GLog`'s copies) the piece writes in its frame only the return slot
and `a2` at `32(%rsp)` (`aW`, inside `fw`).

- `seg_trans`: a copy's step (or any step of the piece's writes) after a cut;
- `seg_frame`: the frame's own writes (the store at 6309);
- `seg_congr`: a walk without stores;
- `early_of_seg`: `Early` at a cut, from `Early` at the entry, the frame outside `aW` kept and
  what `g_log_below` keeps of the machine (`Arith.Back.Keeps`);
- `frame_word`: a frame word outside `aW` kept; `loopOk_of_seg`: what the walks read, at a cut.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A2

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_sub_of_le toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (DerefMode)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff frame_range frame_in rows_of_step)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back (Keeps frame_nums in_frame)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC pctx)

@[expose] public section

/-- **What `a2` writes in its frame** beside its callees' stack: the return slot (`R - 8`), `a2`
at `32(%rsp)`. -/
def aW (c : OpCtx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ InRange (c.R + 32#64) 8 p

/-- **`a2`'s kit context** at its entry `m`, the machine `s` in the runtime `σ`, the tables `h`,
`TABLE` `tb`. -/
def rcOf (c : OpCtx) (s : SegMem GPow) (m : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC :=
  ⟨c, fw c, s, m, σ, h, tb⟩

/-- **`Mid.step`'s facts**, its witnesses `σ1`, `h1`, `tb1` named. -/
abbrev MidStep [Kraken.Labels] (c : OpCtx) (s : SegMem GPow) (σ1 : RtState) (h1 : SegHdrs)
    (tb1 : Option GPowHdr) (m : MachineData) : Prop :=
  SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1 c.m0 m ∧
    RowsAt σ1 m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m ∧
    FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 ∧
    (∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) ∧ RowsOff c h1 s tb1

end

public section

variable [Host] {ρ : RunCfg} {c : OpCtx}

/-- `aW`'s bytes by their addresses. -/
theorem aW_nums (H : OpPre c) {p : BitVec 64} (hp : aW c p) :
    (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) ∨
      (c.R.toNat + 32 ≤ p.toNat ∧ p.toNat < c.R.toNat + 40) := by
  have hfn := frame_nums H
  rcases hp with hp | hp
  · have e : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hp
    exact .inl ⟨hp.1, by omega⟩
  · exact .inr (by have := frame_in H.toHFrame (o := 32) (k := 8) (by decide) (by decide) hp; omega)

/-- A byte of the frame's range `(o, k)` from its address. -/
theorem frame_mem (H : OpPre c) {o k : Nat} (hk : 0 < k) (hok : o + k ≤ 2800) {p : BitVec 64}
    (h1 : c.R.toNat + o ≤ p.toNat) (h2 : p.toNat < c.R.toNat + o + k) :
    InRange (c.R + BitVec.ofNat 64 o) k p := by
  obtain ⟨hnw, he, -⟩ := frame_range H.toHFrame hk hok
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]
  omega

theorem aW_fw (H : OpPre c) {p : BitVec 64} (hp : aW c p) : fw c p := by
  rcases hp with hp | hp
  · exact .inl hp
  · have := frame_in H.toHFrame (o := 32) (k := 8) (by decide) (by decide) hp
    exact .inr ⟨(24, 16), by simp, frame_mem H (by decide) (by decide) (by omega) (by omega)⟩

theorem aW_frame (H : OpPre c) {p : BitVec 64} (hp : aW c p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  have := frame_nums H
  rcases aW_nums H hp with h | h <;> exact in_frame H (by omega) (by omega)

/-- `aW`'s bytes are off the rows' area. -/
theorem aW_rows (H : OpPre c) {p : BitVec 64} (hp : aW c p) : ¬ rowsArea c.R p := fun hr ↦ by
  have hfn := frame_nums H
  have e : (c.R + 1152#64).toNat = c.R.toNat + 1152 := toNat_add_of_lt (by omega)
  have hr := rowsArea_wide hr
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hr
  have := aW_nums H hp
  omega

/-- **`fw`'s bytes by their addresses.** -/
theorem fw_nums (H : OpPre c) {p : BitVec 64} (hp : fw c p) :
    (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) ∨
      ∃ q ∈ [(24, 16), (48, 8), (64, 8), (96, 8), (112, 8), (144, 1), (160, 8), (192, errBytes),
        (528, 32), (1248, 32)],
        c.R.toNat + q.1 ≤ p.toNat ∧ p.toNat < c.R.toNat + q.1 + q.2 := by
  have hfn := frame_nums H
  rcases hp with hw | ⟨q, hq, hw⟩
  · left
    have e : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hw
    omega
  · right
    simp only [show rowsOff 3 = 1248 from rfl, List.mem_cons, List.not_mem_nil, or_false] at hq
    refine ⟨q, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hq
    · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact frame_in H.toHFrame (by decide) (by decide) hw

/-- **A frame word outside `fw` kept** since the handler's entry. -/
theorem entry_word (H : OpPre c) {m : MachineData} (hO : OpEnd c (fw c) m) {o n v : Nat}
    (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 24)
    (hw : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨hnw, he, hin⟩ := frame_range H.toHFrame hn hon
  refine hw.of_agree fun i hi ↦ hO.keep _ (hin _ (inRange_off0 hi)) fun hf ↦ ?_
  have h2 := frame_in H.toHFrame hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
  rcases fw_nums H hf with h | ⟨q, hq, h⟩
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [errBytes] at h <;> omega

/-- The pc's `u32` at `12(%rsp)`, kept since the entry. -/
theorem pc_kept (H : OpPre c) {m : MachineData} (hO : OpEnd c (fw c) m) :
    WordAt m.dmem (c.R + 12#64) 4 c.pc :=
  entry_word H hO (by decide) (by decide) (by decide) H.opLocals.pc32

/-- **A frame word outside `aW` kept**, memory changed in the frame only at `aW`. -/
theorem frame_word (H : OpPre c) {d d' : DataMem}
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ aW c p → d'.get? p = d.get? p)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 32 ∨ 40 ≤ o)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨hnw, he, hin⟩ := frame_range H.toHFrame hn hon
  refine hw.of_agree fun i hi ↦ hfr _ (hin _ (inRange_off0 hi)) fun hg ↦ ?_
  have h1 := aW_nums H hg
  have h2 := frame_in H.toHFrame hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
  omega

/-- The frame's word at `R` (the segment's pointer) outside `aW`. -/
theorem frame_word0 (H : OpPre c) {d d' : DataMem}
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ aW c p → d'.get? p = d.get? p)
    {v : Nat} (hw : WordAt d c.R 8 v) : WordAt d' c.R 8 v := by
  have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rw [e] at hw ⊢
  exact frame_word H hfr (by decide) (by decide) (by decide) hw

variable {mode : DerefMode} {s sc : SegMem GPow} {m d d' : MachineData} {σ1 σc : RtState}
  {h1 hc : SegHdrs} {tb1 tbc : Option GPowHdr}

/-- **The kit's precondition** at `a2`'s entry, from `Mid` there. -/
theorem pre_of (H : OpPre c) (M : Mid c s m) (hw : MidStep c s σ1 h1 tb1 m) :
    (rcOf c s m σ1 h1 tb1).Pre where
  op := H
  mid := M.toOpEnd
  step := hw.1
  rows := hw.2.1
  on := hw.2.2.1
  fr := hw.2.2.2.1
  lk := hw.2.2.2.2.1
  off := hw.2.2.2.2.2
  entry := M.entry
  own := M.own
  ownPaged := H.ownPaged
  align := M.align
  segW := M.segW
  pendW := M.pendW
  fixW := M.fixW
  pcW := pc_kept H M.toOpEnd

variable {r : RC}

/-- **A step after a cut**, its writes the piece's. -/
theorem seg_trans (hFl : ρ.Full) (hrt : r.c.rt = ρ.rt) (P : r.Pre) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R)
    {W' : BitVec 64 → Prop} {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow}
    {tb2 : Option GPowHdr}
    (hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc W'
      σ2 h2 s2 tb2 d d')
    (hW' : ∀ p, W' p → r.W p) (hown : s2.seg.own = sc.seg.own) : r.Seg σ2 h2 s2 tb2 d' :=
  ⟨hown.trans hS.own, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hS.step hs2 hS.own
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← P.mid.rsp]; exact h1) h2).mono
    fun p hp ↦ hp.elim id (hW' p),
    hS.kept.trans (hFl.kept (hrt ▸ hS.step.frame.2.1) (hrt ▸ hs2.frame.2.1) hs2.frame.2.2.1 (G := InRegions hc.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hS.step.held.live b hb).1, hin⟩) hs2.frame.1)⟩

/-- **A walk without stores** after a cut. -/
theorem seg_congr (hS : r.Seg σc hc sc tbc d) (hd : d'.dmem = d.dmem) : r.Seg σc hc sc tbc d' :=
  ⟨hS.own, RowKit.SegStep.congr' hS.step hd, by rw [hd]; exact hS.kept⟩

/-- **The frame's own writes** after a cut, off the rows' area. -/
theorem seg_frame (P : r.Pre) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) (hk : Kept d.dmem d'.dmem)
    (hw : ∀ p, ¬ (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p) →
      d'.dmem.get? p = d.dmem.get? p) :
    r.Seg σc hc sc tbc d' := by
  have O := RowKit.RC.Seg.on P hS hr hdf
  have F := (RowKit.RC.Seg.frameOk P hS).1
  exact RowKit.RC.Seg.write P hS hr hdf (X := fun _ ↦ False) hk
    (fun p hp ↦ hw p fun h ↦ hp (.inr h)) rfl rfl (fun _ h ↦ h.elim)
    (O.held.agree hk fun p hp ↦ hw p fun h ↦ foot_not_frame O.held F hp h.1)

/-- **What the walks read, at a cut**: the frame, the lookup (the machine on its segment), the
reduction constant (`Early`'s, the frame kept outside `aW`). -/
theorem loopOk_of_seg (P : r.Pre) (hS : r.Seg σc hc sc tbc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) (hc27 : WordAt d.dmem (r.c.R + 96#64) 8 27 ∧
      WordAt d.dmem (r.c.R + 104#64) 8 0) : LoopOk r.c.R d.dmem := by
  have O := RowKit.RC.Seg.on P hS hr hdf
  have F := (RowKit.RC.Seg.frameOk P hS).1
  have hl : FrameAddress.spillLabel ∈ lookupLabels := by
    simp [lookupLabels, FrameAddress.spillLabel]
  have hlk := O.consts.1 _ hl
  exact ⟨⟨F.mapped, F.noWrap⟩, ⟨hlk.1, hlk.2.1, hlk.2.2.1⟩,
    F.lookups _ hl _ (List.mem_singleton_self _), hc27⟩

/-- **`Mid.step`'s facts at a cut**: from `Mid` at `a2`'s entry `m` (its step's witnesses), the machine at `d` on its segment as `sc` (`RC.Seg`), RSP `R`, the direction
flag clear, the rows and the own ranges kept. -/
theorem midStep_of_seg (H : OpPre c) (E : Mid c s m) (hw : MidStep c s σ1 h1 tb1 m)
    (hS : (rcOf c s m σ1 h1 tb1).Seg σc hc sc tbc d) (hr : rspOf d = c.R) (hdf : d.df = false) (hK : Keeps s sc) : MidStep c sc σc hc tbc d := by
  have P := pre_of H E hw
  obtain ⟨hs0, hra, hOn, hF, hlk, hro⟩ := hw
  obtain ⟨hR0, hla0, hbl0⟩ := E.entry
  have hrspm : rspOf m = c.R := E.rsp
  have hst : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σc hc sc tbc c.m0 d := by
    refine (SegStep.trans hla0 hbl0 hs0 hS.step E.own fun p h1 h2 ↦ ?_).mono fun p hp ↦ ?_
    · exact absurd (by unfold scratchRet at h1 ⊢; rw [hrspm, ← hR0]; exact h1) h2
    · rcases hp with hp | hp | ⟨hp, -⟩
      · exact hp
      · left; unfold scratchRet at hp ⊢; rw [hR0, ← hrspm]; exact hp
      · exact .inr hp
  -- The rows' blocks and area miss the piece's writes.
  have hstk : ∀ b ∈ rowBlocks c.rs, Apart b.1 b.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8))
      (c.S + 8 + 8) := fun b hb ↦ by
    have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
      rw [hR0, BitVec.ofNat_add]
      ring
    rw [e]
    exact hro.stack b hb
  have hstkNW : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hOn.rt.1
    rwa [hrspm, ← hR0] at this
  have hW' : ∀ p, (rcOf c s m σ1 h1 tb1).W p → ¬ rowsArea c.R p ∧
      ¬ InRegions (rowBlocks c.rs) p := fun p hp ↦ by
    rcases hp with h | ⟨h, hna⟩
    · have h : scratchRet c.m0 (c.S + 8) p := by
        unfold scratchRet at h ⊢; rw [hR0, ← hrspm]; exact h
      refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart'
        (hra.live b hb).2.2 hstkNW (hstk b hb) hpb h⟩
      have hS := hOn.rt.1.1
      rw [hrspm] at hS
      have e1 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
        rw [hR0]; exact toNat_sub_of_le (by omega)
      have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
      rw [e1] at h1
      have hfn := frame_nums H
      have e2 : (c.R + 1152#64).toNat = c.R.toNat + 1152 := toNat_add_of_lt (by omega)
      have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1
        (rowsArea_wide ha)
      rw [e2] at h2
      omega
    · exact ⟨hna, fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart'
        (hra.live b hb).2.2 hF.noWrap (hra.frame b hb) hpb h⟩
  obtain ⟨hra', hro'⟩ := rows_of_step hS.step hOn.held hOn.rt.2.2.1 hF hra hro hK.rows hW'
  obtain ⟨hF', hlk'⟩ := RowKit.RC.Seg.frameOk P hS
  have hOn' := RowKit.RC.Seg.on P hS hr hdf
  exact ⟨hst, hra', hOn', hF', hlk', hro'⟩

/-- **`Early` at a cut**: from `Early` at `a2`'s entry `m` (its `Mid.step`'s witnesses), the
machine at `d` on its segment as `sc` (`RC.Seg`), RSP `R`, the direction flag clear, R15 and RBP
kept, the frame kept outside `aW`, the machine's fields `Keeps`. -/
theorem early_of_seg (H : OpPre c) (E : Early c mode s m) (hw : MidStep c s σ1 h1 tb1 m)
    (hS : (rcOf c s m σ1 h1 tb1).Seg σc hc sc tbc d) (hr : rspOf d = c.R) (hdf : d.df = false)
    (h15 : reg d .r15 = reg m .r15) (hbp : reg d .rbp = reg m .rbp)
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ aW c p →
      d.dmem.get? p = m.dmem.get? p)
    (hK : Keeps s sc) (hRg : SegMem.SameRanges s sc) (hcs : CacheSound sc) : Early c mode sc d := by
  exact {
    rsp := hr
    df := hdf
    keep := fun p hp hfw ↦ (hfr p hp fun ha ↦ hfw (aW_fw H ha)).trans (E.keep p hp hfw)
    r15 := h15.trans E.r15
    step := ⟨σc, hc, tbc, midStep_of_seg H E.toMid hw hS hr hdf hK⟩
    entry := E.entry
    own := hK.own.trans E.own
    ownPaged := H.ownPaged
    ranges := E.ranges.trans hRg
    cache := hcs
    nbump := hK.nbump.trans E.nbump
    fit := hK.fit E.fit
    rows := (congrFun hK.rows 3).trans E.rows
    align := E.align
    segW := frame_word0 H hfr E.segW
    pendW := frame_word H hfr (by decide) (by decide) (by decide) E.pendW
    fixW := frame_word H hfr (by decide) (by decide) (by decide) E.fixW
    progW := frame_word H hfr (by decide) (by decide) (by decide) E.progW
    cacheW := frame_word H hfr (by decide) (by decide) (by decide) E.cacheW
    fpW := frame_word H hfr (by decide) (by decide) (by decide) E.fpW
    cntW := frame_word H hfr (by decide) (by decide) (by decide) E.cntW
    modeW := frame_word H hfr (by decide) (by decide) (by decide) E.modeW
    fp64W := frame_word H hfr (by decide) (by decide) (by decide) E.fp64W
    rbp := by rw [hbp]; exact E.rbp
    c27 := ⟨frame_word H hfr (by decide) (by decide) (by decide) E.c27.1,
      frame_word H hfr (by decide) (by decide) (by decide) E.c27.2⟩ }

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A2
