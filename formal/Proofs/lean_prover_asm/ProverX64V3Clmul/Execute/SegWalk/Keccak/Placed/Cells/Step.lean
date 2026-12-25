module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.CallM

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the state across a leaf

- `fw_of_fwOk`, `ownW_of_lim`: a leaf's writes (`limB`: the frame's in `fw`, the cells' block)
  are the handler's own (`OwnW`);
- `St_leaf`: the placed write's state across a leaf's own writes;
- `St_callPre`: at a call leaf, the state with RSP `R` and the callee's `SegCallPre`;
- `own_after`: the runtime's bytes after a call that does not take its gift;
- `chg_rt`: what a call into the runtime changed, for `callRtM`;
- `bytes_of_wordOk`: a word of a leaf's state in memory.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {k : Nat} {c : OpCtx}

omit [Host] in
/-- The handler's writes lie in the frame, none empty. -/
theorem fwOffs_okK : ∀ w ∈ fwOffs, w.1 + w.2 ≤ 2800 ∧ 0 < w.2 := by decide

/-! ## A leaf's writes -/

/-- **A range of `limB` in the frame** (`fwOk`): a frame byte, one of the handler's writes, none of
the rows' tables'. -/
theorem fw_of_fwOk (H : OpPre c) {q : Nat × Nat × Nat} (hq : fwOk q = true) {p : BitVec 64}
    (h1 : (c.R - 8#64).toNat + q.2.1 ≤ p.toNat) (h2 : p.toNat < (c.R - 8#64).toNat + q.2.2) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ fw c p ∧ ¬ rowsArea c.R p := by
  have HF := H.toHFrame
  simp only [fwOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hq
  obtain ⟨⟨⟨hqn, -⟩, hrw⟩, hfw⟩ := hq
  have hT := HF.on.rt.1.1
  rw [HF.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  rw [e8] at h1 h2
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes := HF.frame.noWrap
  have hF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
    clear hfw hrw
    show InRange (c.R - 8#64) frameRegBytes p
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF, e8]
    unfold frameRegBytes
    omega
  refine ⟨hF, ?_, fun hra ↦ ?_⟩
  · rcases hfw with hlo | ⟨w, hw, hlo, hhi⟩
    · refine .inl ?_
      clear hrw hF
      have hnw : NoWrap (c.R - 8#64) 8 := by
        unfold NoWrap at hnwF ⊢; unfold frameRegBytes at hnwF; omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8]
      omega
    · have hwlt : w.1 + w.2 ≤ 2800 ∧ 0 < w.2 := fwOffs_okK w hw
      obtain ⟨nw, e, -⟩ := FrameAddress.frame_sub HF (j := w.1 + 8) (n := w.2) (by omega)
        (by unfold frameRegBytes; omega) hwlt.2
      rw [Nat.add_sub_cancel] at nw e
      exact .inr ⟨w, hw, by rw [ProverX64V3Clmul.Runtime.inRange_iff nw, e]; omega⟩
  · clear hfw hF
    rcases hra with hra | hra
    · have := Arith.frame_in HF (o := 1152) (k := 160) (by decide) (by decide) hra
      omega
    · have := Arith.frame_in HF (o := 1424) (k := 32) (by decide) (by decide) hra
      omega

/-- **A leaf's writes are the handler's own** (`limB`'s ranges: the frame's in `fw`, the cells'
block, region `4`, among `T`). -/
theorem ownW_of_lim (H : OpPre c) {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    {T : List Region} (h4 : ∀ b n, env.regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ x ∈ lim, x ∈ limB) {p : BitVec 64}
    (hp : InLim env lim p) : OwnW c T p := by
  obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := hp
  rcases limB_ok x (hl x hx) with ⟨hx0, hok⟩ | rfl
  · rw [hx0, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (fw_of_fwOk H hok h1 h2)
  · obtain ⟨hT, rfl⟩ := h4 b sz hb
    refine .inr ⟨(b, 16), hT, ?_⟩
    dsimp only at h1 h2
    show (p - b).toNat < 16
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by omega)]
    omega

/-- **A frame byte off `fw`'s ranges** is not `fw`'s. -/
theorem not_fwK (H : OpPre c) {j : Nat} (hj : j < 2800)
    (hout : ∀ q ∈ fwOffs, j < q.1 ∨ q.1 + q.2 ≤ j) : ¬ fw c (c.R + BitVec.ofNat 64 j) := by
  have HF := H.toHFrame
  obtain ⟨-, ej, -⟩ := Arith.frame_range HF (o := j) (k := 1) (by decide) (by omega)
  rintro (hr | ⟨q, hq, hin⟩)
  · have hT := HF.on.rt.1.1
    rw [HF.rsp] at hT
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := HF.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega), ej] at hr
    omega
  · obtain ⟨hq0, hq1⟩ := fwOffs_okK q hq
    have := Arith.frame_in HF hq1 hq0 hin
    rw [ej] at this
    rcases hout q hq with h | h <;> omega

/-- **A frame word off `fw`'s ranges is none of the handler's own writes.** -/
theorem word_not_ownW (H : OpPre c) {la : BitVec 64} {hk hk' : VecHdr} {ks : Array LeanVM.Semantics.KeccakState}
    {lanes : LeanVM.Semantics.KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
    {tb1 : Option GPowHdr} {T : List Region} {m : MachineData}
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {o n : Nat} (hon : o + n ≤ 2800)
    (hout : ∀ q ∈ fwOffs, o + n ≤ q.1 ∨ q.1 + q.2 ≤ o) :
    ∀ i < n, ¬ OwnW c T (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hw
  have e : c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at hw
  have hF := (Arith.frame_range H.toHFrame (o := o + i) (k := 1) (by decide) (by omega)).2.2 _
    (by
      have := inRange_off0 (b := c.R + BitVec.ofNat 64 (o + i)) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  rcases hw with ⟨-, hfw, -⟩ | hT
  · exact not_fwK H (by omega) (fun q hq ↦ by have := hout q hq; omega) hfw
  · exact M.T_not_frame hT hF

end

/-! ## The state across a leaf -/

public section

variable [Host] {k : Nat} {q : PC}

/-- **The placed write's state across a leaf's own writes** (`limB`'s), RSP `R` and R15 kept. -/
theorem St_leaf (H : OpPre q.r.c) {T : List Region} {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ more) (hr15A : A.S.reg .r15 = some (.var 15))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) (S0 : q.St T st.data)
    (h4 : ∀ b n, (A.envAt k g st.data).regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16)
    {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl : ∀ x ∈ lim, x ∈ limB)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.var 15)) :
    q.St T d' := by
  obtain ⟨σ1, h1, tb1, hk', M, hown, hTb⟩ := S0
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have hso := hm.sameOutside_within hA.wf hw
  have hX : ∀ p, InLim (A.envAt k g st.data) lim p → OwnW q.r.c T p := fun p hp ↦
    ownW_of_lim H h0 h4 hl hp
  refine ⟨σ1, h1, tb1, hk', PAt.of_writes M (hm.kept_ro hA.wf) hso hX ?_ (hm.df.trans hdf) ?_ ?_,
    hown, hTb⟩
  · show d'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    exact BitVec.sub_add_cancel _ _
  · show d'.regs.get64 .r15 = st.data.regs.get64 .r15
    rw [hm.regs .r15 _ hr15, hA.m.regs .r15 _ hr15A]
  · refine M.segW.of_agree fun i hi ↦ hso _ fun hin ↦ ?_
    have := word_not_ownW (o := 0) (n := 8) H M (by decide) (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this (hX _ hin)

/-- **At a call leaf** (RSP `R - 8`, its writes `limB`'s): the state with RSP `R`, and the
callee's `SegCallPre`. -/
theorem St_callPre (H : OpPre q.r.c) {T : List Region} {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ more) (hr15A : A.S.reg .r15 = some (.var 15))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : q.r.At k A Q g st) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} {hk' : VecHdr}
    (M : PAt q.r.c q.la q.hk q.ks q.lanes σ1 h1 q.r.s tb1 hk' T st.data)
    (h4 : ∀ b n, (A.envAt k g st.data).regions[4]? = some (b, n) → (b, n) ∈ T ∧ n = 16)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl : ∀ x ∈ lim, x ∈ limB)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hr15 : S.reg .r15 = some (.var 15)) :
    rspOf st1.data = q.r.c.R - 8#64 ∧ Kept st.data.dmem st1.data.dmem ∧
      SameOutside st.data.dmem st1.data.dmem (OwnW q.r.c T) ∧
      SegCallPre q.r.c.rt q.r.c.S σ1 q.r.c.sa h1 q.r.s q.r.c.pg q.r.c.pgt q.r.c.ga q.r.c.n
        q.r.c.gh tb1 st1.data ∧ reg st1.data .r15 = reg st.data .r15 ∧
      PAt q.r.c q.la q.hk q.ks q.lanes σ1 h1 q.r.s tb1 hk' T
        { st1.data with regs := st1.data.regs.set64 .rsp q.r.c.R } := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have hso := hm.sameOutside_within hA.wf hw
  have hX : ∀ p, InLim (A.envAt k g st.data) lim p → OwnW q.r.c T p := fun p hp ↦
    ownW_of_lim H h0 h4 hl hp
  have hr1 : rspOf st1.data = q.r.c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]
    exact BitVec.add_zero _
  have hr15' : reg st1.data .r15 = reg st.data .r15 := by
    show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15
    rw [hm.regs .r15 _ hr15, hA.m.regs .r15 _ hr15A]
  have hso' : SameOutside st.data.dmem st1.data.dmem (OwnW q.r.c T) :=
    hso.mono fun p hp ↦ hX p hp
  -- the state at the call's memory, RSP `R`
  let m1 : MachineData := { st1.data with regs := st1.data.regs.set64 .rsp q.r.c.R }
  have hr1' : rspOf m1 = q.r.c.R :=
    show (st1.data.regs.set64 .rsp q.r.c.R).get64 .rsp = _ from get64_set64_self _ _ _
  have M1 : PAt q.r.c q.la q.hk q.ks q.lanes σ1 h1 q.r.s tb1 hk' T m1 :=
    PAt.of_writes M (hm.kept_ro hA.wf) hso' (fun _ h ↦ h) hr1' (hm.df.trans hdf)
      (by
        show (st1.data.regs.set64 .rsp q.r.c.R).get64 .r15 = _
        rw [get64_set64_ne _ _ (by decide : Reg64.rsp ≠ Reg64.r15)]
        exact hr15')
      (M.segW.of_agree fun i hi ↦ hso' _ fun hin ↦ by
        have := word_not_ownW (o := 0) (n := 8) H M (by decide) (by decide) i hi
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
        exact this hin)
  refine ⟨hr1, hm.kept_ro hA.wf, hso', ?_, hr15', M1⟩
  exact SegOn.call M1.on M1.frame hr1' M1.align hr1 (hm.df.trans hdf) (fun _ h ↦ h)
    (fun _ _ ↦ rfl)

/-- **The runtime's bytes after a call** that does not take its gift `G`: the piece's entry's
outer memory or unmapped then. -/
theorem own_after {σ1 σ2 : RtState} (hown : ∀ p, σ1.own p → q.r.O p ∨ Unm q.r.m p)
    {m1 m2 : MachineData} (hk : Kept q.r.m.dmem m1.dmem) {G : BitVec 64 → Prop} {S : Nat}
    (hrt : RtPost q.r.c.rt S σ1 σ2 G m1 m2) (hG : ∀ p, G p → σ2.own p → False) :
    ∀ p, σ2.own p → q.r.O p ∨ Unm q.r.m p := fun p hp ↦ by
  rcases hrt.2.2.2.2.1 p hp with h | h | h
  · exact hown p h
  · exact .inr (isNone_of_kept hk h)
  · exact (hG p h hp).elim

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
