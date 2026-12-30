module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Fail
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Loop

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the pop succeeding, to the next hint

From `popRet` with `POk` (`pop_ok`), the walk's leaves: the tag `-1` is no `Err`; no values, the
next hint (250) as it is; else the values' loop from its head at `j = 0` (`loop_run`), over the
context at the head's machine (`HCtx.at`), its step composed with the pop's (`SegStep.trans`).

- `iterW_fw`, `limH_fw`: what the loop and the walk to its head write is the handler's (`fw`);
- `len24T_eval`: `24 len` as the code forms it;
- `ok_next`: at the next hint with `WitnessNext`, or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run Stream popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open FrameAddress (Out NoH frameBytes frame_byte)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg)
open Witness (putRunSeg)
open LeanVM.Parameters (E)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len b : Nat} {s0 : SegMem GPow}

/-! ## The frame's bytes -/

omit [Host] in
/-- A frame range from `R + o` by its bounds, the frame's 2800 bytes from `R` not wrapping. -/
theorem inRange_R {R : BitVec 64} (hN : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) {o n : Nat}
    (h : o + n < 2800) {p : BitVec 64} :
    InRange (R + BitVec.ofNat 64 o) n p ↔ R.toNat + o ≤ p.toNat ∧ p.toNat < R.toNat + o + n := by
  have e : (R + BitVec.ofNat 64 o).toNat = R.toNat + o := toNat_add_of_lt (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]

/-- The frame's bounds at the handler's context. -/
theorem frame_nat (H : HFrame c) : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 :=
  frame_num (X := ⟨c, 0, 0, []⟩) H

/-- **What an iteration of the loop writes in the frame is the handler's.** -/
theorem iterW_fw (H : HFrame c) {p : BitVec 64} (h : IterW c.R p) : fw c p := by
  have hN := frame_nat H
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · rw [inRange_R hN (o := 32) (n := 8) (by decide)] at h
    refine Or.inr (Or.inl ?_)
    rw [inRange_R hN (o := 24) (n := 16) (by decide)]
    omega
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [inRange_R hN (o := 192) (n := 24) (by decide)] at h
    refine Or.inl (Or.inr (Or.inl ?_))
    rw [inRange_R hN (o := 192) (n := errBytes) (by decide)]
    simp only [errBytes]
    omega

/-- A walk's writes in the frame (region 0 of a cut over `rsH`), by their offsets from `R - 8`. -/
theorem lim0 (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) {g : Nat → BitVec 64}
    (hg : GhR c sp g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0) {p : BitVec 64} (h : InLim (B.envAt k g d) lim p) :
    ∃ q ∈ lim, c.R.toNat - 8 + q.2.1 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hl q hq, regions_ghx hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  rw [KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  exact ⟨q, hq, h1, h2⟩

/-- The walk to the loop's head writes `24(%rsp)` and `144(%rsp)`. -/
abbrev limHd : List (Nat × Nat × Nat) := [(0, 32, 40), (0, 152, 160)]

/-- **What the walk to the loop's head writes is the handler's.** -/
theorem limH_fw (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) {g : Nat → BitVec 64}
    (hg : GhR c sp g) {d : MachineData} {p : BitVec 64} (h : InLim (B.envAt k g d) limHd p) :
    fw c p := by
  have hN := frame_nat H.toHFrame
  obtain ⟨q, hq, h1, h2⟩ := lim0 H hrs hg (by decide) h
  simp only [limHd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only at h1 h2
  · exact Or.inr (Or.inl ((inRange_R hN (o := 24) (n := 16) (by decide)).2 ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((inRange_R hN (o := 144) (n := 8) (by decide)).2 ⟨by omega, by omega⟩))))

/-! ## The numbers -/

omit [Host] in
/-- **`24 len`** as the code forms it (`(n << 3) + 2 (n << 3)`), `n` below `2^32`. -/
theorem len24T_eval [Kraken.Labels] {env : Env} {n : Nat}
    (h46 : env.vars 46 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (len24T.eval env).toNat = 24 * n := by
  have hsc : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [len24T, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h46, hsc]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

/-- **The values' count at `popRet`**, ghost 46: the word at `ro + 16(%rsp)`. -/
theorem len_word (Q : PopCode) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH Q.popRet P g st)
    (hg : GhR c sp g) {n : Nat}
    (hn : WordAt st.data.dmem (c.R + BitVec.ofNat 64 (Q.ro + 16)) 8 n) :
    (Q.popRet.envAt k g st.data).vars 46 = BitVec.ofNat 64 n := by
  have hw := PutKit.cut_word hA (r := 0) (off := Q.ro + 24) (n := 8) (v := .var 46)
    (by simp [PopAt.popRet, mkCutD, popWordsAt]) (x := (g 46).toNat) rfl (g 46).isLt
  have e : c.R - 8#64 + BitVec.ofNat 64 (Q.ro + 24) = c.R + BitVec.ofNat 64 (Q.ro + 16) := by
    rw [FrameAddress.sub8_add _ _ (by omega), show Q.ro + 24 - 8 = Q.ro + 16 by omega]
  rw [(base_gh (k := k) (B := Q.popRet) rfl hg).1, e] at hw
  have := wordAt_val_eq hw hn
  show g 46 = _
  apply BitVec.eq_of_toNat_eq
  rw [← this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (g 46).isLt]

/-- **The values' pointer at `popRet`**, ghost 45: the word at `ro + 8(%rsp)`. -/
theorem ptr_word (Q : PopCode) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH Q.popRet P g st)
    (hg : GhR c sp g) {ptr : BitVec 64}
    (hn : WordAt st.data.dmem (c.R + BitVec.ofNat 64 (Q.ro + 8)) 8 ptr.toNat) :
    (Q.popRet.envAt k g st.data).vars 45 = ptr := by
  have hw := PutKit.cut_word hA (r := 0) (off := Q.ro + 16) (n := 8) (v := .var 45)
    (by simp [PopAt.popRet, mkCutD, popWordsAt]) (x := (g 45).toNat) rfl (g 45).isLt
  have e : c.R - 8#64 + BitVec.ofNat 64 (Q.ro + 16) = c.R + BitVec.ofNat 64 (Q.ro + 8) := by
    rw [FrameAddress.sub8_add _ _ (by omega), show Q.ro + 16 - 8 = Q.ro + 8 by omega]
  rw [(base_gh (k := k) (B := Q.popRet) rfl hg).1, e] at hw
  exact BitVec.eq_of_toNat_eq (wordAt_val_eq hw hn)

omit [Host] in
/-- A word the walk stored: the newest write covering its 8 bytes. -/
theorem wordAt_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  wordAt_of_kword (hm.bytesAt_write hb hle hw)

/-! ## To the next hint -/

/-- **The pop succeeding, from its return** (a `PopCode`, the values' loop `L` at its head): no
values, the next hint as it is; else the values' loop (`loop_run`), to the next hint with
`WitnessNext` (the handler's frame writes `F`: `fw`'s and the cuts' dirty ranges), or a stop
entry. -/
theorem ok_next (hp : WOn ρ k c rd sp) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : WitnessPre c rd r sp es) (Q : PopCode)
    (L : LoopCode) (hLi : L.i = Q.hd) (hsr : SegMem.SameRanges c.s s0) (hroom : Room ρ s0 1 1) (hl : len < 2 ^ 32)
    {F : BitVec 64 → Prop} (hF : ∀ p, fw c p → F p)
    (hD : ∀ g d p, GhR c sp g → InLim (Q.popRet.envAt k g d) Q.popRet.dirty p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p → F p)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH Q.popRet (POk c rd r sp es b len Q.ro s0) g st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      b + len ≤ maxCells ∧ ∃ vs st0, popStream r.streams c.sid len = .ok (vs, st0) ∧
        WitnessNext c F kept (putRunSeg s0 b vs) sp st0 es st'.data) ∨
      ρ.Stp st') st := by
  have ho := hsr.1
  obtain ⟨hg, hdf, hrun, vs, st0, hmod, ptr, hOk, hPtr, hLen, hnwP, hvals, hstr, σ1, h1, tb1,
    hs⟩ := hA.p
  have HF := H.toHFrame
  have hN := frame_nat HF
  obtain ⟨hsid, -, -, -, -, hvl, rfl⟩ := popStream_ok hmod
  have hreg := regions_gh (k := k) (B := Q.popRet) rfl hg.toGhR (d := st.data)
  have hb0 : (Q.popRet.envAt k g st.data).base 0 = c.R - 8#64 :=
    (base_gh (k := k) (B := Q.popRet) rfl hg.toGhR).1
  have hrsp0 : rspOf st.data = c.R := cut_rsp rfl rfl hA hg.toGhR
  -- The handler's end at `popRet`.
  have E0 : HandlerEnd c F kept st.data :=
    exit_endG HF hA (by rw [hreg]; rfl) rfl
      (fun x hx ↦ by simp only [kept, List.mem_singleton] at hx; subst hx; rfl) hdf
      (fun p h hp ↦ hD g st.data p hg.toGhR h hp)
  -- The tag is `-1`, an `Ok`.
  have hT : tagC.eval (Q.popRet.envAt k g st.data) = false := by
    rw [tagC, tagT_eval (tag_word Q hA hg.toGhR (t := 2 ^ 32 - 1) hOk)]
    decide
  -- The values' count.
  have hL46 := len_word Q hA hg.toGhR hLen
  have hEq : eqzC.eval (Q.popRet.envAt k g st.data) = decide (vs.length = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Q.popRet.envAt k g st.data).vars 46)
      ((Q.popRet.envAt k g st.data).vars 46)) (BitVec.ofNat 64 0) = _
    rw [hL46]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
    exact Arith.Put.eq64 (by omega) (by decide)
  have hcond : ∀ {lf : Leaf} {sb : SBool × Bool}, CondsOk (Q.popRet.envAt k g st.data) lf.conds →
      sb ∈ lf.conds → sb.1.eval (Q.popRet.envAt k g st.data) = sb.2 := fun hcd hc ↦
    PutKit.allOf_mem
      (P := fun p : SBool × Bool ↦ p.1.eval (Q.popRet.envAt k g st.data) = p.2) hcd hc
  obtain ⟨cs, lv, hw, hlv⟩ := Q.popW
  refine hp.walk hA (hp.cut4 hg.toGhR rfl rfl (hp.has_step H hsid hs hs.frame.2.1 hs.frame.2.2.1 hs.held.table)) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st1 ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hlv lf hlf with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hl', -⟩ <;> rw [hl'] <;> trivial
  rcases hlv lf hlf with ⟨-, hc, -⟩ | ⟨hl', -, hc, hL⟩ | ⟨hl', -, hc, hL⟩
  · -- an `Err`: not so
    have h0 := hcond hcd hc
    rw [hT] at h0
    cases h0
  · -- no values: the next hint
    rw [hl'] at hpc
    obtain ⟨hnil, hrsp, hr15⟩ := hL
    have h0 := hcond hcd hc
    simp only at h0
    rw [hEq] at h0
    have hv0 : vs = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true h0)
    subst hv0
    have same : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
      hm.sameOutside_within hA.wf hnil p fun ⟨_, hq, _⟩ ↦ by cases hq
    refine .done _ (.inl ⟨hpc, hrun, [], _, hmod,
      { rsp := ?_, saved := ?_, df := hm.df.trans hdf,
        keep := fun p hp hf ↦ (same p).trans (E0.keep p hp hf),
        step := ⟨σ1, h1, tb1, hs.of_same same⟩,
        streams := fun i hi ↦ streamAt_of_agree (hstr i hi) fun q _ ↦ same _ }⟩)
    · show st1.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp]
      show (Q.popRet.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
      rw [hb0]
      exact BitVec.sub_add_cancel _ _
    · intro x hx
      simp only [kept, List.mem_singleton] at hx
      subst hx
      show st1.data.regs.get64 .r15 = _
      rw [hm.regs .r15 _ hr15]
      exact hA.fixed.regs .r15
  -- the values' loop
  rw [hl'] at hpc
  obtain ⟨hrspH, hr15, hrbx, hr13, hlimW, hptrW, hlenW8⟩ := hL
  have h0 := hcond hcd hc
  simp only at h0
  rw [hEq] at h0
  have hn0 : 0 < vs.length := Nat.pos_of_ne_zero (of_decide_eq_false h0)
  have hwf := hA.wf
  have hk' : Kept st.data.dmem st1.data.dmem := hm.kept_ro hwf
  have hwF : SameOutside st.data.dmem st1.data.dmem F := fun p hp ↦
    hm.sameOutside_within hwf hlimW p fun hq ↦ hp (hF _ (limH_fw H rfl hg.toGhR hq))
  have hw' : SameOutside st.data.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    hm.sameOutside_within hwf hlimW p fun hq ↦ hp (lim_frame H rfl hg.toGhR (by decide) p hq)
  have hr' : rspOf st1.data = c.R := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspH]
    show (Q.popRet.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  have hdf' : st1.data.df = false := hm.df.trans hdf
  -- The step to the head: the pop's, then the walk's frame writes.
  have F := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hnoF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ σ1.own p := fun p hp ho ↦ by
    obtain ⟨hmp, hno, hnb⟩ := frame_byte HF hp
    rcases hs.own ho with h | h | h
    · exact hno h
    · exact KeccakGkr.not_isNone_of_isSome hmp h
    · exact hnb h
  have hs2 : SegStep c.rt (c.S + 8) σ1 c.sa h1 s0 c.pg c.pgt c.ga c.n c.gh tb1 c.W σ1 h1 s0 tb1
      st.data st1.data :=
    SegStep.of_writes hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2.1 hs.held.live hk' hw'
      (fun _ hp ↦ .inr (.inr hp)) hnoF (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
      (hs.held.agree hk' fun p hp ↦ hw' p fun hin ↦ foot_not_frame hs.held F hp hin) rfl
      fun p hp ↦ mapped_byte F.mapped hp
  have hsT : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ nextBytes sp c.sid p) σ1 h1 s0 tb1 c.m0 st1.data :=
    (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 ho fun p h1 h2 ↦ by
      unfold scratchRet at h1 h2
      rw [hrsp0, ← H.rsp] at h2
      exact absurd h1 h2).mono fun p hp ↦ hp.elim id .inl
  -- The loop's context, at the head.
  have hWro : ∀ p, c.W p ∨ nextBytes sp c.sid p → ¬ RoByte p := fun p h ↦ h.elim (W_ro HF)
    fun hn ↦ by
      obtain ⟨i, hi, rfl⟩ := byte_of (next_blk H hsid hn)
      exact (H.block hsid).ro i hi
  have Hc : HFrame (c.at σ1 h1 s0 tb1 st1.data) :=
    { rsp := hr'
      on := H.on.of_step hsT (hr'.trans H.rsp.symm) hdf' hWro
      align := H.align
      frame := (FrameOk.of_step H.on H.frame H.lookupsOff hsT).1
      lookupsOff := (FrameOk.of_step H.on H.frame H.lookupsOff hsT).2
      ownPaged := ownPaged_of_own H.ownPaged ho }
  -- The values.
  have hvb : ∀ j < vs.length, ∀ q < 24, ValByte c (valA ptr j + BitVec.ofNat 64 q) :=
    fun j hj q hq ↦ by
      obtain ⟨ho, hmp, hseg, htb, hW⟩ := H.rdOk _ ((hvals j hj).2 q hq)
      exact ⟨hmp, ho, hseg, htb, hW⟩
  have V : ValsOk (c.at σ1 h1 s0 tb1 st1.data) ptr b vs :=
    { nw := hnwP
      word := fun j hj ↦ by
        rw [show valF vs j = vs[j] by
          simp only [valF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            Option.getD_some]]
        exact wordE_of_agree (hvals j hj).1 fun q hq ↦
          hw' _ fun hf ↦ (hvb j hj q hq).2.2.2.2 (.inr hf)
      byte := fun j hj q hq ↦ ValByte.step HF hsT ho hr' (hvb j hj q hq)
      bLt := by omega }
  -- The head at `j = 0`.
  have hsa : WordAt st1.data.dmem c.R 8 c.sa.toNat := by
    have hw := PutKit.cut_word hA (r := 0) (off := 8) (n := 8) (v := .ptr 1 0)
      (by simp [PopAt.popRet, mkCutD, frameWordsH]) (x := c.sa.toNat)
      (by
        show ((Q.popRet.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [(base_gh (k := k) (B := Q.popRet) rfl hg.toGhR).2.1, FrameAddress.z0,
          BitVec.add_zero])
      c.sa.isLt
    rw [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at hw
    refine hw.of_agree fun i hi ↦ hm.sameOutside_within hwf hlimW _ fun hq ↦ ?_
    obtain ⟨q, hq, h1, h2⟩ := lim0 H rfl hg.toGhR (by decide) hq
    have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    rw [e] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hptr : WordAt st1.data.dmem (c.R + 24#64) 8 ptr.toNat := by
    have hw := wordAt_write hm (r := 0) (o := 32) (by rw [hreg]; rfl) (by decide) hptrW
    rw [show (Sym.var 45).eval (Q.popRet.envAt k g st.data) = ptr from
        ptr_word Q hA hg.toGhR hPtr,
      FrameAddress.sub8_add _ _ (by decide)] at hw
    exact hw
  have hlenW : WordAt st1.data.dmem (c.R + 144#64) 8 (24 * vs.length) := by
    have hw := wordAt_write hm (r := 0) (o := 152) (by rw [hreg]; rfl) (by decide) hlenW8
    rw [len24T_eval hL46 (by omega), FrameAddress.sub8_add _ _ (by decide)] at hw
    exact hw
  have H0 : HeadAt L k (c.at σ1 h1 s0 tb1 st1.data) ptr b vs 0 st1 :=
    { pc := by rw [hLi]; exact hpc
      rsp := hr'
      df := hdf'
      r13 := by
        show st1.data.regs.get64 .r13 = _
        rw [hm.regs .r13 _ hr13]
        rfl
      rbx := by
        show st1.data.regs.get64 .rbx = _
        rw [hm.regs .rbx _ hrbx, Nat.add_zero]
        exact hg.b
      r15 := rfl
      segW := hsa
      ptrW := hptr
      lenW := hlenW
      keep := fun _ _ _ ↦ rfl
      step := ⟨σ1, h1, tb1, SegStep.of_writes (X := fun _ ↦ False) Hc.on.rt.2.1 Hc.on.rt.2.2.1
        Hc.on.rt.2.2.2.2.1 Hc.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
        (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) Hc.on.held rfl (fun _ h ↦ h.elim)⟩ }
  have hr15' : reg st1.data .r15 = reg c.m0 .r15 := by
    show st1.data.regs.get64 .r15 = _
    rw [hm.regs .r15 _ hr15]
    exact hA.fixed.regs .r15
  obtain ⟨Ps, hPs, hPb⟩ := hp.sitesOff
  have hPw : ∀ p, Ps p → ¬ (c.W p ∨ nextBytes sp c.sid p) := fun p h ↦ fun hw ↦ hw.elim (hPs.w p h) fun hn ↦ hPb p h (next_blk H hsid hn)
  refine (loop_run L (c := c.at σ1 h1 s0 tb1 st1.data) (hp.toOn.atW hPs hPw hsT hsr hroom) hO hG hSp Hc ⟨Ps, hPs.at HF hPw hsT hr' ho⟩ (fun j hj d q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byte_of hq
    exact hp.shared d _ ((hvals j hj).2 i hi)) V hn0 H0).monoR
    fun st2 h ↦ h.imp (fun ⟨hpc2, LE⟩ ↦ ?_) id
  obtain ⟨hr2, hdf2, hr152, hkeep2, σ2, h2, tb2, hsL⟩ := LE
  refine ⟨hpc2, hrun, vs, _, hmod,
    { rsp := hr2, saved := ?_, df := hdf2, keep := fun p hp hf ↦ ?_, step := ?_,
      streams := fun i hi ↦ ?_ }⟩
  · intro x hx
    simp only [kept, List.mem_singleton] at hx
    subst hx
    exact hr152.trans hr15'
  · exact (hkeep2 p hp fun hi ↦ hf (hF _ (iterW_fw HF hi))).trans
      ((hwF p hf).trans (E0.keep p hp hf))
  · refine ⟨σ2, h2, tb2, ?_⟩
    rw [putRunSeg_eq]
    refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hsT hsL ho fun p h1 h2 ↦ ?_).mono
      fun p hp ↦ hp.elim id fun hw ↦ .inl (hw.imp_left fun h ↦ ?_)
    · refine absurd ?_ h2
      unfold scratchRet at h1 ⊢
      rwa [hr', ← H.rsp]
    · unfold scratchRet at h ⊢
      rwa [H.rsp, ← hr']
  · have hi' : i < r.streams.size := by
      simpa only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using hi
    have B : StreamBlockOk c rd (sp + BitVec.ofNat 64 (40 * i)) := by
      by_cases hie : i = c.sid
      · subst hie; exact H.block hsid
      · exact H.others i hi' hie
    refine streamAt_of_agree (hstr i hi) fun q hq ↦ ?_
    have hv0 := B.keep HF q hq
    have hv : ValByte c (sp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 q) := hv0
    have hv1 := ValByte.step HF hsT ho hr' hv
    exact (ValByte.keep (c := c.at σ1 h1 s0 tb1 st1.data) hsL hv1 hv1.2.2.2.2).trans
      (hw' _ fun hf ↦ hv0.2.2.2.2 (.inr hf))

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
