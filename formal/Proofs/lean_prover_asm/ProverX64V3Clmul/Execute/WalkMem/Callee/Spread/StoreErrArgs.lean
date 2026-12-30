module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesBare
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreErrKit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkGrow

/-!
# `Mem::spread` (x86-64): `Mem::conflict`'s arguments from the body

`SInv.errArgs`: at the call of `Mem::conflict(frame + 200, self, p, v)` from the body (RSP at the
frame's base), `ErrArgs` with the callees' stack: the result the frame's `200..304` (of the call's
stack, so apart from all a run hands out), `v` and the program's sites as at the entry.

- `SCtx.Pre.apart_sub`: a range apart from the call's stack is apart from a part of the frame;
- `SInv.notSrc_same`: a byte no run hands out nor writes keeps its value, and is none of the blocks
  held nor `TABLE`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open NativeRustcX64.Sym (addr_add)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome toNat_sub_of_le
  toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (errBytes handed_byte OutOk)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- **A part of the frame below the pushes** is apart from a range apart from the call's stack. -/
theorem SCtx.Pre.apart_sub (hP : c.Pre) {o n : Nat} (hon : o + n ≤ 352) {a : BitVec 64} {k : Nat}
    (h : Apart a k (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8)) :
    Apart (c.F + BitVec.ofNat 64 o) n a k := by
  have hT := hP.1.rt.1.1
  have hF := hP.F_toNat
  have e : c.T = c.S + 352 := rfl
  have hnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  have hs : (rspOf c.m0 - BitVec.ofNat 64 c.T).toNat = (rspOf c.m0).toNat - c.T :=
    toNat_sub_of_le hT
  have ho : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o := toNat_add_of_lt (by omega)
  unfold Apart at h ⊢
  rw [hs] at h
  rw [ho]
  omega

/-- **A byte no run hands out nor writes**: the start's data, not its runtime's, none of the start's
`Mem`'s regions, off its `TABLE`, the call's stack and the result: it keeps its value, is not the
runtime's, of no block held, off `TABLE` now. -/
theorem SInv.notSrc_same (h : SInv c s tmp m) (hP : c.Pre) {q : BitVec 64} (ho : ¬ c.σ0.own q)
    (hmap : (c.m0.dmem.get? q).isSome) (hM : ¬ InRegions (memRegions c.ma c.hm0 c.x0) q)
    (hst : ¬ scratchRet c.m0 c.T q) (hout : ¬ InRange c.out errBytes q)
    (hT0 : ¬ TableMem c.tb0 q) :
    m.dmem.get? q = c.m0.dmem.get? q ∧ ¬ s.σ.own q ∧
      ¬ InRegions (s.hm.blocks s.x ++ tmp) q ∧ ¬ TableMem s.tb q := by
  have hB : ¬ InRegions c.B0 q := fun ⟨b, hb, hqb⟩ ↦ hM ⟨b, List.mem_cons_of_mem _ hb, hqb⟩
  have hns : ¬ c.Src q := src_not_ext ho hmap hB
  have hTm : ¬ TableMem s.tb q := by
    rintro (hq | ⟨g, hg, b, hb, hqb⟩)
    · exact hT0 (.inl hq)
    · cases ht0 : c.tb0 with
      | some g0 =>
        have e : s.tb = c.tb0 := h.step.table (by rw [ht0]; rfl)
        rw [e] at hg
        exact hT0 (.inr ⟨g, hg, b, hb, hqb⟩)
      | none =>
        have hnew : b ∈ tableNew c.tb0 s.tb := by rw [ht0, hg]; exact hb
        exact hns ⟨(handed_byte (h.step.tableHanded b hnew) hqb).1,
          (handed_byte (h.step.tableHanded b hnew) hqb).2.2⟩
  have hW : ¬ c.W q := by
    rintro (hs | hm' | ho')
    · exact hst (scratchRet_of_scratch hs)
    · exact hM ⟨_, List.mem_cons_self, hm'⟩
    · exact hout ho'
  exact ⟨h.same ho hmap hB hTm hW, h.notOwn ho hmap hB,
    fun ⟨b, hb, hqb⟩ ↦ hns (h.src hP hb hqb), hTm⟩

/-- **A fact of the program holds still**, if it reads only the sites. -/
theorem SInv.programIs {B : DataMem → BitVec 64 → Prop} (hB : Framed B) (h : SInv c s tmp m) (hP : c.Pre) (hb : ProgramIs B c.m0.dmem c.ma) : ProgramIs B m.dmem c.ma := fun p hp ↦ by
  obtain ⟨-, R, ⟨pp, hpw, hps⟩, -, hR⟩ := hP.2.2.2.2.2.2.2.2.2.2.2
  have hp' : WordAt m.dmem (c.ma + 728#64) 8 pp.toNat := hpw.of_agree fun i hi ↦ by
    rw [addr_add]
    exact h.kept (728 + i) (.inl ⟨by omega, by omega⟩)
  obtain rfl : p = pp := BitVec.eq_of_toNat_eq (hp.2.symm.trans hp'.2)
  exact hB (hb p hpw) fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR q ((hps _ fun _ _ ↦ rfl).2 q hq)
    exact (h.notSrc_same hP h1 h2 h3 h5 h4 h6).1

/-- **`Mem::conflict`'s arguments** at a call from the body, RSP at the frame's base, the result
the frame's `200..304`, `v` at RCX. -/
theorem SInv.errArgs (h : SInv c s tmp m) (hP : c.Pre) (hr : rspOf m = c.F)
    (hrdi : reg m .rdi = c.F + 200#64) (hrcx : reg m .rcx = c.vp) :
    ErrArgs s.σ c.S c.ma s.hm s.x s.tb c.v m := by
  have P := hP.1
  have hT := P.rt.1.1
  have hF := hP.F_toNat
  have e : c.T = c.S + 352 := rfl
  have hnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  have hsub := hP.sub_frame hr
  set out := c.F + BitVec.ofNat 64 200 with hout
  have hoN : out.toNat = c.F.toNat + 200 := toNat_add_of_lt (by omega)
  have honw : NoWrap out errBytes := by unfold NoWrap errBytes; omega
  have hoStack : ∀ q, InRange out errBytes q → scratchRet c.m0 c.T q := fun q hq ↦
    scratchRet_of_scratch (hP.frame_scratch (o := 200) (by decide) hq)
  have hoExt : ∀ i < errBytes, ¬ c.Src (out + BitVec.ofNat 64 i) := fun i hi hs ↦
    src_not_stack (hoStack _ (SegWalk.inRange_of_lt _ hi)) hs
  have hap : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) →
      Apart out errBytes a k := fun h' ↦ hP.apart_sub (o := 200) (by decide) h'
  have hsN : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.F.toNat - c.S := by
    rw [toNat_sub_of_le (by rw [hr]; omega), hr]
  obtain ⟨hvm, hvnw, hvown, hvgot, hvst⟩ := hP.2.2.1
  -- The start's sites, and their reads.
  obtain ⟨hec0, R, ⟨pp, hpw, hps⟩, hR0, hR⟩ := hP.2.2.2.2.2.2.2.2.2.2.2
  have hRq : ∀ q, R q → m.dmem.get? q = c.m0.dmem.get? q ∧ ¬ s.σ.own q ∧
      ¬ InRegions (s.hm.blocks s.x ++ tmp) q ∧ ¬ TableMem s.tb q ∧ (c.m0.dmem.get? q).isSome ∧
      ¬ InRange c.ma memBytes q ∧ ¬ scratchRet c.m0 c.T q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR q hq
    exact ⟨(h.notSrc_same hP h1 h2 h3 h5 h4 h6).1, (h.notSrc_same hP h1 h2 h3 h5 h4 h6).2.1,
      (h.notSrc_same hP h1 h2 h3 h5 h4 h6).2.2.1, (h.notSrc_same hP h1 h2 h3 h5 h4 h6).2.2.2, h2,
      fun hm' ↦ h3 ⟨_, List.mem_cons_self, hm'⟩, h5⟩
  unfold ErrArgs
  rw [hrdi, hrcx]
  refine ⟨⟨fun i hi ↦ ?_, honw, fun q ⟨r, hr', hq⟩ ↦ ?_, fun l hl i hi hin ↦ ?_, ?_⟩,
    ⟨(h.base hP).v, hvnw, fun q ⟨r, hr', hq⟩ ↦ ?_, hvgot, hP.apartSub hr hvst⟩,
    fun r hr' ↦ ⟨?_, ?_⟩, ?_, ?_, fun h0 ↦ ?_, hap hvst, fun r hr' ↦ ?_, ?_, h.v_word hP,
    ⟨fun pr hpr ↦ Hints.BytesAt.of_agree (hec0.1 pr hpr) fun i hi ↦
      (hRq _ (hR0 _ ⟨_, List.mem_map_of_mem hpr, Hints.inRange_off0 hi⟩)).1,
      fun r hr' ↦ ⟨(hec0.2 r hr').1, hP.apartSub hr (hec0.2 r hr').2.1,
        fun i hi ↦ (hRq _ (hR0 _ ⟨r, hr', Hints.inRange_off0 hi⟩)).2.1⟩⟩,
    R, ⟨pp, WordAt.of_agree hpw fun i hi ↦ ?_, fun d' hd' ↦ hps d' fun q hq ↦
      (hd' q hq).trans (hRq q hq).1⟩, hR0, fun q hq ↦ ?_⟩
  · -- Mapped.
    have := (h.base hP).frame (200 + i) (by unfold frameBytes errBytes at *; omega)
    rwa [← addr_add] at this
  · rw [List.mem_singleton.mp hr'] at hq
    exact (h.stack_off hP (hoStack q hq)).1
  · exact hP.1.rt.2.2.2.2.2 l hl i hi (hoStack _ hin)
  · -- Apart from the callees' stack.
    unfold Apart
    rw [hsN, hoN]
    unfold errBytes
    omega
  · rw [List.mem_singleton.mp hr'] at hq
    have hv : ¬ c.σ0.own q := hvown q ⟨_, List.mem_singleton_self _, hq⟩
    exact h.notOwn hv (isSome_of_mapped' hvm hq) fun ⟨b, hb, hqb⟩ ↦ not_inRange_of_apart' hvnw
      (P.held.disj.1 b (List.mem_cons_of_mem _ hb)) (hP.2.2.2.1 b (List.mem_cons_of_mem _ hb)).2
      hq hqb
  · exact h.apart_mem (by decide) honw hoExt (fun r hr ↦ hap (P.stack r hr)) r hr'
  · exact h.apart_mem (by decide) hvnw hP.v_ext (fun r hr ↦ (hP.2.2.2.1 r hr).2) r hr'
  · exact h.tableOff (by decide) honw hoExt fun r hr' ↦ by
      rw [List.mem_singleton.mp hr']
      exact ⟨hap P.tableOff.1, fun g hg b hb ↦ hap (P.tableOff.2 g hg b hb)⟩
  · exact h.tableOff (by decide) hvnw hP.v_ext hP.2.2.2.2.2.1
  · obtain ⟨h00, hc⟩ := h.mask h0
    rw [hc]
    exact apart_symm' (hap (P.emptyStack h00))
  · rw [List.mem_singleton.mp hr']
    exact ⟨fun l hl ↦ apart_symm' (hap (P.consts.1 l hl).2.2.2.1), apart_symm' (hap P.consts.2.2.2.1),
      apart_symm' (hap P.consts.2.1.2.1.2.2.1)⟩
  · exact apart_symm' (hap P.vtable.2.2.1)
  · rw [addr_add]
    exact h.kept (728 + i) (.inl ⟨by omega, by omega⟩)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hRq q hq
    refine ⟨h2, by rw [h1]; exact h5, fun ⟨r, hr', hqr⟩ ↦ ?_, fun hq' ↦ h7 (hoStack q hq'),
      fun hq' ↦ h7 (hsub.1 q hq'), h4⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h6 hqr
    · exact h3 ⟨r, List.mem_append_left _ hr', hqr⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
