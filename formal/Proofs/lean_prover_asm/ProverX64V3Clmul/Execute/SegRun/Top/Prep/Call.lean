module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Runtime.Common
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.Segments.E1
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocA

/-!
# `segments::run`'s dispatch's preparation (x86-64): a leaf and a call at part (b)'s templates

Past `Prediction::own`'s call every template of part (b) has the base's regions and `memcpy`'s GOT
slot only (`pc` with no window of its own, `pc_regions`).

- `Leaf`: what a walk's leaf that writes only the frame below the pushes (`lim`) leaves: `Sofar`,
  `Go`, the frame off `lim`, memory kept mapped (`leaf_of`); a call leaf's RSP (`leaf_rsp`);
- `pc_call`: a call leaf from one such template to the next, for a callee whose return is an
  `RtPost` with its result `G` in the ranges `clim` or in outer memory `Gx`, or a stop;
- `memcpy_ret`: `memcpy`'s return as an `RtPost` that leaves the runtime as it was.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx}

/-- **A leaf's writes `lim` lie in the frame below the pushes.** -/
@[expose] def FrLim (lim : List (Nat × Nat × Nat)) : Prop := ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2400

instance (lim : List (Nat × Nat × Nat)) : Decidable (FrLim lim) := by
  unfold FrLim; infer_instance

/-- **After a leaf** from memory `d` (`Sofar`) to `d1` that writes the frame's ranges `lim`. -/
structure Leaf (c : Ctx) (σ : RtState) (lv : List Region) (tb : Option GPowHdr)
    (lim : List (Nat × Nat × Nat)) (d d1 : DataMem) : Prop where
  kept : Kept d d1
  sofar : Sofar c σ lv tb d1
  /-- Memory changed only on the call's stack. -/
  out : ∀ p, ¬ scratchRet c.m0 (c.S + segRunFrame) p → d1.get? p = d.get? p
  /-- The frame's byte `R + o` off `lim` (region `0`'s `o + 8`). -/
  frame : ∀ o < 2448, (∀ q ∈ lim, q.2.2 ≤ o + 8 ∨ o + 8 < q.2.1) →
    d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)

omit [Host] in
/-- `R + o` does not wrap, as numbers: `r` the entry's RSP, `F` the call's frame. -/
theorem frame_off_lt {r s F W o N : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) (h2 : r + 8 ≤ N)
    (ho : o < 2448) : r - 2440 + o < N := by
  omega

/-- **A walk's leaf that writes `lim`** from a template of `Serial.sc`. -/
theorem leaf_of {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {σ : RtState} {lv : List Region}
    {tb : Option GPowHdr} (hso : Sofar c σ lv tb st.data.dmem) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : FrLim lim) :
    Leaf c σ lv tb lim st.data.dmem st1.data.dmem := by
  have hsoL : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt c.k g st.data) lim) :=
    hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hreg : (A.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := h0
  have hsc : ∀ p, InLim (A.envAt c.k g st.data) lim p →
      scratch c.m0 (c.S + segRunFrame) p := fun p hp ↦
    Merge.frameLim_scratch hso hreg (fun q hq ↦ ⟨(hlim q hq).1, by have := (hlim q hq).2; omega⟩) hp
  refine ⟨hk, hso.write (fun p hp ↦ .inl (hsc p hp)) hsoL hk,
    fun p hp ↦ hsoL p fun hl ↦ hp (scratchRet_of_scratch (hsc p hl)), fun o ho hq ↦ hsoL _ ?_⟩
  rintro ⟨q, hq', b, sz, hb, h1, h2⟩
  rw [(hlim q hq').1, hreg] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  obtain ⟨-, hR8, hR, h3, h4⟩ := hso.toNats
  have hn := segRunFrame_eq
  have e : (c.R + BitVec.ofNat 64 o).toNat = c.R.toNat + o := ownToNat_add (by
    rw [hR]
    exact frame_off_lt hn h3 h4 ho)
  have hq2 := hq q hq'
  rw [e, hR, hR8] at h1 h2
  clear h4 e
  omega

/-- **RSP at a call leaf**: `R - 8`. -/
theorem leaf_rsp {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = c.R - 8#64 := by
  show st1.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt c.k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (A.envAt c.k g st.data).regions[0]? = _ from h0),
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

/-- **`Go` past a leaf.** -/
theorem Leaf.go {σ σ1 : RtState} {lv : List Region} {tb : Option GPowHdr} {d d1 d2 : DataMem}
    {lim : List (Nat × Nat × Nat)} (hl : Leaf c σ1 lv tb lim d1 d2) (h : Go c σ d σ1 d1)
    (hK : ∀ o, KeepO o → ∀ q ∈ lim, q.2.2 ≤ o + 8 ∨ o + 8 < q.2.1) : Go c σ d σ1 d2 :=
  ⟨fun p hp ↦ hl.kept p (h.kept p hp), fun p hs ht ↦ (hl.out p hs.2).trans (h.safe p hs ht),
    h.own, h.live, h.fresh,
    fun o ho ↦ (hl.frame o (by unfold KeepO at ho; omega) (hK o ho)).trans (h.frame o ho)⟩

/-- **A live block's bytes past a leaf.** -/
theorem Leaf.live_eq {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d d1 : DataMem}
    {lim : List (Nat × Nat × Nat)} (hl : Leaf c σ lv tb lim d d1) (hso : Sofar c σ lv tb d)
    {x : Region} (hx : x ∈ σ.live) {p : BitVec 64} (hp : InRange x.1 x.2 p) :
    d1.get? p = d.get? p :=
  hl.out p (hso.live_safe hx hp).2

/-- **An object's bytes past a leaf.** -/
theorem Leaf.obj_eq (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d d1 : DataMem} {lim : List (Nat × Nat × Nat)} (hl : Leaf c σ lv tb lim d d1)
    (hso : Sofar c σ lv tb d) {x : Region} (hx : x ∈ objRegions c) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : d1.get? p = d.get? p :=
  hl.out p (hso.obj_safe hL hx hp).2

/-! ## A call -/


/-- **`memcpy`'s return** from RSP's `S` bytes of stack: an `RtPost` that leaves the runtime at `σ`,
its destination none of the runtime's bytes or of its GOT slots'; the bytes copied, off the
callee's stack, from a mapped source; memory changed nowhere else. -/
theorem memcpy_ret {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    (hpre : RtPre rt S σ m) (h : UpToScratch S MemcpyPost m m')
    (hsrc : Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat)
    (hown : ∀ a, InRange (reg m .rdi) (reg m .rdx).toNat a → ¬ σ.own a)
    (hgot : GotApart (reg m .rdi) (reg m .rdx).toNat)
    (hscr : ∀ i < (reg m .rdx).toNat, ¬ scratch m S (reg m .rdi + BitVec.ofNat 64 i)) :
    RtPost rt S σ σ (InRange (reg m .rdi) (reg m .rdx).toNat) m m' ∧
      (∀ i < (reg m .rdx).toNat, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
        m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)) ∧
      SameOutside m.dmem m'.dmem
        (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) := by
  obtain ⟨⟨dd, ⟨-, hb, hs, hsv⟩, hsc⟩, hk⟩ := h
  obtain ⟨-, hinv, hla, hsr, hgs, hgo⟩ := hpre
  have hso : SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) := fun p hp ↦
    (hsc p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h))
  have hnot : ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hso p fun h ↦
    h.elim (fun h ↦ hown p h hp) fun h ↦ hsr p (scratchRet_of_scratch h) hp
  refine ⟨⟨⟨hsv.1, ProverAsm.Runtime.Kept.off hk⟩, rt.inv_frame σ _ _ hinv hnot,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hso p fun h ↦ hp ?_,
      fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hso
        fun l hl i hi h ↦ h.elim (hgot l hl i hi) fun h ↦
          hgo l hl i hi (scratchRet_of_scratch h),
      ⟨rfl, rfl⟩⟩, fun i hi ↦ ?_, hso⟩
  · exact h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)
  · refine (hsc _ (hscr i hi)).trans ?_
    have h1 := hb i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
    have h2 := hsrc i hi
    show dd.get? _ = _
    rw [h1]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
    rw [hv]
    rfl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
