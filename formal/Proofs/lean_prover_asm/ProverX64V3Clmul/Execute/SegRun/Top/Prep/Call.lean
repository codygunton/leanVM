module

public import ProverX64V3Clmul.Runtime.AllocAbort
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

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx}

/-- **The regions of a template of part (b) past `cReady`**: the base's, `memcpy`'s GOT slot. -/
theorem pc_regions {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) (i : Nat)
    (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) :
    (pc i regs words (ret := ret)).regions g = baseRegions c ++ [(g 45, 8)] :=
  hg.regions i regs (pw ++ words) [(45, 8)] [] [13] [] [] ret [(gotLabel "memcpy", 13)] [] []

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
  ⟨fun p ho hp ↦ hl.kept p (h.kept p ho hp), fun p hs ht ↦ (hl.out p hs.2).trans (h.safe p hs ht),
    h.own, h.live, h.fresh,
    fun o ho ↦ (hl.frame o (by unfold KeepO at ho; omega) (hK o ho)).trans (h.frame o ho), h.threads⟩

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

/-- **A call leaf between two templates of part (b) past `cReady`**, the callee's return an
`RtPost` whose result `G` lies in the ranges `clim` or in `Gx` (outer memory, no byte of the
template's regions: a block handed out, which no region covers), or a stop: from the leaf (its
machine `st1`), the next template `B` with the facts `P'` (given from the callee's postcondition),
or a stop. -/
theorem pc_call (hL : Layout c) {i i' ret ret' : Nat} {regs regs' : List (Reg64 × Sym)}
    {words words' : List Write} {A B : Cut2} (hAe : A = pc i regs words (ret := ret))
    (hBe : B = pc i' regs' words' (ret := ret')) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) (g45 : g 45 = gotAddr "memcpy")
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {σr : RtState} {lv : List Region}
    {tb : Option GPowHdr} (hso : Sofar c σr lv tb st.data.dmem)
    (henv : RunEnv c σr tb st.data.dmem) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true) (hlim0 : FrLim lim0)
    {l : Label} (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call l i'))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Qc m s.data) ∨ AllocAbort s)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {lim clim : List (Nat × Nat × Nat)}
    (hσ : ∀ q ∈ σ, 45 < q.1) (hres : ∀ q ∈ res, 45 < q.2)
    (hok : callOk2 σ res [] A B 14 S lim clim [] = true)
    (hcv : (A.dirty ++ lim ++ clim).all (covered σ (exOf res []) A B) = true)
    {G Gx : BitVec 64 → Prop} (hG : ∀ a, G a → InLim (A.envAt c.k g st.data) clim a ∨ Gx a)
    (hGx : ∀ a, Gx a → Out c a)
    (hGxR : ∀ (r : Nat) (b : BitVec 64) (k : Nat),
      (baseRegions c ++ [(g 45, 8)])[r]? = some (b, k) → ∀ j < k, ¬ Gx (b + BitVec.ofNat 64 j))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data → ∃ σ',
      RtPost c.rt (c.S + WalkMem.walkFrame) σr σ' G st1.data st2.data ∧
        P' (gC σ res [] (A.envAt c.k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH B P'
      (gC σ res [] (A.envAt c.k g st.data) st2.data) st2 c.rel ∨ AllocAbort st2) st1 := by
  subst hAe
  have hRg : (pc i regs words (ret := ret)).regions g = baseRegions c ++ [(g 45, 8)] :=
    pc_regions hg i regs words ret
  have h0 : ((pc i regs words (ret := ret)).regions g)[0]? = some (c.R - 8#64, 2456) := by
    rw [hRg]; rfl
  have hl := leaf_of hA h0 hso hm hw hlim0
  have hrsp1 := leaf_rsp h0 hm hrsp
  have hso1 := hl.sofar
  set E := (pc i regs words (ret := ret)).envAt c.k g st.data
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) →
      ∀ j < k, (st1.data.dmem.get? (b + BitVec.ofNat 64 j)).isSome :=
    fun r b k hr j hj ↦ hl.kept _ (hA.wf.mapped r b k hr j hj)
  have happ : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → ∀ j < k,
      ¬ (σr.own (b + BitVec.ofNat 64 j) ∨
        scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 j)) := by
    intro r b k hr j hj
    have hr' : (baseRegions c ++ [(g 45, 8)])[r]? = some (b, k) := hRg ▸ hr
    by_cases hw : r ∈ wIdx
    · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt r hw)] at hr'
      have hno := not_out_of_wIdx hw hr' hj
      rintro (ho | hs)
      · exact hno (hso1.out_of_own ho)
      · exact hno (hso1.out_of_calleeScratch hL hrsp1 hs)
    · have key : ¬ σr.own (b + BitVec.ofNat 64 j) ∧
          ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 j) := by
        by_cases h13 : r < 13
        · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at hr'
          exact base_ro hL hso henv hr' hw hj
        rw [List.getElem?_append_right (by rw [baseRegions_length]; omega),
          baseRegions_length] at hr'
        rcases Nat.eq_zero_or_pos (r - 13) with e | e
        · rw [e] at hr'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
          rw [g45]
          exact got_ro hso (by decide) hj
        · rw [List.getElem?_eq_none (by simp; omega)] at hr'
          cases hr'
      rintro (ho | hs)
      · exact key.1 ho
      · exact key.2 (scratchRet_of_scratch (scratch_callee hrsp1 hs))
  have hi : B.i = i' := by rw [hBe]; rfl
  refine At2.callS (Stp := AllocAbort) (B := B) (P' := P') (H' := NoH) hA hm hpc hspec hPc hi
    (σ := σ) (res := res) (resM := []) (p := 14) (lim := lim) (clim := clim) (cp := [])
    (Rc := fun a ↦ σr.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨ Gx a ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 hpost ↦ ?_
  obtain ⟨σ', hrt, hP⟩ := hQ st2 hpost
  set g' := gC σ res [] E st2.data with hg'd
  have hgl : ∀ j ≤ 45, g' j = g j := fun j hj ↦ by
    rw [hg'd, gC_gok σ res [] E st2.data j (Bool.eq_false_iff.mpr fun h ↦ by
      simp only [exOf, List.map_nil, List.append_nil, List.contains_eq_mem, List.mem_map,
        decide_eq_true_eq] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact absurd (hres q hq) (by omega))]
    unfold sv
    have : σ.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := hσ q hq
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [this]
    rfl
  have hg' : BaseG c it g' := Merge.baseG_of_low hg fun j hj ↦ hgl j (by omega)
  have hRB : B.regions g' = baseRegions c ++ [(g' 45, 8)] := by
    rw [hBe]; exact pc_regions hg' i' regs' words' ret'
  have hlen : B.rs.length ≤ 14 := by rw [hBe]; exact Nat.le_refl _
  refine ⟨CallEff.of_rt_mix hrt hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun a ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha)) hG (fun a ha ↦ .inl (hGx a ha))
      hmapped (fun r b k hr j hj h ↦ ?_),
    (fun q hq ↦ by cases hq), fresh2_none hlen, (fun q hq ↦ by rw [hBe] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ ?_, hP⟩
  · -- the regions: off the runtime's memory, the callee's stack and the block written
    rcases h with h | h | h
    · exact happ r b k hr j hj (.inl h)
    · exact happ r b k hr j hj (.inr h)
    · exact hGxR r b k (hRg ▸ hr) j hj h
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ Serial.spillAligned ++ [] := by rw [hBe] at hq; exact hq
    rw [List.append_nil] at hq'
    have hb : ∀ r < 13, (B.envAt c.k g' st2.data).regions[r]? = (baseRegions c)[r]? := fun r hr ↦ by
      show (B.regions g')[r]? = _
      rw [hRB, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
    exact spill_ok hg' hL ((hb 0 (by decide)).trans rfl) ((hb 10 (by decide)).trans rfl)
      ((hb 11 (by decide)).trans rfl) q hq'
  · -- the frame
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)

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
