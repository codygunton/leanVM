module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Execute.HeapBaseRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndWords
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `merge`'s head in `segments::run` (x86-64): `start_of(r) == end`, from `cCmp` to `cBcmp`

`wCmp` from `cCmp` (`CmpBP`) compares output `j`'s run's start with `Prediction::start(b)`
(`segments.rs:374`): the frame, `next_free` and the cursors' counts, each difference a leaf at
`cFailB`, then `bcmp(B, A, 8 len)` returning to `cBcmp`. The leaves and `bcmp` write only the
call's stack (`limC`, the callee's scratch stack), off the frame's words the facts read.

- `BlkP`: the facts at the cuts past `cCmp` (`CmpBP` without `B`'s entries and the frame's word
  `88`), kept by such writes (`BlkP.keep`, `BlkP.leaf`);
- `cmp_facts`: output `j`'s words the checks read, and what each check decides;
- `FailBP` at `cFailB`: `BlkP` and the start check failed (`StartOk` does not hold), so `FailB`
  (`failBP_failB`); `BcmpP` at `cBcmp`: `BlkP` and EAX zero exactly when `StartOk` holds;
- `cmp_fail`, `cmp_call`: a failed check's leaf, the call's; `cmp_walk`: the step.

`bcmp`'s contract (`BcmpSpec`) does not state the direction flag: `DfKept` keeps it (`spec_dfm`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Trace (ofNat_toNat' eval_load)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

public section

/-! ## Ghosts, templates, contracts -/

section

variable [Kraken.Labels]

/-- An edge that binds no ghost keeps them. -/
theorem gOf_nil (E : Env) : gOf [] E = E.vars := funext fun _ ↦ rfl

/-- A call without results that binds no ghost keeps them. -/
theorem gC_nil (E : Env) (d : MachineData) : gC [] [] [] E d = E.vars := funext fun _ ↦ rfl

omit [Kraken.Labels] in
/-- A 4-byte word's value is below `2 ^ 32`. -/
theorem wordAt4_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 := by
  rw [← h.2]
  exact (wordOf_lt_pow _ _ _).trans_eq (by norm_num)

end

/-- A contract keeps its precondition's direction flag on a host whose steps keep it. -/
theorem spec_dfm [Host] (hdk : DfKept) {l : Int64} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (h : Spec l Pc Qc) :
    Spec l Pc (fun m m' ↦ Qc m m' ∧ m'.df = m.df) := fun m hm ↦
  (Eventually.dfKept hdk (h m hm)).mono fun _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- **A template with output `j`'s region and no window**: its alias (output `j`, ghost `45`, at
the frame's word `176`) and its bounds (the spills' and the constants' alignment, `spill_ok`). -/
theorem out_tmpl (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {B : Cut2} {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hB : B = Serial.sc i regs hw [outR] [outAl] [] [] [] ret) {d : MachineData}
    (h176 : WordAt d.dmem (c.R + 176#64) 8 (g 45).toNat) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt c.k g d) =
      (B.envAt c.k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt c.k g d)).toNat < q.2 := by
  subst hB
  have hR := hg.regions i regs hw [outR] [outAl] [] [] [] ret [] [] []
  have hb0 : ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).envAt c.k g d).base 0 =
      c.R - 8#64 :=
    Env.base_eq (n := 2456) (show
      ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).regions g)[0]? = _ by
      rw [hR]; rfl)
  have hb13 : ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).envAt c.k g d).base 13 = g 45 :=
    Env.base_eq (n := 584) (show
      ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).regions g)[13]? = _ by
      rw [hR]; rfl)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain rfl : q = outAl := List.mem_singleton.mp hq
    show ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).envAt c.k g d).load 0 (176 + 8) 8 =
      ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).envAt c.k g d).base 13 +
        BitVec.ofInt 64 0
    rw [frame_load hb0 h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · have hq' : q ∈ Serial.spillAligned ++ [] := hq
    rw [List.append_nil] at hq'
    have h0 : ∀ r, r < 13 → ((Serial.sc i regs hw [outR] [outAl] [] [] [] ret).envAt c.k g
        d).regions[r]? = (Top.baseRegions c)[r]? := fun r hr ↦
      hg.region_base (i := i) (regs := regs) (words := hw) (rs := [outR]) (al := [outAl])
        (ro := []) (born := []) (vregs := []) (ret := ret) (labs := []) (bnds := []) (dty := []) hr
    exact spill_ok hg hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
      ((h0 11 (by decide)).trans rfl) q hq'

/-- **A range of the call's own**: none (`N = 0`) or a live block: data memory, not wrapping, its
size a word, off the call's stack. -/
theorem Sofar.own_range {σ : RtState} {lv : List Region} {d : DataMem} (h : Sofar c σ lv tb d)
    {a : BitVec 64} {N : Nat} (hl : N = 0 ∨ (a, N) ∈ lv) :
    Mapped d a N ∧ NoWrap a N ∧ N < 2 ^ 64 ∧
      ∀ i < N, ¬ scratchRet c.m0 (c.S + segRunFrame) (a + BitVec.ofNat 64 i) := by
  rcases hl with rfl | hl
  · exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt a.isLt, Nat.two_pow_pos 64,
      fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · have hσ := h.live_of_lv hl
    obtain ⟨hm, hnw, -, hlt, -⟩ := h.apart.2.2 _ hσ
    exact ⟨hm, hnw, lt_of_lt_of_le hlt (by norm_num), fun i hi ↦
      (h.live_safe hσ (inRange_off0 hi)).2⟩

/-! ## The facts past `cCmp` -/

/-- **At the cuts past `cCmp`**: `b = bounds[j + 1]` (ghost `50`); the direction flag clear;
`HeadB` with `end`'s block `ab` filled (`AEnd`) and `start_of(r)`'s `bb` (`B`, ghost `73`, `8 len`
bytes, `len` ghost `52`; none with no streams); the workers' lines off the blocks; the blocks'
bytes off the environments and the kit; output `j` (ghost `45`) at the frame's word `176`. -/
@[expose] def BlkP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ m.df = false ∧
    ∃ (σ' : RtState) (ab bb : List Region),
      (g 52 = 0#64 ∧ bb = [] ∨ g 52 ≠ 0#64 ∧ g 73 ≠ 0 ∧ bb = [(g 73, 8 * (g 52).toNat)]) ∧
      HeadB c s t yp p n j es' bl own (ab ++ bb) σ' tb m.dmem ∧
      AEnd c p (bnd n c.threads j) ab m.dmem ∧ LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
      (∀ b ∈ ab ++ bb, ∀ q, InRange b.1 b.2 q → XbOff c tb q) ∧
      WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat

/-- **At `cFailB`** (`4332`, `Merge.FailB`): `BlkP`, segment `j` not stopping where `b` starts. -/
@[expose] def FailBP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  BlkP c s t yp p n j es' bl own tb lines g m ∧ ¬ StartOk c p n j yp

/-- **At `cBcmp`** (`2456`): `BlkP`; EAX, `bcmp`'s result, zero exactly when segment `j` stops where
`b` starts; `end`'s `fp` and `next_free` in the frame (`EndW`). -/
@[expose] def BcmpP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  BlkP c s t yp p n j es' bl own tb lines g m ∧
    ((reg m .rax).setWidth 32 = 0 ↔ StartOk c p n j yp) ∧ EndW c p (bnd n c.threads j) m.dmem

theorem CmpBP.blk [ObPin] {g : Nat → BitVec 64} {m : MachineData}
    (h : CmpBP c s t yp p n j es' bl own tb lines g m) :
    BlkP c s t yp p n j es' bl own tb lines g m := by
  obtain ⟨h50, hdf, σ', ab, bb, hbb, hH, hAE, hlo, hoff, -, h176, -⟩ := h
  exact ⟨h50, hdf, σ', ab, bb, hbb, hH, hAE, hlo, hoff, h176⟩

/-- **`BlkP` across writes on the call's stack** (`W`) off the frame but its words `684`, `936` and
`944` (`hfr`), the runtime unchanged (`HeadB.keepFr`). -/
theorem BlkP.keep [ObPin] (hL : Layout c) {g : Nat → BitVec 64} {m m' : MachineData}
    (h : BlkP c s t yp p n j es' bl own tb lines g m) (hdf : m'.df = false)
    (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop} (hso : SameOutside m.dmem m'.dmem W)
    (hW : ∀ q, W q → scratch c.m0 (c.S + segRunFrame) q)
    (hfr : ∀ t, t < 2448 → (t < 684 ∨ 688 ≤ t) → (t < 936 ∨ 952 ≤ t) →
      m'.dmem.get? (c.R + BitVec.ofNat 64 t) = m.dmem.get? (c.R + BitVec.ofNat 64 t)) :
    BlkP c s t yp p n j es' bl own tb lines g m' := by
  obtain ⟨h50, -, σ', ab, bb, hbb, hH, hAE, hlo, hoff, h176⟩ := h
  have hso0 := hH.sofar
  refine ⟨h50, hdf, σ', ab, bb, hbb, hH.keepFr hL hk hso hW fun u hu h1 h2 _ _ ↦ hfr u hu h1 h2,
    hAE.agree (fun i hi ↦ ?_) (fun x ⟨r, hr, hin⟩ ↦ ?_), hlo, hoff,
    WordAt.of_agree h176 fun i hi ↦ ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega) (by omega)
  · exact hso x fun hw ↦ (hso0.live_safe (hso0.live_of_lv
      (List.mem_append_left _ (List.mem_append_left _ hr))) hin).2 (scratchRet_of_scratch (hW x hw))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega) (by omega)

/-- **`EndW` at a leaf** of a template `A` (the frame its region `0`) that writes neither word. -/
theorem EndW.leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {b : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) (h : EndW c p b st.data.dmem)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hav1 : avoid A.toCut 0 692 696 lim = true)
    (hav2 : avoid A.toCut 0 952 956 lim = true) : EndW c p b st'.data.dmem :=
  h.agree fun u hu ↦ hm.sameOutside_within hA.wf hw _ (by
    rw [← frame_add c u]
    rcases hu with hu | hu
    · exact not_inLim hA.wf h0 (by decide) hav1 (by omega) (by omega)
    · exact not_inLim hA.wf h0 (by decide) hav2 (by omega) (by omega))

/-- **`BlkP` at a leaf** of a template `A` (the frame its region `0`) whose writes `lim` are the
frame's, below its last word and off all but the words `684`, `936` and `944`. -/
theorem BlkP.leaf [ObPin] (hL : Layout c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h : BlkP c s t yp p n j es' bl own tb lines g st.data)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2448)
    (hav1 : avoid A.toCut 0 8 692 lim = true) (hav2 : avoid A.toCut 0 696 944 lim = true)
    (hav3 : avoid A.toCut 0 960 2456 lim = true) :
    BlkP c s t yp p n j es' bl own tb lines g st'.data := by
  have hsoL := hm.sameOutside_within hA.wf hw
  obtain ⟨-, hdf, _, _, _, -, hH, -⟩ := id h
  refine h.keep hL (hm.df.trans hdf) (hm.kept_ro hA.wf) hsoL
    (fun q hq ↦ frameLim_scratch hH.sofar
      (show (A.envAt c.k g st.data).regions[0]? = _ from h0) hlim hq) fun u hu h1 h2 ↦ hsoL _ ?_
  rw [← frame_add c u]
  by_cases a1 : u < 684
  · exact not_inLim hA.wf h0 (by decide) hav1 (by omega) (by omega)
  · by_cases a2 : u < 936
    · exact not_inLim hA.wf h0 (by decide) hav2 (by omega) (by omega)
    · exact not_inLim hA.wf h0 (by decide) hav3 (by omega) (by omega)

/-! ## The checks of `wCmp` -/

/-- **What `wCmp`'s checks decide**, from `cCmp` (`CmpBP`, ghosts `g`): output `j`'s frame word
(ghost `53`'s low half), its `next_free` `v` (which the frame's word `88` holds, `NF88`), its
streams' pointer and count (ghosts `51`, `52`), and each of the three tests of the walk `false`
exactly when that part of the run's start is `start(b)`'s. -/
theorem cmp_facts [ObPin] {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
      g st c.rel) :
    ∃ v, WordAt st.data.dmem (g 45 + 276#64) 4 ((g 53).toNat % 2 ^ 32) ∧
      WordAt st.data.dmem (g 45 + 280#64) 4 v ∧
      WordAt st.data.dmem (g 45 + 8#64) 8 (g 51).toNat ∧
      WordAt st.data.dmem (g 45 + 16#64) 8 (g 52).toNat ∧
      (∀ b : Bool, (SBool.not (.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 53))
          (.bin .add .W32 (.load 0 904 4) (.bin .mul .W32 (.load 0 708 4) b2)))).eval
          (cCmp.envAt c.k g st.data) = b →
        ((g 53).toNat % 2 ^ 32 = (p.start (bnd n c.threads j)).fp ↔ b = false)) ∧
      (∀ b : Bool, (SBool.not (.cmp .eq .W32 (.load 0 96 4)
          (.bin .add .W32 (.load 0 704 4) (.bin .mul .W32 b2 (.load 0 700 4))))).eval
          (cCmp.envAt c.k g st.data) = b →
        (v = (p.start (bnd n c.threads j)).nextFree ↔ b = false)) ∧
      ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.var 52) (.load 0 232 8))).eval
          (cCmp.envAt c.k g st.data) = b →
        ((g 52).toNat = min p.at2.cursors.length p.dcur.length ↔ b = false) := by
  obtain ⟨h50, -, _, _, _, -, hH, -, -, -, hNF, h176, -⟩ := id hA.p
  have hR0 : cCmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) hw [outR] [outAl] [] [] []
      2456 [] [] []
  have hb0 : (cCmp.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb13 : (cCmp.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cCmp.regions g)[13]? = _ by rw [hR0]; rfl)
  obtain ⟨_, gs, _, gj, ob, _, -, hlen, hgj, -, -, -, hoth, -, -, -, -, -, -, h176'⟩ := hH.model
  have hjL : j < segmentCount n c.threads := hlen ▸ (List.getElem?_eq_some_iff.mp hgj).1
  have e45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have ho := hoth j gj hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, -⟩, -⟩ := ho
  have h280 : WordAt st.data.dmem (g 45 + 280#64) 4 gj.1.nextFree := by
    rw [e45]
    exact hO.run.nextFree
  -- the template's words of output `j`
  have h8 : WordAt st.data.dmem (g 45 + 8#64) 8 (g 51).toNat := wordAt_full8 fun i hi ↦ by
    have k : st.data.dmem.get? ((cCmp.envAt c.k g st.data).base 13 + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (g 51) i) := sc_known hA (w := ⟨13, 8, 8, .var 51⟩) (by decide) (j := i) hi
    rwa [hb13, BitVec.ofNat_add, ← BitVec.add_assoc] at k
  have h16 : WordAt st.data.dmem (g 45 + 16#64) 8 (g 52).toNat := wordAt_full8 fun i hi ↦ by
    have k : st.data.dmem.get? ((cCmp.envAt c.k g st.data).base 13 + BitVec.ofNat 64 (16 + i)) =
        some (Sym.byteOf (g 52) i) :=
      sc_known hA (w := ⟨13, 16, 8, .var 52⟩) (by decide) (j := i) hi
    rwa [hb13, BitVec.ofNat_add, ← BitVec.add_assoc] at k
  have h276 : WordAt st.data.dmem (g 45 + 276#64) 4 ((g 53).toNat % 2 ^ 32) :=
    wordAt_low4 fun i hi ↦ by
      have k : st.data.dmem.get? ((cCmp.envAt c.k g st.data).base 13 +
          BitVec.ofNat 64 (276 + i)) = some (Sym.byteOf (g 53) i) :=
        sc_known hA (w := ⟨13, 276, 4, .var 53⟩) (by decide) (j := i) hi
      rwa [hb13, BitVec.ofNat_add, ← BitVec.add_assoc] at k
  -- the frame's words
  have h88 : WordAt st.data.dmem (c.R + BitVec.ofNat 64 88) 4 gj.1.nextFree :=
    wordAt_shift h280 fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hNF i hi
  obtain ⟨-, h224, -, -, -, h896, h696, h700, h692⟩ := hH.setup
  have l4 : ∀ {o w : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 4 w →
      (cCmp.envAt c.k g st.data).load 0 (o + 8) 4 = BitVec.ofNat 64 w := fun h ↦
    eval_load (by rw [hb0, frame_add]; exact h)
  have hfit := hH.fit.1 _ (bnd_mem hjL)
  have hfp : p.at2.fp + (bnd n c.threads j - 2) * p.stride < 2 ^ 32 := hfit.1
  have hnf : p.at2.nextFree + (bnd n c.threads j - 2) * p.dnf < 2 ^ 32 := hfit.2
  refine ⟨_, h276, h280, h8, h16, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have h := cond_ne32 hb
    rw [show ((Sym.un (.bytes 0 4) .W64 (.var 53)).eval (cCmp.envAt c.k g st.data)).toNat =
        (g 53).toNat % 2 ^ 32 from bytes4_toNat _,
      fp32_eval (E := cCmp.envAt c.k g st.data) (two_le_bnd hjL) h50 (l4 h896)
        (wordAt4_lt h896) (l4 h700) (wordAt4_lt h700),
      Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hfp] at h
    exact h
  · have h := cond_ne32 hb
    have l96 : ((Sym.load 0 96 4).eval (cCmp.envAt c.k g st.data)).toNat = gj.1.nextFree :=
      (congrArg BitVec.toNat (l4 h88)).trans (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (wordAt4_lt h88) pow32_lt_pow64)])
    rw [l96, nf32_eval (E := cCmp.envAt c.k g st.data) (two_le_bnd hjL) h50 (l4 h696)
        (wordAt4_lt h696) (l4 h692) (wordAt4_lt h692),
      Nat.mod_mod, Nat.mod_eq_of_lt (wordAt4_lt h88), Nat.mod_eq_of_lt hnf] at h
    exact h
  · have h := cond_ne64 hb
    rw [show (Sym.load 0 232 8).eval (cCmp.envAt c.k g st.data) =
      BitVec.ofNat 64 (min p.at2.cursors.length p.dcur.length) from
        frame_load hb0 (o := 224) h224] at h
    refine Iff.trans ⟨fun e ↦ ?_, fun e ↦ ?_⟩ h
    · show g 52 = _
      rw [← e, ofNat_toNat']
    · rw [show g 52 = _ from e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordAt8_lt h224)]

/-- **A leaf of `wCmp` at `cFailB`**: a part of the start differs (`StartIs … False`), so the
start check failed: `FailBP`. -/
theorem cmp_fail [ObPin] (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {st st' : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
      g st c.rel) {S : SState} (hm : Match (cCmp.envAt c.k g st.data) S st'.data)
    (hw : writesWithin S limC = true) (hok : edgeOk2 [] cCmp cFailB 14 S Serial.writable = true)
    (hpc : st'.pc = Host.addrOf (c.k + cFailB.i))
    (hS : StartIs c p (bnd n c.threads j) st.data.dmem False) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailB (FailBP c s t yp p n j es' bl own tb lines)
      g st' c.rel := by
  have hR0 : cCmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) Merge.hw [outR] [outAl] [] [] []
      2456 [] [] []
  have hB1 := hA.p.blk.leaf hL hA (show (cCmp.regions g)[0]? = _ by rw [hR0]; rfl) hm hw
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, -, _, _, _, -, hH, -⟩ := id hA.p
  have hno : ¬ StartOk c p n j yp := (hH.startOk_iff hS).mp
  obtain ⟨-, -, _, _, _, -, -, -, -, -, h176⟩ := id hB1
  have h := out_next (B := cFailB) hL hg hA hm rfl hpc (σ := [])
    (fun q hq ↦ absurd hq List.not_mem_nil) hok
    (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wCmp_cov.1
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)) h176
    (P' := FailBP c s t yp p n j es' bl own tb lines) ⟨hB1, hno⟩
  rw [gOf_nil] at h
  exact h

/-- **`wCmp`'s call leaf stores `end`'s `fp` and `next_free`** (`EndW`). -/
theorem cmp_endW [ObPin] {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {st st1 : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
      g st c.rel) (hm : Match (cCmp.envAt c.k g st.data) wCmp.S3 st1.data) :
    EndW c p (bnd n c.threads j) st1.data.dmem := by
  obtain ⟨h50, -, _, _, _, -, hH, -⟩ := id hA.p
  have hR0 : cCmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) hw [outR] [outAl] [] [] []
      2456 [] [] []
  have hreg0 : (cCmp.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR0]; rfl
  have hb0 : (cCmp.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  obtain ⟨_, gs, _, gj, _, _, -, hlen, hgj, -⟩ := hH.model
  have hjL : j < segmentCount n c.threads := hlen ▸ (List.getElem?_eq_some_iff.mp hgj).1
  obtain ⟨-, -, -, -, -, h896, h696, h700, h692⟩ := hH.setup
  have l4 : ∀ {o w : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 4 w →
      (cCmp.envAt c.k g st.data).load 0 (o + 8) 4 = BitVec.ofNat 64 w := fun h ↦
    eval_load (by rw [hb0, frame_add]; exact h)
  have hfit := hH.fit.1 _ (bnd_mem hjL)
  have hst : ∀ {o v : Nat} {x : Sym}, (∀ i < 4, findWrite 0 (o + 8 + i) wCmp.S3.mem = some (x, i)) →
      o + 12 ≤ 2456 → (x.eval (cCmp.envAt c.k g st.data)).toNat = v % 2 ^ 32 → v < 2 ^ 32 →
      WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) 4 v := fun {o v x} hf ho hx hv ↦ by
    rw [Nat.mod_eq_of_lt hv] at hx
    have h := HeapBase.wordAt4_of_byteOf (x := x.eval (cCmp.envAt c.k g st.data)) (by rw [hx]; exact hv)
      (hm.bytesAt_write (v := x) (show (cCmp.envAt c.k g st.data).regions[0]? = _ from hreg0)
        (o := o + 8) (n := 4) (by omega) hf)
    rw [show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o from frame_add c o, hx] at h
    exact h
  exact ⟨hst (o := 684) wCmp_endStores.1 (by decide)
      (fp32_eval (E := cCmp.envAt c.k g st.data) (two_le_bnd hjL) h50 (l4 h896) (wordAt4_lt h896)
        (l4 h700) (wordAt4_lt h700)) hfit.1,
    hst (o := 944) wCmp_endStores.2 (by decide)
      (nf32_eval (E := cCmp.envAt c.k g st.data) (two_le_bnd hjL) h50 (l4 h696) (wordAt4_lt h696)
        (l4 h692) (wordAt4_lt h692)) hfit.2⟩

/-- **`wCmp`'s call of `bcmp(B, A, 8 len)`** (`hcf`, `hcn`, `hcl`: the frame, `next_free` and the
counts agree), from `cCmp` (`CmpBP`): it returns to `cBcmp` with `BcmpP`. EAX is zero exactly when
`B`'s `8 len` bytes (the streams' cursors, `BFill`) and `A`'s (`start(b)`'s, `AEnd`) are equal
(`startIs_bytes`); `bcmp` writes only its scratch stack, off the frame and the blocks. -/
theorem cmp_call [ObPin] (hL : Layout c) (hbc : BcmpSpecDf (c.S + WalkMem.walkFrame))
    {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {st st1 : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
      g st c.rel) (hm : Match (cCmp.envAt c.k g st.data) wCmp.S3 st1.data)
    (hpc : Stop.Ok (cCmp.envAt c.k g st.data) c.k st1 (.call "bcmp" 2456))
    (hcf : WordAt st.data.dmem (g 45 + 276#64) 4 (p.start (bnd n c.threads j)).fp)
    (hcn : WordAt st.data.dmem (g 45 + 280#64) 4 (p.start (bnd n c.threads j)).nextFree)
    (h8 : WordAt st.data.dmem (g 45 + 8#64) 8 (g 51).toNat)
    (h16 : WordAt st.data.dmem (g 45 + 16#64) 8 (g 52).toNat)
    (hcl : (g 52).toNat = min p.at2.cursors.length p.dcur.length) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cBcmp
      (BcmpP c s t yp p n j es' bl own tb lines) g st2 c.rel) st1 := by
  obtain ⟨hrspS, hrdiS, hrsiS, hrdxS⟩ := wCmp_callRegs
  obtain ⟨-, hdf, σ, ab, bb, hbb, hH, hAE, -, -, -, h176, hBF⟩ := id hA.p
  have hso := hH.sofar
  have hR0 : cCmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) hw [outR] [outAl] [] [] []
      2456 [] [] []
  have hreg0 : (cCmp.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR0]; rfl
  have hb0 : (cCmp.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hB1 := hA.p.blk.leaf hL hA hreg0 hm wCmp_within.2.2.2 (by decide) (by decide) (by decide)
    (by decide)
  have hEW1 := cmp_endW hg hA hm
  -- `A` and `B`: none or live blocks of `8 len` bytes
  obtain ⟨a, h128, -, ha1, haf⟩ := id hAE
  rw [← hcl] at ha1 haf
  have rB := Sofar.own_range hso (a := g 73) (N := 8 * (g 52).toNat) (by
    rcases hbb with ⟨h0, -⟩ | ⟨-, -, rfl⟩
    · exact .inl (by rw [h0]; rfl)
    · exact .inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
  have rA := Sofar.own_range hso (a := a) (N := 8 * (g 52).toNat) (by
    rcases Nat.eq_zero_or_pos (g 52).toNat with h0 | h0
    · exact .inl (by rw [h0])
    · refine .inr (List.mem_append_left _ (List.mem_append_left _ ?_))
      rw [ha1 h0]
      exact List.mem_singleton_self _)
  -- the start check as `bcmp` decides it
  have hS := startIs_bytes h176 hcf hcn h8 h16 (hcl.trans (start_len p _).symm) hBF haf
  -- RSP, RDI, RSI, RDX at the call
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show (cCmp.envAt c.k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = g 73 := hm.regs .rdi _ hrdiS
  have hrsi1 : reg st1.data .rsi = a := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsiS]
    show (cCmp.envAt c.k g st.data).load 0 (128 + 8) 8 = _
    rw [frame_load hb0 h128, ofNat_toNat']
  have hrdx1 : (reg st1.data .rdx).toNat = 8 * (g 52).toNat := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdxS]
    show (BinOp.apply .mul .W64 (g 52) (BitVec.ofNat 64 8)).toNat = _
    rw [mul8_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rB.2.2.1]
  -- the leaf wrote only the call's stack
  have hsoL := hm.sameOutside_within hA.wf wCmp_within.2.2.2
  have hWs : ∀ q, InLim (cCmp.envAt c.k g st.data) limC q → scratch c.m0 (c.S + segRunFrame) q :=
    fun q hq ↦ frameLim_scratch hso (show (cCmp.envAt c.k g st.data).regions[0]? = _ from hreg0)
      (by decide) hq
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hso.write (fun x hx ↦ .inl (hWs x hx)) hsoL hk1
  have hbytes : ∀ {x : BitVec 64}, (∀ i < 8 * (g 52).toNat,
        ¬ scratchRet c.m0 (c.S + segRunFrame) (x + BitVec.ofNat 64 i)) →
      NativeRustcX64.bytesOf st1.data.dmem x (8 * (g 52).toNat) =
        NativeRustcX64.bytesOf st.data.dmem x (8 * (g 52).toNat) := fun hx ↦
    bytesOf_agree fun i hi ↦ hsoL _ fun h ↦ hx i hi (scratchRet_of_scratch (hWs _ h))
  have hPc : BcmpPre (c.S + WalkMem.walkFrame) st1.data := by
    refine ⟨(hso1.rtPre_callee hrsp1).1, ?_, ?_, ?_, ?_⟩
    · rw [hrdi1, hrdx1]
      exact fun i hi ↦ hk1 _ (rB.1 i hi)
    · rw [hrsi1, hrdx1]
      exact fun i hi ↦ hk1 _ (rA.1 i hi)
    · rw [hrdi1, hrdx1]
      exact rB.2.1
    · rw [hrsi1, hrdx1]
      exact rA.2.1
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  refine (At2.call (B := cBcmp) (P' := BcmpP c s t yp p n j es' bl own tb lines) (H' := NoH) hA hm
    hpc hbc.keeps ⟨hPc, hso1.callRule hL hrsp1 (hm.df.trans hdf)⟩ rfl (σ := []) (res := []) (resM := []) (p := 14)
    (lim := Serial.writable) (clim := []) (cp := [])
    (Rc := scratch st1.data (c.S + WalkMem.walkFrame)) wCmp_edges.2.2.2
    fun st2 ⟨⟨hiff, hso2, hsv⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ by
      rw [gC_nil] at h
      exact h
  rw [gC_nil]
  -- the frame is above the callee's stack
  have hfr2 : ∀ u, u < 2448 → st2.data.dmem.get? (c.R + BitVec.ofNat 64 u) =
      st1.data.dmem.get? (c.R + BitVec.ofNat 64 u) := fun u hu ↦ hso2 _ fun h ↦
    hso1.out_of_calleeScratch hL hrsp1 h ⟨_, List.mem_cons_self, hso1.frame_hi (inRange_off0 hu)⟩
  have hB2 : BlkP c s t yp p n j es' bl own tb lines g st2.data :=
    hB1.keep hL (hdf2.trans (hm.df.trans hdf)) hsv.2 hso2 (fun q hq ↦ scratch_callee hrsp1 hq)
      fun u hu _ _ ↦ hfr2 u hu
  obtain ⟨-, -, _, _, _, -, -, -, -, -, h176'⟩ := id hB2
  have htm := out_tmpl hL hg (B := cBcmp) rfl h176'
  refine ⟨⟨hso2.mono fun a h ↦ .inr (.inl h),
      fun a h ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 h), fun r b N hr i hi h ↦ ?_,
      Kept.toRel hsv.2, hsv.1⟩,
    (fun q hq ↦ by cases hq), fresh2_none (by decide), htm.1, htm.2, fun a h ↦ ?_, hB2, ?_,
    hEW1.agree fun u _ ↦ hfr2 u (by omega)⟩
  · -- the template's regions are off the callee's stack
    by_cases hwi : r ∈ wIdx
    · have hb : (Top.baseRegions c)[r]? = some (b, N) :=
        (hg.region_base (i := 2437) (regs := (.r12, bS) :: startRegs.filter (·.1 != .rbx))
          (words := hw) (rs := [outR]) (al := [outAl]) (ro := []) (born := []) (vregs := [])
          (ret := 2456) (labs := []) (bnds := []) (dty := []) (wIdx_lt r hwi)).symm.trans hr
      exact not_out_of_wIdx hwi hb hi (hso1.out_of_calleeScratch hL hrsp1 h)
    · exact (cSteps_ro hL hso hH.env.1 hg (hH.out_live h176) r b N
        (by rw [hRS, ← hR0]; exact hr) hwi i hi).2 (scratchRet_of_scratch (scratch_callee hrsp1 h))
  · -- the frame
    rw [List.append_nil] at h
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wCmp_covB
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  · -- EAX
    have e : (reg st2.data .rax).setWidth 32 = 0 ↔
        NativeRustcX64.bytesOf st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat =
          NativeRustcX64.bytesOf st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat := hiff
    rw [hrdi1, hrsi1, hrdx1, hbytes rB.2.2.2, hbytes rA.2.2.2] at e
    exact e.trans (hH.startOk_iff hS).symm

/-- **`wCmp` from `cCmp`** (`CmpBP`): a differing frame, `next_free` or count reaches `cFailB` with
`FailBP` (`kF`); otherwise `bcmp` returns to `cBcmp` with `BcmpP` (`kB`). -/
theorem cmp_walk [ObPin] (hp : Placed code c.k) (hL : Layout c)
    (hbc : BcmpSpecDf (c.S + WalkMem.walkFrame)) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
      g st c.rel) {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailB
      (FailBP c s t yp p n j es' bl own tb lines) g st' c.rel → Eventually (step1 Host.exe) R st')
    (kB : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cBcmp
      (BcmpP c s t yp p n j es' bl own tb lines) g st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨v, h276, h280, h8, h16, cF, cN, cL⟩ := cmp_facts hg hA
  obtain ⟨-, -, _, _, _, -, -, -, -, -, -, h176, -⟩ := id hA.p
  refine At2.walk hp hA wCmp ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the frames differ
    exact kF st' (cmp_fail hL hg hA hm wCmp_within.1 wCmp_edges.1 hpc
      (startIs_fp h176 h276 fun e ↦ absurd ((cF _ hc.1).mp e) (by decide)))
  · -- the `next_free`s differ
    exact kF st' (cmp_fail hL hg hA hm wCmp_within.2.1 wCmp_edges.2.1 hpc
      (startIs_nf h176 h280 fun e ↦ absurd ((cN _ hc.1).mp e) (by decide)))
  · -- the counts differ
    exact kF st' (cmp_fail hL hg hA hm wCmp_within.2.2.1 wCmp_edges.2.2.1 hpc
      (startIs_len h176 h16 fun e ↦ absurd ((cL _ hc.1).mp e) (by decide)))
  · -- `bcmp(B, A, 8 len)`
    refine (cmp_call hL hbc hg hA hm hpc ?_ ?_ h8 h16 ((cL _ hc.1).mpr rfl)).bind kB
    · rw [← (cF _ hc.2.2.1).mpr rfl]
      exact h276
    · rw [← (cN _ hc.2.1).mpr rfl]
      exact h280

/-! ## `cFailB` -/

/-- **At `cFailB` the merge of `j` failed** (`FailB`): as `failAP_failA`, output `j` the model's
segment `j`, its start not `start(b)`'s (`FailBP`), so the merge is `none`; `start_of(r)`'s block at
R12 (ghost `73`), its count in R14 (ghost `52`). -/
theorem failBP_failB [ObPin] (hL : Layout c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailB
      (FailBP c s t yp p n j es' bl own tb lines) g st c.rel) :
    ∃ (σ : RtState) (ab bb : List Region), FailB c s t yp p n j es' bl own ab bb σ tb st := by
  obtain ⟨⟨-, hdf, σ, ab, bb, hbb, hB, hAE, -, hoff, -⟩, hno⟩ := hA.p
  have hr12 : reg st.data .r12 = g 73 := hA.m.regs .r12 (.var 73) rfl
  have hr14 : reg st.data .r14 = g 52 := hA.m.regs .r14 (.var 52) rfl
  obtain ⟨s', gs, w, gj, ob, obl, hrs, hlen, hgj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
    h16, h240, h176⟩ := hB.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have ho := hoth j gj hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, hx1, hx2, hx3⟩, hHp, hF⟩ := ho
  -- segment `j`'s start is not `start(b)`'s, the segments' runs unique
  have hne : ProverAsm.Model.Segments.runStart gj.1 ≠ p.start (bnd n c.threads j) := fun e ↦
    hno fun s2 gs2 g2 hrs2 hg2 ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
      obtain rfl := Option.some.inj (hgj.symm.trans hg2)
      exact e
  obtain ⟨hc, hd, ha, p1, p2, p3, p4, p5, p6, p7, -⟩ := hB.pred
  refine ⟨σ, ab, bb, ⟨⟨base_of_at2 hA rfl hL hdf
        (Sofar.congr hB.sofar fun b ↦ by simp only [List.mem_append]; tauto),
      hB.pass, hB.site.sub (fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto), hB.slots, hB.env, hB.fit, ⟨hc, hd, ha, p1, p2, p3, p4, p5, p6, p7⟩, hB.setup,
      hB.bounds, hB.ownLive, hB.disj, hB.objs⟩, hB.passE,
    fun b hb q hq ↦ (hoff b hb q hq).2.2, hAE, s', gs, w, gj, gj, ob, obl,
    ⟨hrs, hlen, hgj, hmg, mergeMems_getD j gs 0 s' w s'.1 (Nat.le_of_lt hj) hmg, hfits,
      fun i g' _ hg' ↦ hoth i g' hg', ⟨⟨x, hO, hx1, hx2, hx3 (Nat.le_refl j)⟩, hHp, hF⟩,
      ⟨hob, hobl⟩, ⟨h24, h104, h16, h240, h176⟩⟩,
    segMerge_eq_none fun hk ↦ hk.1 (.inr (.inl hne)), (w.1, _), hobj⟩, ?_⟩
  rw [hr12, hr14]
  rcases hbb with ⟨h0, rfl⟩ | ⟨h0, -, rfl⟩
  · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h0 h⟩
  · exact ⟨fun h ↦ absurd h h0, fun _ ↦ rfl⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
