module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverAsm.Runtime.X64.AllocStop

/-!
# `merge`'s head in `segments::run` (x86-64): from `cSteps` to `cFailA`, `cCmp` and `cAllocB`

`wSteps` (`steps_step`) from `cSteps` (`StepsP`) writes `run.steps + r.steps` at the `Run`'s word
`264` (`wSteps_store`: the steps' sum `stepsSum`) and the call's stack (`limS`); its leaf is a
`HeadB` (`steps_leaf`, `HeadA.setSteps`: the sum is the model's, `steps_sum`). Its three leaves
(`steps_walk`):

- `4339` (`cFailA`): the sum past `MAX_STEPS`, `FailAP` (the merge of `j` fails:
  `HeadB.merge_none`);
- `2437` (`cCmp`): no streams (`len = 0`), `CmpP`;
- the call of `__rust_alloc(8 len, 8)` returning to `cAllocB` (`steps_allocB`): `HeadBP`, the
  block `B` (none if the result is null) beside `A` (`HeadB.of_step`).

The direction flag stays clear: a field of `StepsP`, `StepsB` and `HeadBP`, carried by the leaves
(`Match.df`) and `__rust_alloc` (`RustAllocSpec`'s postcondition, `steps_allocB`).

The leaves at `cCmp` and the call copy output `j`'s `next_free` into the frame's word `88`
(`NF88`, `nf88_leaf`), which `wCmp` compares; `CmpP` and `HeadBP` carry it. Past the check the
merge of `j` keeps the steps within `MAX_STEPS` (`StepsOk`, a fact of the model alone:
`HeadB.stepsOk`), which `wBcmp`'s exits into the seeds' check need.

`8 len` below `2 ^ 64` (`steps_len`): output `j`'s streams' `Vec` block among its blocks.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState maxSteps)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Trace (eval_load ofNat_toNat' add_apply)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-! ## The facts at the leaves -/

/-- **Past `run.steps += r.steps`** (`wSteps`'s leaves): `b = bounds[j + 1]` (ghost `50`); the
direction flag clear; `HeadB` with `end`'s block `ab` filled (`AEnd`); the workers' lines off the
blocks; `ab`'s bytes read by neither environment nor the kit. -/
@[expose] def StepsB [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ m.df = false ∧
    ∃ (σ' : RtState) (ab : List Region),
    HeadB c s t yp p n j es' bl own ab σ' tb m.dmem ∧ AEnd c p (bnd n c.threads j) ab m.dmem ∧
    LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
    ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → XbOff c tb q

/-- **At `cFailA`** (`4339`, `Merge.FailA`): `StepsB` with the `Run`'s steps word past
`MAX_STEPS`, so the model's merge of `j` fails (`HeadB.merge_none`). -/
@[expose] def FailAP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  StepsB c s t yp p n j es' bl own tb lines g m ∧
    ∃ v, WordAt m.dmem (c.ra + 264#64) 8 v ∧ maxSteps < v

/-- **The frame's word `88` holds output `j`'s `next_free`** (output `j` at `o`, its word `280`),
byte by byte: `wSteps` copies it there (`wSteps_store88`) for `wCmp`'s check. -/
@[expose] def NF88 (c : Ctx) (o : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < 4, d.get? (c.R + BitVec.ofNat 64 (88 + i)) = d.get? (o + BitVec.ofNat 64 (280 + i))

/-- **At `cCmp`** (`2437`) with no streams: `StepsB`, `len` (ghost `52`) zero, `next_free` at the
frame's word `88` (`NF88`, output `j` the ghost `45`). -/
@[expose] def CmpP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  StepsB c s t yp p n j es' bl own tb lines g m ∧ g 52 = 0#64 ∧ NF88 c (g 45) m.dmem

/-- **At `cAllocB`** (`2339`): `b = bounds[j + 1]`; `len` (ghost `52`) not zero; the direction
flag clear; `next_free` at the frame's word `88` (`NF88`); `HeadB` with `end`'s block `ab` filled
(`AEnd`) and `start_of(r)`'s block `bb` the result's (RAX's) `8 len` bytes, none if it is `0`; the
workers' lines off `ab` and the function's blocks; `ab`'s and `bb`'s bytes read by neither
environment nor the kit. -/
@[expose] def HeadBP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ g 52 ≠ 0#64 ∧ m.df = false ∧ NF88 c (g 45) m.dmem ∧
    ∃ (σ' : RtState) (ab bb : List Region), (reg m .rax = 0 ∧ bb = [] ∧ Host.refuses ∨
      reg m .rax ≠ 0 ∧ bb = [(reg m .rax, 8 * (g 52).toNat)]) ∧
    HeadB c s t yp p n j es' bl own (ab ++ bb) σ' tb m.dmem ∧
    AEnd c p (bnd n c.threads j) ab m.dmem ∧ LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
    ∀ b ∈ ab ++ bb, ∀ q, InRange b.1 b.2 q → XbOff c tb q

/-- **The merge of `j` keeps the steps within `MAX_STEPS`**: with the segments run (`gs`, the
shared state `s'`) and the first `j` merged into `w`, `w`'s steps and segment `j`'s (`g`) are at
most `maxSteps`. The model's fact alone (`HeadOk`'s first half), so no write touches it. -/
@[expose] def StepsOk (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow) : Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w →
    w.2.1.steps + g.1.steps ≤ maxSteps

/-- **`StepsOk` from `HeadB`** with the `Run`'s steps word `v` at most `maxSteps`: that word is
`HeadB.model`'s sum, and the segments' runs are unique (`RunSegs.det`). -/
theorem HeadB.stepsOk [ObPin] {xb : List Region} {σ : RtState} {d : DataMem}
    (hB : HeadB c s t yp p n j es' bl own xb σ tb d) {v : Nat}
    (hv : WordAt d (c.ra + 264#64) 8 v) (hle : v ≤ maxSteps) : StepsOk c p n j yp := by
  obtain ⟨s', gs, w, g, -, -, hrs, -, hg, hmg, -, hobj, -⟩ := hB.model
  -- `_`, not `-`, for the witnesses: clearing one clears the `RunAt` that depends on it
  obtain ⟨_, _, _, _, _, _, _, -, hR, -⟩ := hobj
  have e : w.2.1.steps + g.1.steps = v := hR.steps.2.symm.trans hv.2
  intro s2 gs2 w2 g2 hrs2 hg2 hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  obtain rfl := Option.some.inj (hmg.symm.trans hm2)
  rw [e]
  exact hle

/-! ## `wSteps`'s leaves -/

omit [Host] in
/-- A word from `a + 264` to `a + 271` (the `Run` at `a` not wrapping) is its steps word. -/
theorem inRange_steps {a q : BitVec 64} (hnw : a.toNat + 288 ≤ 2 ^ 64)
    (h1 : a.toNat + 264 ≤ q.toNat) (h2 : q.toNat < a.toNat + 272) :
    InRange (a + 264#64) 8 q := by
  have e1 : (a + 264#64).toNat = a.toNat + 264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 264 < 2 ^ 64 by norm_num)]
    generalize (2 : Nat) ^ 64 = N at hnw ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have hnw' : (a + 264#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [e1]
    generalize (2 : Nat) ^ 64 = N at hnw ⊢
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e1]
  exact ⟨h1, by omega⟩

/-- **`cSteps`'s regions but the writable ones** are neither the runtime's nor on the call's
stack, output `j`'s window (ghost `45`) in live blocks. As `cHead_ro`. -/
theorem cSteps_ro (hL : Layout c) {σ : RtState} {lv : List Region} {d : DataMem}
    (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g)
    (hw45 : ∀ i < 584, ∃ x ∈ σ.live, InRange x.1 x.2 (g 45 + BitVec.ofNat 64 i)) :
    ∀ r b n, (cSteps.regions g)[r]? = some (b, n) → r ∉ wIdx → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := by
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  intro r b n hr hw i hi
  rw [hRS] at hr
  have hlt : r < 14 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [Top.baseRegions] using this
  have hgot : ∀ l ∈ runtimeSyms, (b, n) = (gotAddr l, 8) →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := fun l hl he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(h.got.1 l hl).2.2 i hi, h.rtPre.2.2.2.2.2 l hl i hi⟩
  have hro : ∀ q ∈ ProverX64V3Clmul.Execute.ExecOnce.runRoData, (b, n) = (addrOf q.1, 16) →
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := fun q hq he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨-, -, hs, ho⟩ := (henv.runRo q hq).1
    exact ⟨ho i hi, hs i hi⟩
  have e : ∀ x, (Top.baseRegions c ++ [(g 45, 584)])[r]? = some x → x = (b, n) :=
    fun x hx ↦ Option.some.inj (hx.symm.trans hr)
  interval_cases r
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · -- the plan's header
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    refine ⟨entry0_not_own hL h ⟨_, List.mem_cons_self, inRange_of_lt (by norm_num) hi⟩, ?_⟩
    by_cases h8 : i < 8
    · exact hL.planHeadOff i h8
    · obtain ⟨ph, hsh, -⟩ := henv.shared
      have hrd := (c.K.shared_hdr _ _ _ _ _ hsh).2 (i - 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at hrd
      exact (henv.readsOk _ hrd).2.2.1
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact hgot "malloc" (by decide) (e _ rfl).symm
  · exact hgot "free" (by decide) (e _ rfl).symm
  · exact hgot "calloc" (by decide) (e _ rfl).symm
  · exact hgot "bcmp" (by decide) (e _ rfl).symm
  · exact hro _ List.mem_cons_self (e _ rfl).symm
  · exact hro _ (List.mem_cons_of_mem _ List.mem_cons_self) (e _ rfl).symm
  · -- `TOPOLOGY`
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    obtain ⟨h1, h2, -⟩ := h.reads _ (c.E.topoReads σ (c.virt d) c.threads h.pool i hi)
    exact ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e _ rfl).symm
    obtain ⟨x, hx, hin⟩ := hw45 i hi
    exact live_off h hx hin

/-- **A leaf of `wSteps`** from `cSteps` (ghosts `g`, `BaseG`; `HeadA` with `end`'s block `ab`,
filled: `AEnd`) that stores the steps' sum at the `Run`'s word `264` (`hst`) and writes only
`limS` (`hsoL`): `HeadB` and `AEnd` at its memory, the runtime and `ab` the same, the `Run`'s
steps word the sum's value (`HeadA.setSteps`; the sum is the `Run`'s word plus output `j`'s,
ghost `45` at the frame's word `176`, `hv`). -/
theorem steps_leaf [ObPin] (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P g st c.rel) {σ : RtState}
    {ab : List Region} (hH : HeadA c s t yp p n j es' bl own ab σ tb st.data.dmem)
    (hAE : AEnd c p (bnd n c.threads j) ab st.data.dmem)
    {S : SState} (hst : loadSym S.mem 4 264 8 = mkBytes stepsSum 0 8) {st' : MachineState}
    (hm : Match (cSteps.envAt c.k g st.data) S st'.data)
    (hsoL : SameOutside st.data.dmem st'.data.dmem (InLim (cSteps.envAt c.k g st.data) limS)) :
    HeadB c s t yp p n j es' bl own ab σ tb st'.data.dmem ∧
      AEnd c p (bnd n c.threads j) ab st'.data.dmem ∧
      WordAt st'.data.dmem (c.ra + 264#64) 8 (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat := by
  set E := cSteps.envAt c.k g st.data
  have hso := hH.sofar
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have hreg0 : (cSteps.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRS]; rfl
  have hreg4 : (cSteps.regions g)[4]? = some (c.ra, 288) := by rw [hRS]; rfl
  have hreg13 : (cSteps.regions g)[13]? = some (g 45, 584) := by rw [hRS]; rfl
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb4 : E.base 4 = c.ra := Env.base_eq (n := 288) hreg4
  have hb13 : E.base 13 = g 45 := Env.base_eq (n := 584) hreg13
  -- the new word: the sum's bytes
  obtain ⟨hl, -⟩ := hm.loadSym_ro hA.wf (show E.regions[4]? = _ from hreg4) (o := 264) (n := 8)
    (by omega) (by omega)
  rw [hst, eval_mkBytes] at hl
  have hbv : ∀ v : BitVec 64, Sym.bytesOf v 0 8 = v := fun v ↦ by
    unfold Sym.bytesOf
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, show (8 * 8 : Nat) = 64 from rfl,
      Nat.mod_eq_of_lt v.isLt, ofNat_toNat']
  rw [hbv] at hl
  have hn : WordAt st'.data.dmem (c.ra + 264#64) 8 (stepsSum.eval E).toNat := wordAt_of_loadInt hl
  -- the sum is the `Run`'s word plus output `j`'s
  have hv : ∀ (o : BitVec 64) (a b : Nat), WordAt st.data.dmem (c.R + 176#64) 8 o.toNat →
      WordAt st.data.dmem (c.ra + 264#64) 8 a → WordAt st.data.dmem (o + 264#64) 8 b →
      (stepsSum.eval E).toNat = (b + a) % 2 ^ 64 := by
    intro o a b h176 ha hb
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have l : E.load 0 (176 + 8) 8 = BitVec.ofNat 64 o.toNat := frame_load hb0 h176
    have e' : o = g 45 := by
      rw [← ofNat_toNat' o, ← l, ← hb13]
      exact e.trans (BitVec.add_zero _)
    have l4 : E.load 4 264 8 = BitVec.ofNat 64 a := eval_load (by rw [hb4]; exact ha)
    have l13 : E.load 13 264 8 = BitVec.ofNat 64 b := eval_load (by rw [hb13, ← e']; exact hb)
    show (BinOp.apply .add .W64 (E.load 13 264 8) (E.load 4 264 8)).toNat = _
    rw [add_apply, l13, l4, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (wordAt8_lt hb), Nat.mod_eq_of_lt (wordAt8_lt ha)]
  -- what the leaf writes: the `Run`'s steps word, the call's stack
  have hW : ∀ q, InLim E limS q → InRange (c.ra + 264#64) 8 q ∨
      scratch c.m0 (c.S + segRunFrame) q := by
    intro q ⟨w, hw, b, sz, hb, h1, h2⟩
    simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact .inr (frameLim_scratch hso (show E.regions[0]? = _ from hreg0)
        (lim := [(0, 0, 8)]) (by decide) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · exact .inr (frameLim_scratch hso (show E.regions[0]? = _ from hreg0)
        (lim := [(0, 96, 100)]) (by decide) ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · obtain ⟨rfl, -⟩ :=
        Prod.mk.inj (Option.some.inj ((show E.regions[4]? = _ from hreg4).symm.trans hb))
      exact .inl (inRange_steps (hA.wf.noWrap 4 c.ra 288 (show E.regions[4]? = _ from hreg4))
        h1 h2)
  -- the frame's bytes but the word at `88`
  have hav1 : avoid cSteps.toCut 0 8 96 limS = true := by decide
  have hav2 : avoid cSteps.toCut 0 100 2456 limS = true := by decide
  have hfr : ∀ t, t < 2448 → (t < 88 ∨ 92 ≤ t) →
      st'.data.dmem.get? (c.R + BitVec.ofNat 64 t) = st.data.dmem.get? (c.R + BitVec.ofNat 64 t) :=
    fun t ht hav ↦ hsoL _ (by
      rw [← frame_add c t]
      rcases hav with h | h
      · exact not_inLim hA.wf hreg0 (by decide) hav1 (by omega) (by omega)
      · exact not_inLim hA.wf hreg0 (by decide) hav2 (by omega) (by omega))
  -- `end`'s block: live, apart from the `Run`, off the call's stack
  have hnwR : NoWrap c.ra runBytes := hH.objs.1.1 (c.ra, runBytes) (by simp)
  have hab : ∀ x, InRegions ab x → st'.data.dmem.get? x = st.data.dmem.get? x :=
    fun x ⟨r, hr, hin⟩ ↦ hsoL x fun hlim ↦ by
      have hlv : r ∈ σ.live := hso.live_of_lv (List.mem_append_left _ hr)
      rcases hW x hlim with hs | hs
      · exact notInRange_of_apart (apart_swap (hso.objsLive (c.ra, runBytes)
          (by simp [objRegions]) r hlv)) (hH.objs.1.1 r (by simp [hr])) hnwR hin (stepsWord_in hs)
      · exact (hso.live_safe hlv hin).2 (scratchRet_of_scratch hs)
  refine ⟨HeadA.setSteps hL hH (hm.kept_ro hA.wf) hsoL hW hfr hn hv,
    hAE.agree (fun i hi ↦ ?_) hab, hn⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hfr _ (by omega) (by omega)

/-- **A leaf of `wSteps` that copies output `j`'s `next_free`** (output `j` the ghost `45`, its
word `280`) to the frame's word `88` (`wSteps_store88`) and writes only `limS`: `NF88` at its
memory. Output `j`'s bytes are off `limS` (`not_inLim`), and mapped. -/
theorem nf88_leaf {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P g st c.rel) {S : SState}
    (h88 : ∀ i < 4, findWrite 0 (96 + i) S.mem = some (.load 13 280 4, i)) {st' : MachineState}
    (hm : Match (cSteps.envAt c.k g st.data) S st'.data)
    (hsoL : SameOutside st.data.dmem st'.data.dmem (InLim (cSteps.envAt c.k g st.data) limS)) :
    NF88 c (g 45) st'.data.dmem := by
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have hreg0 : (cSteps.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRS]; rfl
  have hreg13 : (cSteps.regions g)[13]? = some (g 45, 584) := by rw [hRS]; rfl
  have hb13 : (cSteps.envAt c.k g st.data).base 13 = g 45 := Env.base_eq (n := 584) hreg13
  have hav : avoid cSteps.toCut 13 280 284 limS = true := by decide
  -- the leaf's four bytes at the frame's word `88`: output `j`'s at `280`, as at `cSteps`
  have hw := hm.bytesAt_write (show (cSteps.envAt c.k g st.data).regions[0]? = _ from hreg0)
    (o := 96) (n := 4) (by omega) h88
  refine fun i hi ↦ ?_
  have h1 := hw i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [addr_add, show 96 + i = 88 + i + 8 by omega, frame_add,
    show (Sym.load 13 280 4).eval (cSteps.envAt c.k g st.data) =
      (cSteps.envAt c.k g st.data).load 13 280 4 from rfl, byteOf_load hi (by decide), hb13] at h1
  -- output `j`'s bytes: off `limS`, mapped at `cSteps`
  rw [h1, hsoL _ (not_inLim hA.wf hreg13 (by decide) hav (by omega) (by omega))]
  show some ((st.data.dmem.get? (g 45 + BitVec.ofNat 64 (280 + i))).getD 0) =
    st.data.dmem.get? (g 45 + BitVec.ofNat 64 (280 + i))
  have hs : (st.data.dmem.get? (g 45 + BitVec.ofNat 64 (280 + i))).isSome :=
    hA.wf.mapped 13 (g 45) 584 hreg13 (280 + i) (by omega)
  cases ho : st.data.dmem.get? (g 45 + BitVec.ofNat 64 (280 + i)) with
  | none =>
    rw [ho] at hs
    cases hs
  | some v => rfl

/-! ## `wSteps`'s three leaves -/

/-- **`8 len` below `2 ^ 64`** at `cSteps` (ghosts `g`, `BaseG`; `HeadA` at its memory): `len`
(ghost `52`, output `j`'s word `16`: `outW`) is the length of output `j`'s run's streams
(`RunAt.streams`), at most their `Vec`'s capacity `cap`; for `cap ≠ 0` the `Vec`'s block of
`40 cap` bytes is among output `j`'s blocks (`WalkKit.heap_streams`), which are the function's,
so it does not wrap. -/
theorem steps_len [ObPin] {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P g st c.rel) {σ : RtState}
    {ab : List Region} (hH : HeadA c s t yp p n j es' bl own ab σ tb st.data.dmem) :
    8 * (g 52).toNat < 2 ^ 64 := by
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have hb0 : (cSteps.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb13 : (cSteps.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cSteps.regions g)[13]? = _ by rw [hRS]; rfl)
  obtain ⟨_, gs, _, ob, obl, -, -, hj, -, -, -, hoth, -, hobl, -, -, -, -, h176m⟩ := hH.model
  -- output `j`'s address at the frame's word `176` (the alias `outAl`): ghost `45`
  have e45 : g 45 = slot ob j := by
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have l : (cSteps.envAt c.k g st.data).load 0 (176 + 8) 8 =
        BitVec.ofNat 64 (slot ob j).toNat := frame_load hb0 h176m
    rw [← ofNat_toNat' (slot ob j), ← l, ← hb13]
    exact (e.trans (BitVec.add_zero _)).symm
  -- output `j`'s streams' `Vec` and its block
  have hgj : gs[j]? = some gs[j] := List.getElem?_eq_getElem hj
  have ho := hoth j gs[j] hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, -⟩, hHp, -⟩ := ho
  have hv := hO.run.streams
  have hblk := c.KS.heap_streams _ _ _ _ _ _ _ _ _ _ hHp hv
  -- ghost `52` is the streams' length (the word at `16`)
  have h52w : WordAt st.data.dmem (slot ob j + 16#64) 8 (g 52).toNat :=
    wordAt_of_digits (g 52).isLt fun i hi ↦ by
      have k : st.data.dmem.get? ((cSteps.envAt c.k g st.data).base 13 +
          BitVec.ofNat 64 (16 + i)) = some (Sym.byteOf (g 52) i) :=
        sc_known hA (w := ⟨13, 16, 8, .var 52⟩) (by decide) (j := i) hi
      rw [hb13, e45, BitVec.ofNat_add, ← BitVec.add_assoc] at k
      rw [k]
      show some (UInt8.ofNat ((g 52).toNat / 2 ^ (8 * i))) = _
      rw [Nat.pow_mul]
  have hlen : (g 52).toNat = gs[j].1.streams.size := h52w.2.symm.trans hv.2.2.1.2
  have hle : gs[j].1.streams.size ≤ x.streams.cap.toNat := hv.2.2.2
  rw [hlen]
  by_cases hcap : x.streams.cap = 0
  · have h0 : gs[j].1.streams.size = 0 :=
      Nat.le_zero.mp (le_of_le_of_eq hle ((congrArg BitVec.toNat hcap).trans rfl))
    rw [h0, Nat.mul_zero]
    exact Nat.two_pow_pos 64
  · have hmem : (x.streams.ptr, 40 * x.streams.cap.toNat) ∈ own := by
      refine hobl.sub j hj (hblk _ ?_)
      rw [VecHdr.block, ite_eq_right hcap]
      exact List.mem_singleton_self _
    have hnw : NoWrap x.streams.ptr (40 * x.streams.cap.toNat) :=
      hH.objs.1.1 _ (List.mem_append_left _ (List.mem_append_right _ hmem))
    have hpos : 0 < x.streams.cap.toNat :=
      Nat.pos_of_ne_zero fun h0 ↦ hcap (BitVec.eq_of_toNat_eq (h0.trans rfl))
    unfold NoWrap at hnw
    generalize (2 : Nat) ^ 64 = N at hnw ⊢
    omega

/-- **`wSteps` from `cSteps`** (`StepsP`, ghosts `g`, `BaseG`): past `MAX_STEPS` the machine is at
`cFailA` with `FailAP` (`kF`); within it (`StepsOk`), with no streams (`len`, ghost `52`, zero) at
`cCmp` with `CmpP` (`kC`); otherwise `__rust_alloc(8 len, 8)` returns to `cAllocB` with `HeadBP`
(`kB`).

`8 len < 2 ^ 64` for the call: `steps_len`. -/
theorem steps_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c)
    (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame)) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
      g st c.rel)
    {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
      (FailAP c s t yp p n j es' bl own tb lines) (gOf [] (cSteps.envAt c.k g st.data)) st' c.rel →
      Eventually (step1 Host.exe) R st')
    (kC : StepsOk c p n j yp → ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp
      (CmpP c s t yp p n j es' bl own tb lines) (gOf [(73, .lit 8)] (cSteps.envAt c.k g st.data))
      st' c.rel → Eventually (step1 Host.exe) R st')
    (kB : StepsOk c p n j yp → ∀ st2 : MachineState,
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocB (HeadBP c s t yp p n j es' bl own tb lines)
      (gC [] [(.rax, 73)] [] (cSteps.envAt c.k g st.data) st2.data) st2 c.rel →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  set E := cSteps.envAt c.k g st.data
  obtain ⟨g50, hdf, σ, ab, hH, hAE, hlo, hoff⟩ := hA.p
  have hso := hH.sofar
  have hlen := steps_len hg hA hH
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have hreg0 : (cSteps.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRS]; rfl
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb13 : E.base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cSteps.regions g)[13]? = _ by rw [hRS]; rfl)
  have havoid : avoid cSteps.toCut 0 184 192 limS = true := by decide
  -- output `j`'s address at the frame's word `176` (the alias `outAl`): ghost `45`
  obtain ⟨_, gs, _, ob, _, -, -, hj, -, -, -, -, hob, -, -, -, -, -, h176m⟩ := hH.model
  have e45 : g 45 = slot ob j := by
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have l : E.load 0 (176 + 8) 8 = BitVec.ofNat 64 (slot ob j).toNat := frame_load hb0 h176m
    rw [← ofNat_toNat' (slot ob j), ← l, ← hb13]
    exact (e.trans (BitVec.add_zero _)).symm
  have h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat := by
    rw [e45]
    exact h176m
  have hw45 : ∀ i < 584, ∃ x ∈ σ.live, InRange x.1 x.2 (g 45 + BitVec.ofNat 64 i) := by
    intro i hi
    refine ⟨_, (hH.ownLive _ (List.mem_append_left _ hob)).1, ?_⟩
    rw [e45]
    show InRange ob (outBytes * gs.length)
      (ob + BitVec.ofNat 64 (outBytes * j) + BitVec.ofNat 64 i)
    exact inRange_off (by unfold outBytes; omega)
  -- the frame's word `176` kept by the leaves (`limS`)
  have k176 : ∀ {st' : MachineState},
      SameOutside st.data.dmem st'.data.dmem (InLim E limS) →
      WordAt st'.data.dmem (c.R + 176#64) 8 (g 45).toNat := fun hso' ↦
    h176.of_agree fun i hi ↦ hso' _ (by
      rw [show c.R + 176#64 + BitVec.ofNat 64 i = c.R - 8#64 + BitVec.ofNat 64 (176 + i + 8) by
        rw [frame_add, BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact not_inLim hA.wf hreg0 (by decide) havoid (by omega) (by omega))
  -- the alias at a target with output `j` as region `13` (ghost `45`)
  have hAlias : ∀ (B : Cut2) (g' : Nat → BitVec 64) (st' : MachineState),
      (B.envAt c.k g' st'.data).base 0 = c.R - 8#64 → (B.envAt c.k g' st'.data).base 13 = g 45 →
      WordAt st'.data.dmem (c.R + 176#64) 8 (g 45).toNat →
      ∀ q ∈ [outAl], q.1.eval (B.envAt c.k g' st'.data) =
        (B.envAt c.k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun B g' st' hb0' hb13' h176' q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      show (B.envAt c.k g' st'.data).load 0 (176 + 8) 8 =
        (B.envAt c.k g' st'.data).base 13 + BitVec.ofInt 64 0
      rw [frame_load hb0' h176', hb13', ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
        BitVec.add_zero]
  have hmax : maxSteps = 134217728 := by decide
  refine steps_step hp hA (fun st' hover hm hsoL hpc ↦ ?_) (fun st' hle h52 hm hsoL hpc ↦ ?_)
    fun st1 hle h52 hm hsoL hpc ↦ ?_
  · -- `4339` (`cFailA`): past `MAX_STEPS`
    obtain ⟨hB, hAE', hn⟩ := steps_leaf hL hg hA hH hAE wSteps_store.1 hm hsoL
    have hR : cFailA.regions (gOf [] E) = Top.baseRegions c ++ [(g 45, 584)] :=
      (hg.of_gOf (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl).regions 4339 []
        mw [outR] [outAl] [] [] [] 0 [] [] []
    refine kF st' (sc_next (B := cFailA) (σ := []) (p := 14) hL hg hA rfl hm hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) (by decide) wSteps_edges.1 wSteps_cov.1
      (hAlias _ _ _
        (Env.base_eq (n := 2456) (show (cFailA.regions (gOf [] E))[0]? = _ by rw [hR]; rfl))
        (Env.base_eq (n := 584) (show (cFailA.regions (gOf [] E))[13]? = _ by rw [hR]; rfl))
        (k176 hsoL)) ⟨⟨g50, hm.df.trans hdf, σ, ab, hB, hAE', hlo, hoff⟩, _, hn,
          by rw [hmax]; exact hover⟩)
  · -- `2437` (`cCmp`): no streams
    obtain ⟨hB, hAE', hn⟩ := steps_leaf hL hg hA hH hAE wSteps_store.2.1 hm hsoL
    have hσ : ∀ q ∈ ([(73, .lit 8)] : List (Nat × Sym)), 45 ≤ q.1 := fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      decide
    have hR : cCmp.regions (gOf [(73, .lit 8)] E) = Top.baseRegions c ++ [(g 45, 584)] :=
      (hg.of_gOf hσ fun _ ↦ rfl).regions 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) hw
        [outR] [outAl] [] [] [] 2456 [] [] []
    refine kC (hB.stepsOk hn (by rw [hmax]; exact hle)) st' (sc_next (B := cCmp)
      (σ := [(73, .lit 8)]) (p := 14) hL hg hA rfl hm hpc hσ (by decide) wSteps_edges.2.1 wSteps_cov.2
      (hAlias _ _ _ (Env.base_eq (n := 2456)
          (show (cCmp.regions (gOf [(73, .lit 8)] E))[0]? = _ by rw [hR]; rfl))
        (Env.base_eq (n := 584) (show (cCmp.regions (gOf [(73, .lit 8)] E))[13]? = _ by
          rw [hR]; rfl))
        (k176 hsoL)) ⟨⟨g50, hm.df.trans hdf, σ, ab, hB, hAE', hlo, hoff⟩, h52,
          nf88_leaf hg hA wSteps_store88.1 hm hsoL⟩)
  · -- the call of `__rust_alloc(8 len, 8)`: `HeadB` at the leaf, then the block `B`
    obtain ⟨hB1, hAE1, hn1⟩ := steps_leaf hL hg hA hH hAE wSteps_store.2.2 hm hsoL
    have hnf1 := nf88_leaf hg hA wSteps_store88.2 hm hsoL
    have hso1 := hB1.sofar
    have hrsp1 : rspOf st1.data = c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ wSteps_callRegs.1]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    refine (steps_allocB hL hRA hg hA hso hH.env.1.table.1 hdf hlen h52 h176
      (cSteps_ro hL hso hH.env.1 hg hw45) hm hsoL hpc
      (P' := HeadBP c s t yp p n j es' bl own tb lines) fun st2 σ2 al hal hcase hdf2 ↦ ?_).bind
      fun st2 h ↦ kB (hB1.stepsOk hn1 (by rw [hmax]; exact hle)) st2 h
    have hgl : ∀ i, i ≠ 73 → gC [] [(.rax, 73)] [] E st2.data i = g i := fun i h ↦
      gC_rax (fun _ ↦ rfl) h fun q hq ↦ absurd hq List.not_mem_nil
    have hS : Step c σ st1.data.dmem σ2 st2.data.dmem := Step.alloc hrsp1 hal
    have hfr : ∀ x, InRange (c.R - 8#64) 2456 x → st2.data.dmem.get? x = st1.data.dmem.get? x :=
      fun x hx ↦ alloc_frame hL hso1 hrsp1 hal.1 hx
    have hAE2 : AEnd c p (bnd n c.threads j) ab st2.data.dmem :=
      hAE1.agree (fun i hi ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hfr _ (hso1.frame_hi (inRange_off0 (by omega))))
        fun x ⟨r, hr, hin⟩ ↦ hS.safe x (hso1.live_safe (hso1.live_of_lv (List.mem_append_left _ hr))
          hin)
    refine ⟨(hgl 50 (by decide)).trans g50, by rw [hgl 52 (by decide)]; exact h52, hdf2, ?_, σ2,
      ab, ?_⟩
    · -- output `j`'s `next_free` at the frame's word `88`: the frame and the outputs' block kept
      rw [hgl 45 (by decide)]
      refine fun i hi ↦ ?_
      rw [hfr _ (hso1.frame_hi (inRange_off0 (show 88 + i < 2448 by omega))), hnf1 i hi, e45]
      exact (hS.safe _ (hso1.live_safe (hB1.ownLive _ (List.mem_append_left _ hob)).1
        (slot_in hj (show 280 + i < outBytes by unfold outBytes; omega)))).symm
    rcases hcase with ⟨h0, hs2⟩ | ⟨hq, hs2⟩
    · -- a null result: no block
      refine ⟨[], .inl ⟨h0, rfl, ProverAsm.Runtime.cause_of_null hal.2.1 h0⟩, hB1.of_step hL hS (fun _ hu _ ↦ hfr _ (hso1.frame_hi (inRange_off0 hu)))
          (nb := []) hs2
        (fun b hb ↦ absurd hb List.not_mem_nil)
        ⟨fun r hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
        (fun b hb ↦ absurd hb List.not_mem_nil), hAE2, hlo, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact hoff b hb
      · exact absurd hb List.not_mem_nil
    · -- `B`: the result's `8 len` bytes, new
      obtain ⟨hpost, hcase', -⟩ := hal
      rcases hcase' with ⟨hq0, -⟩ | ⟨-, -, -, hl⟩
      · exact absurd hq0 hq
      · have hmem : (reg st2.data .rax, 8 * (g 52).toNat) ∈ σ2.live := by
          rw [hl]; exact List.mem_cons_self
        have hnx : (reg st2.data .rax, 8 * (g 52).toNat) ∉ σ.live := by
          have hnd := nodup_live hpost.2.2.1
          rw [hl] at hnd
          exact (List.nodup_cons.mp hnd).1
        have hfr' := hS.fresh _ hmem hnx
        refine ⟨[(reg st2.data .rax, 8 * (g 52).toNat)], .inr ⟨hq, rfl⟩,
          hB1.of_step hL hS (fun _ hu _ ↦ hfr _ (hso1.frame_hi (inRange_off0 hu)))
          (nb := [(reg st2.data .rax, 8 * (g 52).toNat)]) hs2
            (fun b hb ↦ ?_) ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
            (fun b hb ↦ ?_), hAE2, hlo, fun b hb x hx ↦ ?_⟩
        · rw [List.mem_singleton] at hb
          subst hb
          exact ⟨hmem, hfr'.1⟩
        · rw [List.mem_singleton] at hr
          subst hr
          exact (hpost.2.2.1.2.2 _ hmem).2.1
        · rw [List.mem_singleton] at hb
          subst hb
          exact hfr'
        · rcases List.mem_append.mp hb with hb | hb
          · exact hoff b hb x hx
          · -- `B`'s bytes were the runtime's or unmapped: none is safe, so none is read
            rw [List.mem_singleton] at hb
            subst hb
            have bad : Safe c σ st1.data.dmem x → False := fun hs ↦
              (hfr'.2 x hx).elim hs.1.1 fun hn ↦ isSome_isNone hs.1.2 hn
            exact ⟨fun h ↦ bad (RunFoot.safe hL hso1 hB1.env.1 h),
              fun h ↦ bad (ArgsFoot.safe hB1.env.2 h), fun h ↦ bad (hB1.env.1.kit_safe (.inl h)),
              fun h ↦ bad (hB1.env.1.kit_safe (.inr h))⟩

/-! ## `cFailA` -/

/-- **At `cFailA` the merge of `j` failed** (`FailA`, `MergeFailed` at `4339`), from `HeadB` with
`end`'s block (`AEnd`) and a check that fails in the model (`hno`, on the first `j` merges `w` and
segment `j`, the objects holding the run with the summed steps): `HeadB` gives `MergeFailed`'s facts
(`base_of_at2`, the blocks reordered: `Sofar.congr`); output `j` is the model's segment `j`
(`HeadB.model` at `i = j`); the merge memory at `j` the first `j` merges' (`mergeMems_getD`). -/
theorem failA_of [ObPin] (hL : Layout c) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA P g st c.rel) (hdf : st.data.df = false)
    {σ : RtState} {ab : List Region} (hB : HeadB c s t yp p n j es' bl own ab σ tb st.data.dmem)
    (hAE : AEnd c p (bnd n c.threads j) ab st.data.dmem)
    (hoff : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → XbOff c tb q)
    (hno : ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (gj : SegOut),
      RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      gs[j]? = some gj →
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
        (gs.take j) = some w →
      ObjsHeld c σ tb st.data.dmem (w.1, { w.2.1 with steps := w.2.1.steps + gj.1.steps }, w.2.2)
        (c.es0 ++ es') bl →
      ¬ MergeChecks w gj p (bnd n c.threads j) (lastOf j gs.length)) :
    FailA c s t yp p n j es' bl own ab σ tb st := by
  obtain ⟨s', gs, w, gj, ob, obl, hrs, hlen, hgj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
    h16, h240, h176⟩ := hB.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  -- output `j`: the model's segment `j`
  have ho := hoth j gj hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, hx1, hx2, hx3⟩, hHp, hF⟩ := ho
  obtain ⟨hc, hd, ha, p1, p2, p3, p4, p5, p6, p7, -⟩ := hB.pred
  exact ⟨⟨base_of_at2 hA rfl hL hdf
        (Sofar.congr hB.sofar fun b ↦ by simp only [List.mem_append]; tauto),
      hB.pass, hB.site.sub (fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto), hB.slots, hB.env, hB.fit, ⟨hc, hd, ha, p1, p2, p3, p4, p5, p6, p7⟩, hB.setup,
      hB.bounds, hB.ownLive, hB.disj, hB.objs⟩, hB.passE,
    fun b hb q hq ↦ (hoff b hb q hq).2.2, hAE, s', gs, w, gj, gj, ob, obl,
    ⟨hrs, hlen, hgj, hmg, mergeMems_getD j gs 0 s' w s'.1 (Nat.le_of_lt hj) hmg, hfits,
      fun i g' _ hg' ↦ hoth i g' hg', ⟨⟨x, hO, hx1, hx2, hx3 (Nat.le_refl j)⟩, hHp, hF⟩,
      ⟨hob, hobl⟩, ⟨h24, h104, h16, h240, h176⟩⟩,
    segMerge_eq_none (hno s' gs w gj hrs hgj hmg hobj), (w.1, _), hobj⟩

/-- **`FailA` past `MAX_STEPS`**: the `Run`'s steps word (`FailAP`) is `w`'s steps plus segment
`j`'s. -/
theorem failAP_failA [ObPin] (hL : Layout c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
      (FailAP c s t yp p n j es' bl own tb lines) g st c.rel) :
    ∃ (σ : RtState) (ab : List Region), FailA c s t yp p n j es' bl own ab σ tb st := by
  obtain ⟨⟨-, hdf, σ, ab, hB, hAE, -, hoff⟩, v, hv, hlt⟩ := hA.p
  refine ⟨σ, ab, failA_of hL hA hdf hB hAE hoff fun _ _ w gj _ _ _ hobj hc ↦ hc.1 (Or.inl ?_)⟩
  -- (`_`, not `-`, for the witnesses: clearing one clears the `RunAt` that depends on it)
  obtain ⟨_, _, _, _, _, _, _, -, hR, -⟩ := hobj
  have e : w.2.1.steps + gj.1.steps = v := hR.steps.2.symm.trans hv.2
  rw [e]
  exact hlt

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
