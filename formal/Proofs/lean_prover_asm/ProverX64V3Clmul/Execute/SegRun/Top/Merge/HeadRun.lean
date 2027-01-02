module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAStep

/-!
# `merge`'s head in `segments::run` (x86-64): from `MergeHead` to `cSteps`

`wHead` (`head_step`) from `cHead` (`mergeHead_at2`): with `nn = 0` its leaf is at `cSteps` with no
block for `end.cursors` (`head0_stepsP`: `HeadA` with none, `HeadA.of_leaf`; `AEnd` vacuous but
the frame's word `128`, some word); with `0 < nn` it calls `__rust_alloc(8 nn, 8)`, returns to
`cAllocA` (`mergeHead_toA`) and the copy loops reach `cSteps` (`allocA_toSteps`) or stop on a null
result. `mergeHead_toSteps` composes them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState} {lines : Nat → BitVec 64 × Nat}

/-- **`StepsP` at `wHead`'s leaf with `nn = 0`** (`head_step`'s `hP1`): `b = bounds[j + 1]`
(`head_b`); `HeadA` with no block (`HeadA.of_leaf`, the leaf's `j + 1` at `240`:
`wHead_load248_0`); `AEnd` with no block, the frame's word `128` some word (the leaf's load
there); the workers' lines as at `MergeHead` (`hlo`). -/
theorem head0_stepsP [ObPin] (hL : Layout c) (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {g : Nat → BitVec 64} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead (headP c j) g st c.rel)
    (hlo : LinesOffLv c.threads lines (bl ++ own)) (st' : MachineState)
    (h0n : min p.at2.cursors.length p.dcur.length = 0)
    (hm : Match (cHead.envAt c.k g st.data) wHead.S1 st'.data)
    (hso : SameOutside st.data.dmem st'.data.dmem (InLim (cHead.envAt c.k g st.data) limH)) :
    StepsP c s t yp p n j es' bl own tb lines (gOf [(50, .load 14 0 8)] (cHead.envAt c.k g st.data))
      st'.data := by
  set E := cHead.envAt c.k g st.data
  obtain ⟨⟨it, hg⟩, -⟩ := hA.p
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  have h0 : E.regions[0]? = some (c.R - 8#64, 2456) :=
    show (cHead.regions g)[0]? = _ by rw [hRH]; rfl
  obtain ⟨L, h240, h424, hjL, -⟩ := mergeHead_words hM
  have h240' := head_240 hA h240 (by have := wordAt8_lt h424; omega) h0 hm wHead_load248_0
  -- the frame's word `128`: some word (no block)
  obtain ⟨hl, -⟩ := hm.loadSym_ro hA.wf h0 (o := 136) (n := 8) (by omega) (by omega)
  have h128 := wordAt_of_loadInt hl
  rw [show BitVec.ofNat 64 136 = BitVec.ofNat 64 (128 + 8) from rfl, frame_add] at h128
  exact ⟨head_b hM hA, hm.df.trans hM.base.df, σ, [],
    HeadA.of_leaf hL hM h0 (hm.kept_ro hA.wf) hso h240',
    ⟨_, h128, fun _ ↦ rfl, fun h ↦ absurd h0n (Nat.pos_iff_ne_zero.mp h),
      fun i hi ↦ absurd (Nat.lt_of_lt_of_eq hi h0n) (Nat.not_lt_zero i)⟩,
    hlo, fun b hb ↦ absurd hb List.not_mem_nil⟩

/-- **From `MergeHead` to `cSteps`**: `wHead` (`head_step`) with no block for `nn = 0`
(`head0_stepsP`), else `__rust_alloc` (`mergeHead_toA`) and the copy loops (`allocA_toSteps`,
the ghosts past the call `BaseG` by `baseG_of_low`); a null result stops the run (`hR`). The
workers' lines off the function's blocks (`hlo`) and live (`hlines`): from `MergeHead`'s caller. -/
theorem mergeHead_toSteps [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c)
    (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    (hlo : LinesOffLv c.threads lines (bl ++ own))
    (hlines : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kS : ∀ (it : BitVec 64) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨g, hA⟩ := mergeHead_at2 hL hM
  obtain ⟨⟨it, hg⟩, h176, -⟩ := hA.p
  obtain ⟨L, h240, h424, hjL, h224⟩ := mergeHead_words hM
  have hσ50 : ∀ q ∈ ([(50, .load 14 0 8)] : List (Nat × Sym)), 45 ≤ q.1 := fun q hq ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    decide
  refine head_step hp hL hg hA h240 h424 hjL h224 h176
    (P1 := StepsP c s t yp p n j es' bl own tb lines) (head0_stepsP hL hM hA hlo)
    (fun st' hB ↦ kS it _ st' (hg.of_gOf hσ50 fun _ ↦ rfl) hB) fun st1 hpos hm hso hpc ↦ ?_
  refine (mergeHead_toA hL hRA hM hA hpos hm hso hpc hlo hlines).bind fun st2 hB ↦ ?_
  have hg' : BaseG c it
      (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) :=
    baseG_of_low hg fun i hi ↦ gC_rax (fun _ ↦ rfl) (by omega) fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      show 50 ≠ i
      omega
  exact allocA_toSteps hp hL hg' hB hR (kS it)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
