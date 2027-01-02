module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin

/-!
# `merge`'s head in `segments::run` (x86-64): the copy loops, from `cAllocA` to `cSteps`

`end.cursors` into `A` (`segments.rs:372`): from `cAllocA` (`HeadAP`, `allocA_leaves`) the run
stops on a null `A`, else it enters the vector loop (`cVecA`, `nn ≥ 8`) or the scalar loop
(`cOneA`) at offset `0` (`allocA_loops`); each leaf of `wVecA` (eight entries) and `wOneA` (one)
stores `start(b)`'s cursors (`store_entry`) and goes on (`LoopA.next`, `loopA_next`) or, all `nn`
entries filled, reaches `cSteps` with `StepsP` (`LoopA.final`, `steps_next`). `vecA_loop`,
`oneA_loop` and `allocA_toSteps` close the loops by their remaining entries.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Trace (eval_load ofNat_toNat')

open ProverAsm.Commit.X64 (InRange.exists)

public section

/-- **At `cSteps`** (`2317`): `b = bounds[j + 1]` (ghost `50`); the direction flag clear; `HeadA`
with `end`'s block `ab` filled with `start(b)`'s cursors (`AEnd`); the workers' lines off the
blocks; `ab`'s bytes read by neither environment nor the kit. -/
@[expose] def StepsP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ m.df = false ∧
    ∃ (σ' : RtState) (ab : List Region),
    HeadA c s t yp p n j es' bl own ab σ' tb m.dmem ∧ AEnd c p (bnd n c.threads j) ab m.dmem ∧
    LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧ ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → XbOff c tb q

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-- `StepsP` from `LoopA.final`'s facts. -/
theorem stepsP_of [ObPin] {g : Nat → BitVec 64} {m : MachineData} {σ' : RtState} {a : BitVec 64}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ' tb
      m.dmem)
    (hAE : AEnd c p (bnd n c.threads j) [(a, 8 * min p.at2.cursors.length p.dcur.length)] m.dmem)
    (hlo : LinesOffLv c.threads lines ([(a, 8 * min p.at2.cursors.length p.dcur.length)] ++
      (bl ++ own)))
    (hoff : ∀ q, InRange a (8 * min p.at2.cursors.length p.dcur.length) q → XbOff c tb q)
    (h50 : g 50 = BitVec.ofNat 64 (bnd n c.threads j)) (hdf : m.df = false) :
    StepsP c s t yp p n j es' bl own tb lines g m :=
  ⟨h50, hdf, σ', _, hH, hAE, hlo, fun b hb q hq ↦ by
    rw [List.mem_singleton] at hb
    subst hb
    exact hoff q hq⟩

/-! ## Into the loops -/

/-- **`wAllocA`'s leaves into the loops**: from `cAllocA` with `HeadAP`, a null `A` stops the run
(`hR`); otherwise the machine is at `cVecA` with `VecAP` (`kV`, offset `0`) or at `cOneA` with
`OneAP` (`kO`, entry `0`): `LoopA` with `cAllocA`'s memory as `d0`, the windows at the frame's words
`256`, `480` and `A` (ghost `70`). -/
theorem allocA_loops [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA
      (HeadAP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kV : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecA (VecAP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kO : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneA (OneAP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := cAllocA.envAt c.k g st.data
  obtain ⟨g50, hpos, hdf, σ', xb, hxb, hH0, hlo0, hoff0⟩ := hA.p
  have hrax : reg st.data .rax = g 70 := hA.m.regs .rax (.var 70) rfl
  have hR0 : cAllocA.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2259 ((.rax, .var 70) :: (.r14, .lit 8) :: headRegs) hw [outR] [outAl] [] [] [] 0
      [] [] []
  have h0 : E.regions[0]? = some (c.R - 8#64, 2456) :=
    show (cAllocA.regions g)[0]? = _ by rw [hR0]; rfl
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  -- output `j`'s address at the frame's word `176` is ghost `45` (the alias `outAl`)
  have h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat := by
    obtain ⟨-, -, -, ob, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h176'⟩ := hH0.model
    have hb13 : E.base 13 = g 45 :=
      Env.base_eq (n := 584) (show (cAllocA.regions g)[13]? = _ by rw [hR0]; rfl)
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have l : E.load 0 (176 + 8) 8 = BitVec.ofNat 64 (slot ob j).toNat := frame_load hb0 h176'
    have e' : slot ob j = g 45 := by
      rw [← ofNat_toNat' (slot ob j), ← l, ← hb13]
      exact e.trans (BitVec.add_zero _)
    rw [← e']
    exact h176'
  have xbA : g 70 ≠ 0 → xb = [(g 70, 8 * min p.at2.cursors.length p.dcur.length)] := fun hnz ↦ by
    rcases hxb with ⟨h0', -⟩ | ⟨-, rfl⟩
    · exact absurd (hrax.symm.trans h0') hnz
    · rw [hrax]
  obtain ⟨hc, hd, -, -, -, -, -, -, h480, h256, -⟩ := hH0.pred
  refine allocA_leaves hp hA hR (fun st' h8 hnz hm hso hpc ↦ ?_) (fun st' _ hnz hm hso hpc ↦ ?_)
  · -- `cVecA`, offset `0`
    obtain rfl := xbA hnz
    have hσ : ∀ q ∈ wAllocA_σ1, 45 ≤ q.1 := by decide
    have g71 : (gOf wAllocA_σ1 E 71).toNat = 0 := rfl
    have hLA : LoopA c s t yp p n j es' bl own tb lines (gOf wAllocA_σ1 E 71).toNat
        (gOf wAllocA_σ1 E) st'.data := by
      rw [g71]
      refine ⟨σ', g 70, st.data.dmem, hnz, hH0, hlo0,
        fun q hq ↦ hoff0 _ (List.mem_singleton_self _) q hq, hm.kept_ro hA.wf,
        hso.mono fun q hq ↦ aWrites_of_limA h0 hq, allocA_word128 hA hm wAllocA_store.1, g50, rfl,
        Nat.zero_le _, AFill.zero, hd.ptr, hc.ptr, h256, h480, h176, ?_, ?_, ?_⟩
      · show BinOp.apply .add .W64 (E.load 0 (256 + 8) 8) (BitVec.ofNat 64 0) =
          hd.ptr + BitVec.ofNat 64 0
        rw [frame_load hb0 h256, ofNat_toNat' hd.ptr, Trace.add_apply]
      · show BinOp.apply .add .W64 (E.load 0 (480 + 8) 8) (BitVec.ofNat 64 0) =
          hc.ptr + BitVec.ofNat 64 0
        rw [frame_load hb0 h480, ofNat_toNat' hc.ptr, Trace.add_apply]
      · exact Trace.add_apply _ _
    refine kV _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopA_next (B := cVecA) (X := .var 71) (sz := 64)
      hL hg hA hm rfl hpc hσ wAllocA_edges.1 (fun a h ↦ (covered_cov (H := fun _ ↦ False)
        (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wAllocA_cov.1 (fun _ h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h)) (by decide)
        (by show (gOf wAllocA_σ1 E 71).toNat + 64 ≤ _; rw [g71]; omega) (ofNat_toNat' _).symm hLA
      ⟨hLA, h8, by rw [g71], by rw [g71]; omega, hm.df.trans hdf⟩)
  · -- `cOneA`, entry `0`
    obtain rfl := xbA hnz
    have hσ : ∀ q ∈ wAllocA_σ2, 45 ≤ q.1 := by decide
    have g72 : (gOf wAllocA_σ2 E 72).toNat = 0 := rfl
    have hLA : LoopA c s t yp p n j es' bl own tb lines (8 * (gOf wAllocA_σ2 E 72).toNat)
        (gOf wAllocA_σ2 E) st'.data := by
      rw [g72]
      refine ⟨σ', g 70, st.data.dmem, hnz, hH0, hlo0,
        fun q hq ↦ hoff0 _ (List.mem_singleton_self _) q hq, hm.kept_ro hA.wf,
        hso.mono fun q hq ↦ aWrites_of_limA h0 hq, allocA_word128 hA hm wAllocA_store.2, g50, rfl,
        Nat.zero_le _, AFill.zero, hd.ptr, hc.ptr, h256, h480, h176, ?_, ?_, ?_⟩
      · show BinOp.apply .add .W64 (E.load 0 (256 + 8) 8)
          (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) =
            hd.ptr + BitVec.ofNat 64 (8 * 0)
        rw [frame_load hb0 h256, ofNat_toNat' hd.ptr, Trace.mul_apply, Trace.add_apply,
          Nat.zero_mul]
      · show BinOp.apply .add .W64 (E.load 0 (480 + 8) 8)
          (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) =
            hc.ptr + BitVec.ofNat 64 (8 * 0)
        rw [frame_load hb0 h480, ofNat_toNat' hc.ptr, Trace.mul_apply, Trace.add_apply,
          Nat.zero_mul]
      · show BinOp.apply .add .W64 (g 70)
          (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) =
            g 70 + BitVec.ofNat 64 (8 * 0)
        rw [Trace.mul_apply, Trace.add_apply, Nat.zero_mul]
    refine kO _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopA_next (B := cOneA) (X := x8 (.var 72))
      (sz := 8) hL hg hA hm rfl hpc hσ wAllocA_edges.2 (fun a h ↦ (covered_cov
        (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wAllocA_cov.2 (fun _ h ↦ h) a
        h).elim .inl fun h ↦ .inr (.inl h)) (by decide)
        (by show 8 * (gOf wAllocA_σ2 E 72).toNat + 8 ≤ _; rw [g72]; omega) (mul8_eval _) hLA
      ⟨hLA, by rw [g72]; exact hpos, hm.df.trans hdf⟩)

/-! ## The vector loop -/

/-- **`wVecA`'s step** from `cVecA` (`VecAP`, offset `x`): eight entries stored (`laneA`), then
`cVecA` at `x + 64` (`kV`) while below the vector loop's end `64 ⌊nn / 8⌋`; at its end `cSteps`
(`kS`, `nn` a multiple of `8`) or `cOneA` at entry `8 ⌊nn / 8⌋` (`kO`). -/
theorem vecA_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecA
      (VecAP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop}
    (kV : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecA (VecAP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → (g' 71).toNat = (g 71).toNat + 64 → Eventually (step1 Host.exe) R st')
    (kO : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneA (OneAP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := cVecA.envAt c.k g st.data
  obtain ⟨hLA, h8, hx64, hxe, hdf⟩ := hA.p
  obtain ⟨x, hx⟩ : ∃ x, (g 71).toNat = x := ⟨_, rfl⟩
  rw [hx] at hLA hx64 hxe
  have g71x : g 71 = BitVec.ofNat 64 x := by rw [← hx, ofNat_toNat']
  have h50 : g 50 = BitVec.ofNat 64 (bnd n c.threads j) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h50, -⟩ := hLA
    exact h50
  have hx8 : x % 8 = 0 := by omega
  obtain ⟨_σ', a, wd, wc, -, hH, -, -, -, h256, h480, g46, g47, g48⟩ := hLA.now hL
  obtain ⟨hn60, h224, -, h952, h248, -⟩ := hH.setup
  have hn64 : min p.at2.cursors.length p.dcur.length < 2 ^ 64 := by omega
  have hlt8 : 8 * min p.at2.cursors.length p.dcur.length < 2 ^ 64 := by omega
  have hR : cVecA.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 64), (g 47, 64), (g 48, 64)] :=
    hg.regions 2275 ((.rax, .var 71) :: headRegs) hw [outR, (46, 64), (47, 64), (48, 64)]
      [outAl, (winAt 256 (.var 71), 14, 0), (winAt 480 (.var 71), 15, 0),
        (winAt 128 (.var 71), 16, 0)] [14, 15] []
      [(.mm0, [b2, b2, b2, b2]), (.mm1, [b2hi, b2hi, b2hi, b2hi])] 0 [] [] []
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb14 : E.base 14 = g 46 :=
    Env.base_eq (n := 64) (show (cVecA.regions g)[14]? = _ by rw [hR]; rfl)
  have hb15 : E.base 15 = g 47 :=
    Env.base_eq (n := 64) (show (cVecA.regions g)[15]? = _ by rw [hR]; rfl)
  have h16 : E.regions[16]? = some (g 48, 64) := show (cVecA.regions g)[16]? = _ by rw [hR]; rfl
  have hnwA : NoWrap a (8 * min p.at2.cursors.length p.dcur.length) :=
    hH.objs.1.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hxs : x + 64 ≤ 8 * min p.at2.cursors.length p.dcur.length := by omega
  have hnw48 : NoWrap (g 48) 64 := by rw [g48]; exact noWrap_win hnwA (by decide) hxs
  have hwOut : ∀ q, InLim E [(16, 0, 64)] q → Out c q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists (inLim_single h16 hnw48 hq)
    rw [g48, addr_add]
    exact hH.out_A hL (inRange_off0 (by omega))
  -- the frame's words the walk tests
  have l232 : E.load 0 232 8 = BitVec.ofNat 64 (min p.at2.cursors.length p.dcur.length) :=
    frame_load hb0 h224
  have l256 : E.load 0 256 8 =
      BitVec.ofNat 64 (64 * (min p.at2.cursors.length p.dcur.length / 8)) :=
    (frame_load hb0 h248).trans (by rw [vecEnd_eq hn60])
  have l960 : E.load 0 960 8 =
      BitVec.ofNat 64 (8 * (min p.at2.cursors.length p.dcur.length / 8)) :=
    (frame_load hb0 h952).trans (by rw [oneEnd_eq hn60])
  have e71 : (Sym.bin .add .W64 (.lit 64) (.var 71)).eval E = BitVec.ofNat 64 (x + 64) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.vars 71) = _
    rw [Trace.add_apply, show E.vars 71 = g 71 from rfl, g71x, ← BitVec.ofNat_add, Nat.add_comm]
  -- a leaf's eight stores
  have hleaf : ∀ (S : SState) (st' : MachineState), Match E S st'.data →
      (∀ u < 8, ∀ i < 8, findWrite 16 (8 * u + i) S.mem = some (laneA (8 * u), i)) →
      writesWithin S [(16, 0, 64)] = true →
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ ∃ i < 64, q = g 48 + BitVec.ofNat 64 i) ∧
      ∀ u < 8, WordAt st'.data.dmem (g 48 + BitVec.ofNat 64 (8 * u)) 8
        ((p.start (bnd n c.threads j)).cursors.getD (x / 8 + u) 0) := by
    intro S st' hm hst hww
    refine ⟨hm.kept_ro hA.wf, (hm.sameOutside_within hA.wf hww).mono fun q hq ↦
      InRange.exists (inLim_single h16 hnw48 hq), fun u hu ↦ ?_⟩
    have hwd := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
      (hm.bytesAt_write h16 (show 8 * u + 8 ≤ 64 by omega) (hst u hu))
    rw [laneA_eval] at hwd
    exact store_entry (E := E) hH h256 h480 (show x + 8 * u = 8 * (x / 8 + u) by omega)
      (by omega) (hb14.trans g46) (hb15.trans g47) h50 hwd
  have hcv : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState},
      (cVecA.dirty ++ Serial.writable).all (covered σ [] cVecA B) = true →
      ∀ a, InLim E (cVecA.dirty ++ (Serial.writable ++ [(16, 0, 64)])) a ∨ NoH g a →
        InLim (B.envAt c.k (gOf σ E) st'.data) B.dirty a ∨ NoH (gOf σ E) a ∨ Out c a :=
    fun hck ↦ cov_win (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False)
      (fun _ _ ↦ rfl) hck (fun _ h ↦ h) a (.inl h)).resolve_right id) hwOut
  refine At2.walkB hp hA wVecA ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2275` again: `64 ⌊nn / 8⌋ ≠ x + 64`
    have hne : 64 * (min p.at2.cursors.length p.dcur.length / 8) ≠ x + 64 := fun e ↦
      absurd ((cond_nev hc.1).mp (by
        show E.load 0 256 8 = (Sym.bin .add .W64 (.lit 64) (.var 71)).eval E
        rw [l256, e71, e])) (by decide)
    have hxe2 : x + 128 ≤ 64 * (min p.at2.cursors.length p.dcur.length / 8) := by omega
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm loopA_stores.1 loopA_stores.2.2.2.1
    have hσ : ∀ q ∈ wVecA_σ0, 45 ≤ q.1 := by decide
    have g71' : (gOf wVecA_σ0 E 71).toNat = x + 64 := by
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.vars 71)).toNat = _
      rw [Trace.add_apply, show E.vars 71 = g 71 from rfl, g71x, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    have hLA' : LoopA c s t yp p n j es' bl own tb lines (gOf wVecA_σ0 E 71).toNat
        (gOf wVecA_σ0 E) st'.data :=
      LoopA.next hLA hxs hk' hso' hnew (by omega) (by omega) rfl rfl
        fun wd' wc' a' w1 w2 w3 ↦ ⟨by
          show BinOp.apply .add .W64 (E.load 0 (256 + 8) 8) (gOf wVecA_σ0 E 71) = _
          rw [frame_load hb0 w1, ofNat_toNat' wd', Trace.add_apply,
            ofNat_toNat' (gOf wVecA_σ0 E 71)],
        by
          show BinOp.apply .add .W64 (E.load 0 (480 + 8) 8) (gOf wVecA_σ0 E 71) = _
          rw [frame_load hb0 w2, ofNat_toNat' wc', Trace.add_apply,
            ofNat_toNat' (gOf wVecA_σ0 E 71)],
        by
          show BinOp.apply .add .W64 (E.load 0 (128 + 8) 8) (gOf wVecA_σ0 E 71) = _
          rw [frame_load hb0 w3, ofNat_toNat' a', Trace.add_apply,
            ofNat_toNat' (gOf wVecA_σ0 E 71)]⟩
    -- `omega` sees `E` and its unfolding, and `Sym.eval` of a ghost, as different atoms
    have _g71a : (gOf wVecA_σ0 (cVecA.envAt c.k g st.data) 71).toNat = x + 64 := g71'
    have _g71b : ((Sym.var 71).eval (cVecA.envAt c.k (gOf wVecA_σ0 (cVecA.envAt c.k g st.data))
        st'.data)).toNat = x + 64 := g71'
    exact kV _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopA_next (B := cVecA) (X := .var 71) (sz := 64)
      hL hg hA hm rfl hpc hσ wVecA_edges.1 (hcv loopA_cov.1) (by decide) (by omega)
      (ofNat_toNat' _).symm hLA' ⟨hLA', h8, by omega, by omega, hm.df.trans hdf⟩)
      (by rw [g71', hx])
  · -- `2317` (`cSteps`): `nn = 8 ⌊nn / 8⌋` and the vector loop's end reached
    have e1 : min p.at2.cursors.length p.dcur.length =
        8 * (min p.at2.cursors.length p.dcur.length / 8) :=
      ofNat_inj64 hn64 (by omega) (l232.symm.trans (((cond_eqv hc.1).mpr rfl).trans l960))
    have e2 : 64 * (min p.at2.cursors.length p.dcur.length / 8) = x + 64 :=
      ofNat_inj64 (by omega) (by omega) (l256.symm.trans (((cond_nev hc.2.1).mpr rfl).trans e71))
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm loopA_stores.2.1 loopA_stores.2.2.2.2.1
    obtain ⟨σ'', a', hH', hAE, hlo', hoff', h176', h50'⟩ :=
      hLA.final hL hxs hk' hso' hnew (by omega) (by omega)
    exact kS _ st' (hg.of_gOf (fun q hq ↦ by cases hq) fun _ ↦ rfl)
      (steps_next hL hg hA hm hpc wVecA_edges.2.1 (hcv loopA_cov.2.1) h176'
        (stepsP_of hH' hAE hlo' hoff' h50' (hm.df.trans hdf)))
  · -- `2306` (`cOneA`): the vector loop's end reached, `nn` not a multiple of `8`
    have hne1 : min p.at2.cursors.length p.dcur.length ≠
        8 * (min p.at2.cursors.length p.dcur.length / 8) := fun e ↦
      absurd ((cond_eqv hc.1).mp (l232.trans ((congrArg (BitVec.ofNat 64) e).trans l960.symm)))
        (by decide)
    have e2 : 64 * (min p.at2.cursors.length p.dcur.length / 8) = x + 64 :=
      ofNat_inj64 (by omega) (by omega) (l256.symm.trans (((cond_nev hc.2.1).mpr rfl).trans e71))
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm loopA_stores.2.1 loopA_stores.2.2.2.2.1
    have hσ : ∀ q ∈ wVecA_σ1, 45 ≤ q.1 := by decide
    have g72' : (gOf wVecA_σ1 E 72).toNat = 8 * (min p.at2.cursors.length p.dcur.length / 8) := by
      show (E.load 0 960 8).toNat = _
      rw [l960, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLA' : LoopA c s t yp p n j es' bl own tb lines (8 * (gOf wVecA_σ1 E 72).toNat)
        (gOf wVecA_σ1 E) st'.data :=
      LoopA.next hLA hxs hk' hso' hnew (by omega) (by omega) rfl rfl
        fun wd' wc' a' w1 w2 w3 ↦ ⟨by
          show BinOp.apply .add .W64 (E.load 0 (256 + 8) 8)
            (BinOp.apply .mul .W64 (gOf wVecA_σ1 E 72) (BitVec.ofNat 64 8)) = _
          rw [frame_load hb0 w1, ofNat_toNat' wd', mul8_eval, Trace.add_apply],
        by
          show BinOp.apply .add .W64 (E.load 0 (480 + 8) 8)
            (BinOp.apply .mul .W64 (gOf wVecA_σ1 E 72) (BitVec.ofNat 64 8)) = _
          rw [frame_load hb0 w2, ofNat_toNat' wc', mul8_eval, Trace.add_apply],
        by
          show BinOp.apply .add .W64 (E.load 0 (128 + 8) 8)
            (BinOp.apply .mul .W64 (gOf wVecA_σ1 E 72) (BitVec.ofNat 64 8)) = _
          rw [frame_load hb0 w3, ofNat_toNat' a', mul8_eval, Trace.add_apply]⟩
    -- `omega` sees `E` and its unfolding, and `Sym.eval` of a ghost, as different atoms
    have _g72a : (gOf wVecA_σ1 (cVecA.envAt c.k g st.data) 72).toNat =
        8 * (min p.at2.cursors.length p.dcur.length / 8) := g72'
    have _g72b : ((Sym.var 72).eval (cOneA.envAt c.k (gOf wVecA_σ1 (cVecA.envAt c.k g st.data))
        st'.data)).toNat = 8 * (min p.at2.cursors.length p.dcur.length / 8) := g72'
    exact kO _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopA_next (B := cOneA) (X := x8 (.var 72))
      (sz := 8) hL hg hA hm rfl hpc hσ wVecA_edges.2.2 (hcv loopA_cov.2.2.1) (by decide)
      (by omega) (mul8_eval _) hLA' ⟨hLA', by omega, hm.df.trans hdf⟩)

/-! ## The scalar loop -/

/-- **`wOneA`'s step** from `cOneA` (`OneAP`, entry `i`): entry `i` stored (`oneA`), then `cOneA`
at `i + 1` (`kO`) while below `nn`, else `cSteps` (`kS`). -/
theorem oneA_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneA
      (OneAP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop}
    (kO : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneA (OneAP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → (g' 72).toNat = (g 72).toNat + 1 → Eventually (step1 Host.exe) R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := cOneA.envAt c.k g st.data
  obtain ⟨hLA, hlt, hdf⟩ := hA.p
  obtain ⟨i, hi⟩ : ∃ i, (g 72).toNat = i := ⟨_, rfl⟩
  rw [hi] at hLA hlt
  have g72i : g 72 = BitVec.ofNat 64 i := by rw [← hi, ofNat_toNat']
  have h50 : g 50 = BitVec.ofNat 64 (bnd n c.threads j) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h50, -⟩ := hLA
    exact h50
  obtain ⟨_σ', a, wd, wc, -, hH, -, -, -, h256, h480, g46, g47, g48⟩ := hLA.now hL
  obtain ⟨hn60, h224, -⟩ := hH.setup
  have hn64 : min p.at2.cursors.length p.dcur.length < 2 ^ 64 := by omega
  have hR : cOneA.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8), (g 47, 8), (g 48, 8)] :=
    hg.regions 2306 ((.rax, .var 72) :: headRegs) hw [outR, (46, 8), (47, 8), (48, 8)]
      [outAl, (winAt 256 (x8 (.var 72)), 14, 0), (winAt 480 (x8 (.var 72)), 15, 0),
        (winAt 128 (x8 (.var 72)), 16, 0)] [14, 15] [] [] 0 [] [] []
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb14 : E.base 14 = g 46 :=
    Env.base_eq (n := 8) (show (cOneA.regions g)[14]? = _ by rw [hR]; rfl)
  have hb15 : E.base 15 = g 47 :=
    Env.base_eq (n := 8) (show (cOneA.regions g)[15]? = _ by rw [hR]; rfl)
  have h16 : E.regions[16]? = some (g 48, 8) := show (cOneA.regions g)[16]? = _ by rw [hR]; rfl
  have hnwA : NoWrap a (8 * min p.at2.cursors.length p.dcur.length) :=
    hH.objs.1.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hxs : 8 * i + 8 ≤ 8 * min p.at2.cursors.length p.dcur.length := by omega
  have hnw48 : NoWrap (g 48) 8 := by rw [g48]; exact noWrap_win hnwA (by decide) hxs
  have hwOut : ∀ q, InLim E [(16, 0, 8)] q → Out c q := fun q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := InRange.exists (inLim_single h16 hnw48 hq)
    rw [g48, addr_add]
    exact hH.out_A hL (inRange_off0 (by omega))
  have l232 : E.load 0 232 8 = BitVec.ofNat 64 (min p.at2.cursors.length p.dcur.length) :=
    frame_load hb0 h224
  have e72 : (Sym.bin .add .W64 (.var 72) (.lit 1)).eval E = BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (E.vars 72) (BitVec.ofNat 64 1) = _
    rw [Trace.add_apply, show E.vars 72 = g 72 from rfl, g72i, ← BitVec.ofNat_add]
  -- the leaf's store (both leaves share their state `wOneA.S0`)
  have hleaf : ∀ st' : MachineState, Match E wOneA.S0 st'.data →
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ ∃ u < 8, q = g 48 + BitVec.ofNat 64 u) ∧
      ∀ u < 1, WordAt st'.data.dmem (g 48 + BitVec.ofNat 64 (8 * u)) 8
        ((p.start (bnd n c.threads j)).cursors.getD (8 * i / 8 + u) 0) := by
    intro st' hm
    refine ⟨hm.kept_ro hA.wf, (hm.sameOutside_within hA.wf loopA_stores.2.2.2.2.2).mono
      fun q hq ↦ InRange.exists (inLim_single h16 hnw48 hq), fun u hu ↦ ?_⟩
    obtain rfl : u = 0 := by omega
    have hwd := ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
      (hm.bytesAt_write h16 (o := 0) (v := oneA) (show 0 + 8 ≤ 8 by decide) fun k hk ↦ by
        rw [Nat.zero_add]
        exact loopA_stores.2.2.1 k hk)
    rw [oneA_eval] at hwd
    rw [Nat.mul_zero, Nat.add_zero, show 8 * i / 8 = i by omega]
    exact store_entry (E := E) hH h256 h480 (o := 0) (show 8 * i + 0 = 8 * i by omega) hlt
      (hb14.trans g46) (hb15.trans g47) h50 hwd
  have hcv : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState},
      (cOneA.dirty ++ Serial.writable).all (covered σ [] cOneA B) = true →
      ∀ a, InLim E (cOneA.dirty ++ (Serial.writable ++ [(16, 0, 8)])) a ∨ NoH g a →
        InLim (B.envAt c.k (gOf σ E) st'.data) B.dirty a ∨ NoH (gOf σ E) a ∨ Out c a :=
    fun hck ↦ cov_win (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False)
      (fun _ _ ↦ rfl) hck (fun _ h ↦ h) a (.inl h)).resolve_right id) hwOut
  refine At2.walkB hp hA wOneA ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2306` again: `nn ≠ i + 1`
    have hne : min p.at2.cursors.length p.dcur.length ≠ i + 1 := fun e ↦
      absurd ((cond_nev hc.1).mp (l232.trans ((congrArg (BitVec.ofNat 64) e).trans e72.symm)))
        (by decide)
    obtain ⟨hk', hso', hnew⟩ := hleaf st' hm
    have hσ : ∀ q ∈ wOneA_σ0, 45 ≤ q.1 := by decide
    have g72' : (gOf wOneA_σ0 E 72).toNat = i + 1 := by
      show ((Sym.bin .add .W64 (.var 72) (.lit 1)).eval E).toNat = _
      rw [e72, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLA' : LoopA c s t yp p n j es' bl own tb lines (8 * (gOf wOneA_σ0 E 72).toNat)
        (gOf wOneA_σ0 E) st'.data :=
      LoopA.next hLA hxs hk' hso' hnew (by omega) (by omega) rfl rfl
        fun wd' wc' a' w1 w2 w3 ↦ ⟨by
          show BinOp.apply .add .W64 (E.load 0 (256 + 8) 8)
            (BinOp.apply .mul .W64 (gOf wOneA_σ0 E 72) (BitVec.ofNat 64 8)) = _
          rw [frame_load hb0 w1, ofNat_toNat' wd', mul8_eval, Trace.add_apply],
        by
          show BinOp.apply .add .W64 (E.load 0 (480 + 8) 8)
            (BinOp.apply .mul .W64 (gOf wOneA_σ0 E 72) (BitVec.ofNat 64 8)) = _
          rw [frame_load hb0 w2, ofNat_toNat' wc', mul8_eval, Trace.add_apply],
        by
          show BinOp.apply .add .W64 (E.load 0 (128 + 8) 8)
            (BinOp.apply .mul .W64 (gOf wOneA_σ0 E 72) (BitVec.ofNat 64 8)) = _
          rw [frame_load hb0 w3, ofNat_toNat' a', mul8_eval, Trace.add_apply]⟩
    -- `omega` sees `E` and its unfolding, and `Sym.eval` of a ghost, as different atoms
    have _g72a : (gOf wOneA_σ0 (cOneA.envAt c.k g st.data) 72).toNat = i + 1 := g72'
    have _g72b : ((Sym.var 72).eval (cOneA.envAt c.k (gOf wOneA_σ0 (cOneA.envAt c.k g st.data))
        st'.data)).toNat = i + 1 := g72'
    exact kO _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopA_next (B := cOneA) (X := x8 (.var 72))
      (sz := 8) hL hg hA hm rfl hpc hσ wOneA_edges.1 (hcv loopA_cov.2.2.2.1) (by decide)
      (by omega) (mul8_eval _) hLA' ⟨hLA', by omega, hm.df.trans hdf⟩) (by rw [g72', hi])
  · -- `2317` (`cSteps`): `nn = i + 1`, all entries filled
    have e : min p.at2.cursors.length p.dcur.length = i + 1 :=
      ofNat_inj64 hn64 (by omega) (l232.symm.trans (((cond_nev hc.1).mpr rfl).trans e72))
    obtain ⟨hk', hso', hnew⟩ := hleaf st' hm
    obtain ⟨σ'', a', hH', hAE, hlo', hoff', h176', h50'⟩ :=
      hLA.final hL hxs hk' hso' hnew (by omega) (by omega)
    exact kS _ st' (hg.of_gOf (fun q hq ↦ by cases hq) fun _ ↦ rfl)
      (steps_next hL hg hA hm hpc wOneA_edges.2 (hcv loopA_cov.2.2.2.2) h176'
        (stepsP_of hH' hAE hlo' hoff' h50' (hm.df.trans hdf)))

/-! ## The loops to `cSteps` -/

/-- **The scalar loop reaches `cSteps`**, by its remaining entries `r`. -/
theorem oneA_loop [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {R : MachineState → Prop}
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) (g : Nat → BitVec 64) (st : MachineState), BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneA (OneAP c s t yp p n j es' bl own tb lines)
        g st c.rel → min p.at2.cursors.length p.dcur.length - (g 72).toNat = r →
      Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero =>
    intro g st _ hA hr
    obtain ⟨-, hlt, -⟩ := hA.p
    omega
  | succ r ih =>
    intro g st hg hA hr
    exact oneA_step hp hL hg hA (fun g' st' hg' hB he ↦ ih g' st' hg' hB (by omega)) kS

/-- **The vector loop reaches `cSteps`** (directly or through the scalar loop), by its remaining
blocks of eight entries `r`. -/
theorem vecA_loop [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {R : MachineState → Prop}
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) (g : Nat → BitVec 64) (st : MachineState), BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecA (VecAP c s t yp p n j es' bl own tb lines)
        g st c.rel → (g 71).toNat + 64 * r = 64 * (min p.at2.cursors.length p.dcur.length / 8) →
      Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero =>
    intro g st _ hA hr
    obtain ⟨-, -, -, hxe, -⟩ := hA.p
    omega
  | succ r ih =>
    intro g st hg hA hr
    exact vecA_step hp hL hg hA (fun g' st' hg' hB he ↦ ih g' st' hg' hB (by omega))
      (fun g' st' hg' hB ↦ oneA_loop hp hL kS _ g' st' hg' hB rfl) kS

/-- **From `cAllocA` to `cSteps`**: `end.cursors` into `A`, or a stop on a null `A` (`hR`). -/
theorem allocA_toSteps [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA
      (HeadAP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kS : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps (StepsP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  allocA_loops hp hL hg hA hR
    (fun g' st' hg' hB ↦ vecA_loop hp hL kS
      ((64 * (min p.at2.cursors.length p.dcur.length / 8) - (g' 71).toNat) / 64) g' st' hg' hB
      (by obtain ⟨-, -, hx64, hxe, -⟩ := hB.p; omega))
    (fun g' st' hg' hB ↦ oneA_loop hp hL kS _ g' st' hg' hB rfl)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
