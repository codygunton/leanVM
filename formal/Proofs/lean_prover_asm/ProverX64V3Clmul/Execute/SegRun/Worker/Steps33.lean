module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps32
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutCalls

/-!
# The segment worker (x86-64): the out complete, kept or dropped (nodes 33, 39)

The leaf after the segment's copy copies the Keccak steps' `Vec` (frame 96) to frame 1448
(`ok_lanes`, `lanes_copy`): the out at frame 888 is then the walk's objects' image (`out_full`), an
out (`objs_out`) owning the walk's blocks (`heap_move`, `out_objs`).

- `mc2_step` (33): not abandoned, to `someO`; abandoned, `drop_glue::<Out>` of it, to `dropOk`;
- `mcE2_step` (39): an error's or `Ok(false)`'s out dropped, to `dropE`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable segOut segMachine)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## The walk's output -/

section
variable [GPowTable T] [SharedGPowTable T]

/-- An abandoned `Ok(true)` has no output. -/
theorem segOut_aband {plan : Plan} {y : WalkState T × SegOut} (h : y.2.2.1.abandoned = true) :
    (segOut (segMachine plan) (.ok (true, y))).map (·.2) = none := by
  obtain ⟨s, g⟩ := y
  change g.2.1.abandoned = _ at h
  simp [segOut, segMachine, h]

/-- A kept `Ok(true)` outputs its state. -/
theorem segOut_kept {plan : Plan} {y : WalkState T × SegOut} (h : y.2.2.1.abandoned = false) :
    (segOut (segMachine plan) (.ok (true, y))).map (·.2) = some y.2 := by
  obtain ⟨s, g⟩ := y
  change g.2.1.abandoned = _ at h
  simp [segOut, segMachine, h]

/-- An error or `Ok(false)` has no output. -/
theorem segOut_ne {plan : Plan} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    (h : ∀ y', r ≠ .ok (true, y')) : (segOut (segMachine plan) r).map (·.2) = none := by
  rcases r with e | ⟨b, y'⟩
  · rfl
  · cases b
    · rfl
    · exact absurd rfl (h y')

end

/-! ## The frame's ranges -/

section
variable [Kraken.Labels] {c : Call T}

/-- A frame byte in a leaf's ranges of region 0 lies in one of them. -/
theorem inLim_fb (he : c.Entry) {E : Env} (h0 : E.regions[0]? = some (c.fr.base, frameSize + 8))
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q.1 = 0) {o : Nat} (ho : o < frameSize + 8)
    (h : InLim E lim (c.fb o)) : ∃ q ∈ lim, q.2.1 ≤ o ∧ o < q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hlim q hq, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [he.fb_toNat ho] at h1 h2
  exact ⟨q, hq, by omega, by omega⟩

/-- A leaf's ranges of region 0 within the frame's first `frameSize` bytes are frame writes. -/
theorem inLim_frame (he : c.Entry) {E : Env}
    (h0 : E.regions[0]? = some (c.fr.base, frameSize + 8))
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameSize) {a : BitVec 64}
    (h : InLim E lim a) : InRange c.fr.base frameSize a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq1, hq2⟩ := hlim q hq
  rw [hq1, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have hq2' : q.2.2 ≤ 2096 := hq2
  rw [inRange_iff (by simp only [frameSize]; omega)]
  omega

end

/-! ## The Keccak steps' `Vec` copied, the out complete -/

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] in
/-- **The Keccak steps' `Vec` copied** by a leaf whose writes `ok_lanes` gives: frame 1448 on
holds frame 96 on. -/
theorem lanes_copy {A : Cut2} {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hw : ∀ i < 24, findWrite 0 (1448 + i) S.mem = some (.load 0 (96 + 8 * (i / 8)) 8, i % 8)) :
    ∀ i < 24, st1.data.dmem.get? (c.fb (1448 + i)) = st.data.dmem.get? (c.fb (96 + i)) := by
  intro i hi
  rw [hm.mem 0 _ _ h0 (1448 + i) (by simp only [frameSize]; omega)]
  unfold memByte
  rw [hw i hi]
  simp only [Sym.eval]
  rw [byteOf_load (by omega) (le_refl 8), Env.base_eq h0,
    show 96 + 8 * (i / 8) + i % 8 = 96 + i by omega]
  have hmap := hA.wf.mapped 0 _ _ h0 (96 + i) (by simp only [frameSize]; omega)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmap
  show some ((st.data.dmem.get? (c.fb (96 + i))).getD 0) = st.data.dmem.get? (c.fb (96 + i))
  rw [show st.data.dmem.get? (c.fb (96 + i)) = some v from hv]
  rfl

/-- **The out complete at frame 888** after the leaf that copies the Keccak steps' `Vec`, its other
writes (`lim`) off the walk's objects and the out's first 560 bytes: the output path's facts, the
out's 584 bytes the walk's objects' image. -/
theorem out_full (he : c.Entry) {A : Cut2} {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st)
    (h0 : (A.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true) (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameSize)
    (hlim' : ∀ q ∈ lim, q.2.2 ≤ 96 ∨ 1448 ≤ q.2.1)
    (hw : ∀ i < 24, findWrite 0 (1448 + i) S.mem = some (.load 0 (96 + 8 * (i / 8)) 8, i % 8))
    {cc : Nat} {r : Except ExecError (Bool × (WalkState T × SegOut))} {y : WalkState T × SegOut}
    {bo eb xb : List Region} {dw : DataMem} (hout : OutAt' c g cc r y bo eb xb dw st.data)
    (hbx : ∀ b ∈ bo ++ eb, b ∈ xb) (himg : Img c st.data.dmem dw c.outF 0 560) :
    OutAt' c g cc r y bo eb xb dw st1.data ∧ Img c st1.data.dmem dw c.outF 0 584 := by
  have hs := hm.sameOutside_within hA.wf hW
  have hl0 : ∀ q ∈ lim, q.1 = 0 := fun q hq ↦ (hlim q hq).1
  have hsrc : ∀ i < outBytes, ¬InLim (A.envAt k g st.data) lim (c.src i) := fun i hi h ↦ by
    rw [c.src_eq] at h
    have := srcOff_lt hi
    obtain ⟨q, hq, h1, h2⟩ := inLim_fb he h0 hl0 (by simp only [frameSize]; omega) h
    have := hlim' q hq
    omega
  refine ⟨hout.frame he (d1 := st1.data) hbx (hm.kept_ro hA.wf) hs
    (fun q h ↦ FrameW.of_frame (inLim_frame he h0 hlim h)) hsrc (hm.df.trans hout.seg.df)
    (fun _ _ ↦ rfl) hout.walked.res, fun i _ hi ↦ ?_⟩
  by_cases h560 : i < 560
  · rw [hs _ fun h ↦ by
      rw [outF_eq] at h
      obtain ⟨q, hq, h1, h2⟩ := inLim_fb he h0 hl0 (by simp only [frameSize]; omega) h
      have := hlim' q hq
      have := (hlim q hq).2
      simp only [frameSize] at this
      omega]
    exact himg i (Nat.zero_le _) h560
  · rw [outF_eq, show 888 + i = 1448 + (i - 560) by omega, lanes_copy hA h0 hm hw _ (by omega),
      ← hout.src i hi, c.src_eq]
    simp only [srcOff, show ¬i < 288 by omega, show ¬i < 560 by omega, ↓reduceIte]

/-- **The out at frame 888 is an out** (`objs_out`) owning the walk's blocks (`heap_move`). -/
theorem out_objs (he : c.Entry) {g : Nat → BitVec 64} {cc : Nat}
    {r : Except ExecError (Bool × (WalkState T × SegOut))} {y : WalkState T × SegOut}
    {bo eb xb : List Region} {dw : DataMem} {d : MachineData}
    (hout : OutAt' c g cc r y bo eb xb dw d) (himg : Img c d.dmem dw c.outF 0 584) :
    (∃ x, OutAt d.dmem c.outF x y.2) ∧
      c.K.Heap d.dmem c.outF (c.outF + 288#64) (c.outF + 560#64) y.2.1 y.2.2.1 y.2.2.2 bo := by
  obtain ⟨⟨hs, es, hc, pcs, hrun, -, -⟩, ⟨x, hseg⟩, ⟨hl, hlanes⟩, hheap, -, -⟩ := hout.walked.objs
  have h1 : ∀ i < runBytes, d.dmem.get? (c.outF + BitVec.ofNat 64 i) =
      dw.get? (c.runF + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := himg i (Nat.zero_le _) (by unfold runBytes at hi; omega)
    have hi' : i < 288 := by unfold runBytes at hi; omega
    simpa only [Call.src, hi', ↓reduceIte] using this
  have h2 : ∀ i < segBytes, d.dmem.get? (c.outF + 288#64 + BitVec.ofNat 64 i) =
      dw.get? (c.segF + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := himg (288 + i) (Nat.zero_le _) (by unfold segBytes at hi; omega)
    have hi' : 288 + i < 560 := by unfold segBytes at hi; omega
    simp only [Call.src, show ¬288 + i < 288 by omega, hi', ↓reduceIte,
      show 288 + i - 288 = i by omega] at this
    rw [show c.outF + 288#64 + BitVec.ofNat 64 i = c.outF + BitVec.ofNat 64 (288 + i) from
      addr_add _ _ _]
    exact this
  have h3 : ∀ i < 24, d.dmem.get? (c.outF + 560#64 + BitVec.ofNat 64 i) =
      dw.get? (c.lanesF + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := himg (560 + i) (Nat.zero_le _) (by omega)
    simp only [Call.src, show ¬560 + i < 288 by omega, show ¬560 + i < 560 by omega, ↓reduceIte,
      show 560 + i - 560 = i by omega] at this
    rw [show c.outF + 560#64 + BitVec.ofNat 64 i = c.outF + BitVec.ofNat 64 (560 + i) from
      addr_add _ _ _]
    exact this
  have hk : ∀ p, InRegions bo p ∨ c.K.reads p → d.dmem.get? p = dw.get? p := fun p hp ↦
    hout.keep p (hp.imp_left fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_append_left _ hb, h⟩)
  have hro : ∀ p, InRegions c.K.ro p → d.dmem.get? p = dw.get? p := fun p hp ↦ by
    obtain ⟨-, -, -, -, σ', bl, hmid⟩ := hout.seg
    rw [hmid.same_ro hout.seg.hi (kitRo_safe he hp), hout.walked.ro p hp]
  exact ⟨c.K.objs_out dw d.dmem c.runF c.segF c.lanesF c.outF y.2.1 y.2.2.1 y.2.2.2 bo hs es hc
      pcs x hl hheap hrun hseg hlanes h1 h2 h3 hk hro,
    c.K.heap_move dw d.dmem c.runF c.segF c.lanesF c.outF (c.outF + 288#64) (c.outF + 560#64)
      y.2.1 y.2.2.1 y.2.2.2 bo hheap h1 h2 h3 (fun p hp ↦ hk p (.inl hp)) hro⟩

/-! ## The steps -/

/-- **The out complete** (`mc2`, node 33): kept, to `someO`; abandoned, dropped, to `dropOk`. -/
theorem mc2_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hdrop : OutDropE ρ c.K c.rt c.S) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 33) mc2 (Pmc2 c) g st) : Goal k ρ c 33 g st := by
  obtain ⟨-, -, -, -, ok4, ok5, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, r0, r1, -⟩ := ok_outs_regs
  obtain ⟨hl0, hl1, -⟩ := ok_lanes
  obtain ⟨cc, cb, r, y, bo, dw, hout, hpost, rfl, hab, himg⟩ := hA.p
  set E := mc2.envAt k g st.data with hE
  have h0 := region0 (B := mc2) rfl hA
  have hbx : ∀ b ∈ bo ++ [], b ∈ bo ++ cb := fun b hb ↦ List.mem_append_left _ (by simpa using hb)
  have hcond : ∀ {b : Bool}, (SBool.not (.cmp .eq .W8 (.var 163) (.lit 1))).eval E = b →
      y.2.2.1.abandoned = !b := fun {b} h ↦ by
    subst h
    simp only [SBool.eval, CmpOp.apply, Sym.eval]
    rw [show E.vars 163 = g 163 from rfl, hab]
    rcases Bool.eq_false_or_eq_true y.2.2.1.abandoned with h | h <;> rw [h] <;> decide
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wMc2 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- kept: to `someO`
    have hW : writesWithin wMc2.S0 lanesLim = true := by
      simp only [edgeL, Bool.and_eq_true] at ok4; exact edgeOk2_within ok4.1
    obtain ⟨hout1, himg1⟩ := out_full he hA h0 hm hW (by decide) (by decide) hl0 hout hbx himg
    have hna : y.2.2.1.abandoned = false := by rw [hcond hc.1]; rfl
    exact .done _ (.inr ⟨34, _, seg_nextN (B := someO) (j' := 34) (P' := PsomeO c) hA hm hpc ok4 rfl rfl rfl (hout.seg.gh.keep fun _ _ ↦ rfl)
      hpost.n hpost.nlt ⟨cc, cb, .ok (true, y), y, bo, dw, hout1, hpost, rfl, hna, himg1⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩)
  · -- abandoned: dropped, to `dropOk`
    have hW : writesWithin wMc2.S1 (retLim ++ lanesLim) = true := by
      simp only [callL, callOk2, Bool.and_eq_true] at ok5; exact ok5.1.1.1.1.1.2
    obtain ⟨hout1, himg1⟩ := out_full he hA h0 hm hW (by decide) (by decide) hl1 hout hbx himg
    obtain ⟨hob, hheap⟩ := out_objs he hout1 himg1
    have ha : y.2.2.1.abandoned = true := by rw [hcond hc.1]; rfl
    refine (drop_call (B := dropOk) he hρ hdrop hA rfl rfl rfl rfl rfl hm hpc ok5
      (fun a h ↦ inLim_frame he h0 (by decide) h) r0 r1 hout.seg hout.seg.gh hpost.n hpost.nlt
      hob hheap (P' := PdropOk c) (j' := 36) fun st2 hseg2 ↦
        ⟨cc, cb, .ok (true, y), y, hseg2, hpost,
          ⟨hout.walked.walk, hout.walked.res, segOut_aband ha⟩⟩).monoR fun st2 h ↦ h.elim
      (fun h ↦ .inr ⟨36, _, h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl⟩) fun h ↦ .inl (.inr h)

/-- **An error's or `Ok(false)`'s out dropped** (`mcE2`, node 39): to `dropE`. -/
theorem mcE2_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hdrop : OutDropE ρ c.K c.rt c.S) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 39) mcE2 (PmcE2 c) g st) : Goal k ρ c 39 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ok13, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r0, r1, -⟩ :=
    ok_outs_regs
  obtain ⟨-, -, hl2⟩ := ok_lanes
  obtain ⟨cc, cb, r, y, bo, eb, dw, hout, hpost, hne, himg⟩ := hA.p
  have h0 := region0 (B := mcE2) rfl hA
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wMcE2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hW : writesWithin wMcE2.S0 (retLim ++ lanesLim) = true := by
    simp only [callL, callOk2, Bool.and_eq_true] at ok13; exact ok13.1.1.1.1.1.2
  obtain ⟨hout1, himg1⟩ := out_full he hA h0 hm hW (by decide) (by decide) hl2 hout
    (fun b hb ↦ List.mem_append_left _ hb) himg
  obtain ⟨hob, hheap⟩ := out_objs he hout1 himg1
  have hseg : InSeg c g cc (bo ++ (eb ++ cb)) (cellsOf y) st.data := by
    rw [← List.append_assoc]; exact hout.seg
  refine (drop_call (B := dropE) he hρ hdrop hA rfl rfl rfl rfl rfl hm hpc ok13
    (fun a h ↦ inLim_frame he h0 (by decide) h) r0 r1 hseg hout.seg.gh hpost.n hpost.nlt
    hob hheap (P' := Pdrop c) (j' := 40) fun st2 hseg2 ↦
      ⟨cc, cb, r, y, eb, hseg2, hpost,
        ⟨hout.walked.walk, hout.walked.res, segOut_ne hne⟩⟩).monoR fun st2 h ↦ h.elim
    (fun h ↦ .inr ⟨40, _, h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl⟩) fun h ↦ .inl (.inr h)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
