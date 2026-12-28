module

public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy

/-!
# `walk::<Segment>`'s hints: an error exit's body across frame writes

`AllocDyn` calls `ExecError::new` with its result at `528`, `192` or `848(%rsp)`, then copies the
error to `848(%rsp)` before its error exit 9896. The exit's body (`ErrBodyS`) holds after the call;
the copy writes frame bytes only.

- `opStep_of_body`: the body's step is an `OpStep` with the error's blocks as its new rows, so
  `FrameOk.of_opStep` gives the frame at the body's machine;
- `ErrBodyS.of_frameW`: the body where memory changed only in frame bytes;
- `ErrAt.copy`: an error copied byte for byte.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame.mono isNone_of_kept not_isNone_of_isSome apart_of_pairwise)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (frame_byte)

public section

variable [Kraken.Labels] {c : HCtx}

/-- **The body's step as an `OpStep`**, the error's blocks its new rows. -/
theorem opStep_of_body {s' : SegMem GPow} {m : MachineData} {σ' : RtState} {h' : SegHdrs}
    {tb' : Option GPowHdr} {eb : List Region}
    (hF : ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σ'
      (fun p ↦ SegW c.sa c.h c.s.seg c.pg c.n p ∨ TableMem tb' p ∨ c.W p)
      (InRegions c.h.blocks) c.m0 m)
    (hH : SegHeld σ' m.dmem c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb') (hg : s'.mem.g = c.s.mem.g)
    (hts : TableStep c.tb tb') (hls : LiveSwap c.σ σ' c.h.blocks (h'.blocks ++ tableNew c.tb tb' ++ eb))
    (hhd : ∀ b ∈ h'.blocks ++ eb,
      b ∈ c.h.blocks ∨ Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2)
    (hth : ∀ b ∈ tableNew c.tb tb', Handed (c.S + 8) c.σ σ' (InRegions c.h.blocks) c.m0 m b.1 b.2)
    (hem : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls c.h)
    (hfr : ∀ b ∈ eb, b ∉ h'.blocks ++ tableNew c.tb tb') (hhk : HoleKept c.m0 m) :
    OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W []
      σ' h' s' tb' eb c.m0 m := by
  have hlive : ∀ b, b ∈ h'.blocks ++ tableNew c.tb tb' ++ eb → b ∈ σ'.live :=
    fun b hb ↦ (hls b).2 (.inr hb)
  refine ⟨hF.mono (fun p hp ↦ hp.imp_right fun h ↦ h.imp_right .inl) (fun p hp ↦ .inl hp), hH,
    hg, hts, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, hem, fun b hb r hr ↦ ?_, hhk⟩
  · rw [hls b]
    simp only [List.append_nil, List.mem_append]
    tauto
  · rcases hhd b hb with h | h
    · exact .inl (by simpa using h)
    · exact .inr (h.mono_gift fun _ h ↦ .inl h)
  · exact (hth b hb).mono_gift fun _ h ↦ .inl h
  · have hbl := hlive b (List.mem_append_right _ hb)
    have hrl := hlive r (List.mem_append_left _ hr)
    exact apart_of_pairwise hF.2.2.1.2.1 hbl hrl fun he ↦ hfr b hb (he ▸ hr)

end

public section

variable [Host] {c : HCtx}

/-- **The body where memory changed only in frame bytes** `Y`. -/
theorem ErrBodyS.of_frameW (H : HFrame c) {s' : SegMem GPow}
    {Res Res' : List Region → MachineData → Prop} {m1 m2 : MachineData}
    (hb : ErrBodyS c s' Res m1) {Y : BitVec 64 → Prop}
    (hY : ∀ p, Y p → InRange (frameReg c.R).1 (frameReg c.R).2 p) (hk : Kept m1.dmem m2.dmem)
    (he : ∀ p, ¬ Y p → m2.dmem.get? p = m1.dmem.get? p)
    (hres : ∀ eb, Res eb m1 → Res' eb m2) : ErrBodyS c s' Res' m2 := by
  obtain ⟨σ', h', tb', eb, hF, hH, hg, hts, hls, hhd, hth, hem, hfr, hhk, hres1⟩ := hb
  have hop := opStep_of_body hF hH hg.1 hts hls hhd hth hem hfr hhk
  -- The frame at the body's machine: its footprint is apart from the frame.
  have hFO := (FrameOk.of_opStep H.on H.frame H.lookupsOff hop (fun _ _ h ↦ not_inRegions_nil h)
    fun _ _ h ↦ not_inRegions_nil h).1
  have hnoY : ∀ p, Y p → ¬ σ'.own p := fun p hp ho ↦ by
    obtain ⟨hmp, hno, hnb⟩ := frame_byte H (hY p hp)
    rcases hF.2.2.2.2.1 p ho with h | h | h
    · exact hno h
    · exact not_isNone_of_isSome hmp h
    · exact hnb h
  obtain ⟨hk0, hinv, hla, hso, hown, hgs⟩ := hF
  refine ⟨σ', h', tb', eb, ⟨fun p hp h ↦ hk p (hk0 p hp h), c.rt.inv_frame σ' _ _ hinv fun p ho ↦ he p fun hy ↦
      hnoY p hy ho, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ ?_, hown,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := Y) hgs.1 (fun p hp ↦ he p hp)
        (fun l hl i hi hy ↦ H.frame.got l hl i hi (hY _ hy)), hgs.2⟩,
    hH.agree hk fun p hp ↦ he p fun hy ↦ foot_not_frame hH hFO hp (hY p hy), hg, hts, hls,
    fun b hb ↦ (hhd b hb).imp_right fun hd ↦ ⟨fun i hi ↦ hk _ (hd.1 i hi), hd.2⟩,
    fun b hb ↦ ⟨fun i hi ↦ hk _ ((hth b hb).1 i hi), (hth b hb).2⟩, hem, hfr,
    hhk.trans (HoleKept.of_sameOutside (R := Y) he fun p hp ↦ hk0 _ (fun h ↦ h.elim (frame_byte H (hY p hp)).2.1 (frame_byte H (hY p hp)).2.2) (frame_byte H (hY p hp)).1),
    hres eb hres1⟩
  by_cases hy : Y p
  · exact absurd (.inr (.inl (.inr (.inr (.inr (hY p hy)))))) hp
  · exact (he p hy).trans (hso p hp)

omit [Host] in
/-- **An error copied** byte for byte owns the same blocks. -/
theorem ErrAt.copy {d d' : DataMem} {a a' : BitVec 64} {eb : List Region} (h : ErrAt d a eb)
    (hc : ∀ i < errBytes, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ErrAt d' a' eb := by
  obtain ⟨cap, ptr, tg, cap', ptr', h1, h2, h3, h4, h5, h6, h7⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a' + BitVec.ofNat 64 o) n v := fun hle hw ↦
    WalkMem.wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have h1' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact h1)
  rw [h0] at h1'
  exact ⟨cap, ptr, tg, cap', ptr', h1', h2, cp (o := 8) (by decide) h3,
    cp (o := 24) (by decide) h4, fun h ↦ (h5 h).imp (cp (o := 32) (by decide))
      (cp (o := 40) (by decide)), h6, h7⟩

end

end ProverX64V3Clmul.Execute.SegWalk
