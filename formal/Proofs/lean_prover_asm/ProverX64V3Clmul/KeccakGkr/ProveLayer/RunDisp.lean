module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCalls
public import ProverX64V3Clmul.Trace.Append.Body.XDropWay

/-!
# A dispatch of `prove_layer` (x86-64)

`LRun.dispatch`: the run across a dispatch, of the function's own or of a callee as `eq_table`. It writes the bytes that the dispatch may write (`X.W`) and, if the job writes the run's blocks, these; it gives
back the workers' scratch lines and has new ones; it may hand out new blocks.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks claimBlocks psAt_keep eq_add_of_inRange not_unm_of_isSome psBlocks_pos inRange_of_lt ne_line)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift inRange_first)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- A byte of one of the workers' scratch lines. -/
def LineB (c : LCall) (lines : Nat → BitVec 64 × Nat) (q : BitVec 64) : Prop := ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

end

public section

variable [Kraken.Labels] {c : LCall} {lines lines' : Nat → BitVec 64 × Nat} {bl nb : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData}

/-- The threads that have started since the entry. -/
theorem LRun.started (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) : c.X.Started c.m0.dmem d.dmem := .of_since (h.since hT) he.disp.thr

/-- **The run across a dispatch**, whose own code and callees run on the stack bytes `Z`: any but the frame's from `16` on. -/
theorem LRun.dispatchZ (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {r : Nat} (hr : rspOf d = c.l + BitVec.ofNat 64 r) (hdf : d.df = false) {Z W E : BitVec 64 → Prop} (hZ : ∀ q, Z q → skipK.Stk c.dc q ∧ ∀ j < 74480, 16 ≤ j → q ≠ c.l + BitVec.ofNat 64 j)
    {dr : List (Nat × Nat)} (hF : Skip.Frame c.rt σc σ2 (fun q ↦ Z q ∨ W q) (LineB c lines) d d') (hr' : rspOf d' = c.l + 16#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp) (hlow : (0, 16) ∈ dr)
    (hW : ∀ q, W q → InDr c dr q ∨ c.X.W lines d.dmem q ∨ E q) (hE : ∀ q, E q → Ours c bl q)
    (hkeep : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live) (hdisp : DispAt c.X σ2 lines' d'.dmem)
    (hnew : ∀ q, LineB c lines' q → Born σc d.dmem q ∨ c.X.W lines d.dmem q)
    (hsi : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ2 lines' d'.dmem)
    (hnl : ∀ b ∈ σ2.live, b ∈ σc.live ∨ (∀ q, InRange b.1 b.2 q → Born σc d.dmem q ∨ LineB c lines q) ∨ ∃ i < c.X.T, b = lineBlock (lines' i))
    (hnb : ∀ b ∈ nb, b ∈ σ2.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc d.dmem q ∨ LineB c lines q) ∧ ¬LineB c lines' q)
    (hap : nb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines' (nb ++ bl) sp' pf' pv σ2 d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (LineB c lines) fun q ↦ c.X.W lines d.dmem q ∨ E q) dr d σ2 d' := by
  have hfr := he.frameOk.1
  have hf := hF.base
  have hfc : ∀ q, c.X.Fixed d'.dmem q → c.X.Fixed d.dmem q := fun _ ↦ Disp.fixed_since fun hT ↦ .of_since (hsi hT) h.disp.thr
  have hfix : ∀ q, c.X.Fixed d.dmem q → c.X.Shared lines d.dmem q := fun q hq ↦ Disp.shared_iff.mpr (.inl hq)
  have hwS : ∀ q, c.X.W lines d.dmem q → c.X.Shared lines d.dmem q := fun q hq ↦ .inl hq
  have hcurS : ∀ q, LineB c lines q → c.X.Shared lines d.dmem q := fun q hq ↦ .inl (.inr (.inr hq))
  have hcur : ∀ q, LineB c lines q → Prov c q := fun q ⟨i, hi, hin⟩ ↦ h.linesFrom i hi q hin
  -- The bytes that the dispatch may write: the entry's pool memory and `IN_TASK`, or a current line.
  have hWsplit : ∀ q, c.X.W lines d.dmem q → c.X.W c.lines c.m0.dmem q ∨ LineB c lines q := fun q hq ↦ by
    rcases Disp.W_since (h.started he) hq with hq | hq | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inr hq
  -- A shared byte now is a fixed one, or a new line's.
  have hsh' : ∀ q, c.X.Shared lines' d'.dmem q → c.X.Shared lines d.dmem q ∨ LineB c lines' q := fun q hq ↦
    (Disp.shared_iff.mp hq).imp_left fun hq ↦ hfix q (hfc q hq)
  -- A new line's byte: the runtime's or unmapped at the call, or a current line's.
  have hnew' : ∀ q, LineB c lines' q → Born σc d.dmem q ∨ LineB c lines q := fun q ⟨i, hi, hq⟩ ↦ by
    by_cases hT : 2 ≤ c.X.T
    · rcases (hsi hT).lines i hi q hq with (h' | h' | h') | ⟨_, hb, _⟩
      · exact .inl (.inl h')
      · exact .inl (.inr h')
      · exact .inr h'
      · exact absurd hb List.not_mem_nil
    rcases hnew q ⟨i, hi, hq⟩ with h' | h'
    · exact .inl h'
    · rcases Disp.shared_iff.mp (hwS q h') with hfx | hl
      · exact absurd ((Disp.fixed_congr (fun h ↦ absurd h hT) q).mpr hfx) (hdisp.linesApart i hi q hq)
      · exact .inr hl
  have hnewP : ∀ q, LineB c lines' q → Prov c q := fun q hq ↦ (hnew' q hq).elim h.born (hcur q)
  -- What is off the shared bytes and is none that the runtime could hand out is off the new shared bytes.
  have off' : ∀ q, ¬c.X.Shared lines d.dmem q → ¬Born σc d.dmem q → ¬c.X.Shared lines' d'.dmem q := fun q h1 h2 hs ↦
    (hsh' q hs).elim h1 fun hl ↦ (hnew' q hl).elim h2 fun hl ↦ h1 (hcurS q hl)
  have hbS : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → ¬c.X.Shared lines d.dmem q ∧ ¬Born σc d.dmem q := fun b hb q hq ↦ ⟨(h.blOff b hb q hq).1, h.live_off (h.blocks b hb).1 hq⟩
  have hblL : ∀ b ∈ bl, ∀ i < c.X.T, b ≠ lineBlock (lines i) := fun b hb ↦ ne_line (h.blocks b hb).2.1 (hbS b hb b.1 (inRange_first (h.blocks b hb).2.1)).1
  have hstk : ∀ q, scratchRet c.m0 c.N q ∨ InRange c.ps psSize q ∨ InRegions (hT c pv).blocks q ∨ InRegions c.rs q → ¬Born σc d.dmem q := fun q hq ↦
    h.fix_off he (hq.imp_right fun hq ↦ hq.elim (fun h ↦ .inl (.inl h)) fun hq ↦ hq.elim (fun h ↦ .inl (.inr h)) .inr)
  -- Where the dispatch writes, or what it takes.
  have hWo : ∀ q, (Z q ∨ W q) → scratch c.m0 c.N q ∨ c.X.W lines d.dmem q ∨ Ours c bl q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (he.stk_scratch (hZ q hq).1)
    · rcases hW q hq with ⟨_, _, j, hj, _, _, rfl⟩ | hq | hq
      · exact .inl (he.stk_scratch (hfr.frame_stack hj))
      · exact .inr (.inl hq)
      · exact .inr (.inr (hE q hq))
  refine ⟨⟨Frame.drop_gift (Frame.drop_born ((h.frame.trans hf).mono (W' := fun q ↦ Wr c q ∨ Prov c q) (fun q hq ↦ ?_) fun _ h ↦ h) fun q hq ↦ ?_) fun q hq ↦ hcur q hq,
      ?_, h.hole.trans hF.hole, fun b hb hpos h1 h2 ↦ ?_, fun b hb hnb' q hq ↦ ?_, fun b hb ↦ ?_, List.pairwise_append.mpr ⟨hap, h.blApart, fun a ha b hb ↦ ?_⟩, fun b hb q hq ↦ ?_, hdisp,
      fun i hi q hq ↦ hnewP q ⟨i, hi, hq⟩, fun q hq ↦ off' q (h.stackX q hq) (hstk q hq), ?_, h.pvFrom, fun hT ↦ ?_⟩, ?_⟩
  · rcases hq with hq | hq
    · exact .inl hq
    · rcases hWo q hq with hq | hq | hq | ⟨b, hb, hq⟩
      · exact .inl (.inl hq)
      · exact (hWsplit q hq).elim (fun h ↦ .inl (.inr (.inr (.inr (.inr h))))) fun h ↦ .inr (hcur q h)
      · exact .inl (.inr (hq.elim .inl fun h ↦ .inr (.inl h)))
      · exact .inr ((h.blocks b hb).2.2 q hq)
  · exact hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inl h)))
  · -- the return address
    refine (ProverAsm.Commit.X64.Keep.retOf_congr (x := { d' with regs := c.m0.regs }) (y := { d with regs := c.m0.regs }) rfl fun i hi ↦ hf.2.2.2.1 _ fun hp ↦ ?_).trans h.ret
    obtain ⟨h1, h2⟩ := he.ret_byte hi
    rcases hp with hp | hp | hp | hp
    · exact h.fix_off he (.inl h1) (.inl hp)
    · rcases hWo _ hp with h' | h' | h' | ⟨b, hb, h'⟩
      · exact h2 h'
      · exact h.stackX _ (.inl h1) (hwS _ h')
      · exact (he.rsOff _ (out_rs h')).1 h1
      · exact (h.block_off he hb h').1 h1
    · exact h.stackX _ (.inl h1) (hcurS _ hp)
    · exact h.fix_off he (.inl h1) (.inr hp)
  · -- a block of the entry
    exact hkeep b (h.keep b hb hpos h1 h2) hpos fun i hi e ↦ he.live_notProv hb h1 h2 (inRange_first hpos) (hcur _ ⟨i, hi, by rw [← e]; exact inRange_first hpos⟩)
  · -- a new live block
    rcases hnl b hb with h' | h' | ⟨i, hi, rfl⟩
    · exact h.newLive b h' hnb' q hq
    · exact (h' q hq).elim h.born (hcur q)
    · exact hnewP q ⟨i, hi, hq⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact ⟨(hnb b hb).1, (hnb b hb).2.1, fun q hq ↦ ((hnb b hb).2.2 q hq).1.elim h.born (hcur q)⟩
    · exact ⟨hkeep b (h.blocks b hb).1 (h.blocks b hb).2.1 (hblL b hb), (h.blocks b hb).2⟩
  · refine ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes (hnb a ha).2.1 (h.blocks b hb).2.1 fun i hi hin ↦ ?_
    exact ((hnb a ha).2.2 _ hin).1.elim (hbS b hb _ (inRange_of_lt _ hi)).2 fun hl ↦ (hbS b hb _ (inRange_of_lt _ hi)).1 (hcurS _ hl)
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2⟩ := (hnb b hb).2.2 q hq
      refine ⟨fun hs ↦ ?_, (he.prov_off (h1.elim h.born (hcur q))).2.1, fun hq' ↦ h1.elim (hstk q (.inr (.inr (.inl hq')))) fun hl ↦ h.stackX q (.inr (.inr (.inl hq'))) (hcurS q hl)⟩
      rcases Disp.shared_iff.mp hs with hs | hs
      · rcases h1 with h1 | ⟨i, hi, h1⟩
        · exact h.shared_off (hfix q (hfc q hs)) h1
        · exact h.disp.linesApart i hi q h1 (hfc q hs)
      · exact h2 hs
    · exact ⟨off' q (hbS b hb q hq).1 (hbS b hb q hq).2, (h.blOff b hb q hq).2⟩
  · -- the transcript
    refine psAt_keep h.ps hf.2.2.2.1 (fun q hq ↦ ?_) fun b hb ↦ hkeep b (h.psLive b hb) (psBlocks_pos hb)
      (ne_line (psBlocks_pos hb) (h.stackX b.1 (.inr (.inr (.inl ⟨b, hb, inRange_first (psBlocks_pos hb)⟩)))))
    have key : ¬PsB c pv q := by
      have hsx : c.X.Shared lines d.dmem q → ¬PsB c pv q := fun hs hp ↦ h.stackX q (.inr (hp.imp_right .inl)) hs
      have hbo : Born σc d.dmem q → ¬PsB c pv q := fun hb hp ↦ h.fix_off he (.inr (.inl hp)) hb
      rcases hq with hq | hq | hq | hq
      · exact hbo (.inl hq)
      · rcases hWo q hq with hq | hq | hq | ⟨b, hb, hq⟩
        · exact h.obj_ps he (.inl (scratch_ret hq))
        · exact hsx (hwS q hq)
        · exact h.obj_ps he (.inr (out_rs hq))
        · exact fun hp ↦ hp.elim (h.blOff b hb q hq).2.1 (h.blOff b hb q hq).2.2
      · exact hsx (hcurS q hq)
      · exact hbo (.inr hq)
    exact ⟨fun h1 ↦ key (.inl h1), fun h1 ↦ key (.inr h1)⟩
  · exact ProverX64V3Clmul.Trace.Append.Body.CallSince.trans' (h.since hT) (hsi hT) fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  · have L := h.lst he hr hdf
    have offS : ∀ q, c.X.Shared lines d.dmem q → ¬skipK.Stk c.dc q := fun q hq hs ↦ h.stackX q (.inl (he.stk_ret hs)) hq
    refine ((L.more hlow).sub (X' := KeepBut c σc d.dmem (LineB c lines) fun q ↦ c.X.W lines d.dmem q ∨ E q) fun q hq ↦ hq.1).callZ (D := fun q ↦ c.X.W lines d.dmem q ∨ E q) hF hr' hdf' hbp' hZ
      (fun q hq ↦ hq.imp_right (hW q)) (fun q hq ↦ ⟨fun hX ↦ hX.2.2 hq, hq.elim (fun hq ↦ offS q (hwS q hq)) fun hq hs ↦ ?_⟩) fun q hq ↦ ⟨fun hX ↦ hX.2.1 hq, offS q (hcurS q hq)⟩
    have hs := he.stk_ret hs
    exact (hE q hq).elim (fun hq ↦ (he.rsOff q (out_rs hq)).1 hs) fun ⟨b, hb, hq⟩ ↦ (h.block_off he hb hq).1 hs

/-- **The run across a dispatch.** -/
theorem LRun.dispatch (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {W E : BitVec 64 → Prop}
    {dr : List (Nat × Nat)} (hF : Skip.Frame c.rt σc σ2 (fun q ↦ scratch d Si q ∨ W q) (LineB c lines) d d') (hr' : rspOf d' = rspOf d + 8#64) (hdf' : d'.df = false) (hbp' : reg d' .rbp = reg d .rbp) (hlow : (0, 16) ∈ dr)
    (hW : ∀ q, W q → InDr c dr q ∨ c.X.W lines d.dmem q ∨ E q) (hE : ∀ q, E q → Ours c bl q)
    (hkeep : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live) (hdisp : DispAt c.X σ2 lines' d'.dmem)
    (hnew : ∀ q, LineB c lines' q → Born σc d.dmem q ∨ c.X.W lines d.dmem q)
    (hsi : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ2 lines' d'.dmem)
    (hnl : ∀ b ∈ σ2.live, b ∈ σc.live ∨ b ∈ nb ∨ ∃ i < c.X.T, b = lineBlock (lines' i))
    (hnb : ∀ b ∈ nb, b ∈ σ2.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc d.dmem q ∨ LineB c lines q) ∧ ¬LineB c lines' q)
    (hap : nb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines' (nb ++ bl) sp' pf' pv σ2 d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (LineB c lines) fun q ↦ c.X.W lines d.dmem q ∨ E q) dr d σ2 d' := by
  obtain ⟨-, -, hSi'⟩ := h.callPre he hr hdf hSi
  have hfr := he.frameOk.1
  refine h.dispatchZ he (r := 8) hr hdf (fun q hq ↦ ⟨scratchRet_stk hfr hr hSi' (scratch_ret hq), fun j hj h1 e ↦ ?_⟩) hF (by rw [hr', hr]; exact Prove.add_add_ofNat c.l 8 8) hdf' hbp' hlow hW hE hkeep hdisp hnew hsi
    (fun b hb ↦ (hnl b hb).imp_right fun h' ↦ h'.imp_left fun h' q hq ↦ ((hnb b h').2.2 q hq).1) hnb hap
  exact (h.lst he (r := 8) hr hdf).offScratch hSi' h1 hj (e ▸ scratch_ret hq)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.dispatch
