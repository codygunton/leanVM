module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Calls
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Env
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Inv

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): a copy's end

- `GSt.keep`: a machine on its segment (`GSt`) holds the entry's frame bytes but the calls'
  return slot and the result's;
- `GSt.gWords`: the words the walks know, on a machine on its segment at a cut;
- `GSt.toEnd`: a machine on its segment at the join or the miss, RSP `R`, the copy's registers
  kept, is `GLogEnd`;
- `post_of`, `post_none`: `Post` from the model's result, the logarithm `e` below the bound `b` at
  the join and else at the miss, or none at the miss.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (window_iff frame_byte)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

public section

variable [Host] {z : HCtx} {l : Loc} {σ : RtState} {h : SegHdrs} {s : SegMem GPow}
  {tb : Option GPowHdr} {m : MachineData}

/-- **A frame byte but the calls' return slot and the result's is the entry's.** -/
theorem GSt.keep (H : HFrame z) (hS : GSt z l σ h s tb m) {p : BitVec 64}
    (hp : InRange (frameReg z.R).1 (frameReg z.R).2 p) (hn : ¬ InRange (z.R - 8#64) 8 p)
    (hb : ¬ l.Bytes z p) : m.dmem.get? p = z.m0.dmem.get? p := by
  refine frame_kept H.on.held H.frame hS.step hp fun hw ↦ hw.elim (fun hsc ↦ ?_) hb
  -- The callees' stack lies below `R`, the frame from `R - 8`: only the return slot is both.
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  obtain ⟨-, -, w3⟩ := window_iff (p := p) hT1 hT2
  unfold scratch at hsc
  rw [H.rsp, show z.R - BitVec.ofNat 64 (z.S + 8) = z.R - 8#64 - BitVec.ofNat 64 z.S by
    rw [BitVec.ofNat_add]; bv_omega] at hsc
  have hb := w3.mp hsc
  have e8 : (z.R - 8#64).toNat = z.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hnw8 : NoWrap (z.R - 8#64) 8 := by unfold NoWrap; rw [e8]; omega
  have hf := frame_ge H hp
  exact hn ((ProverX64V3Clmul.Runtime.inRange_iff hnw8).mpr ⟨e8 ▸ hf, by rw [e8]; omega⟩)

/-- **A copy's end**: the machine on its segment as `s'`, RSP `R`, the direction flag clear, the
copy's registers as at the entry. -/
theorem GSt.toEnd (H : HFrame z) {cp : Copy} (hS : GSt z cp.dst σ h s tb m) (hr : rspOf m = z.R)
    (hdf : m.df = false) (hsv : ∀ r ∈ cp.kept, reg m r = reg z.m0 r) : GLogEnd z cp s m where
  rsp := hr
  df := hdf
  saved := hsv
  keep _ hp hn hb := hS.keep H hp hn hb
  step := ⟨σ, h, tb, hS.step.mono fun _ hp ↦
    hp.imp (fun hp ↦ Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)) id⟩

/-- **The 8 bytes at `R + o`, `o + 8 ≤ 8` or `496 ≤ o`, are none of the result's.** -/
theorem LocOk.not_word (H : HFrame z) (hl : LocOk z l) {o : Nat} (ho : o + 16 ≤ 2808)
    (h : o = 0 ∨ 496 ≤ o) {p : BitVec 64} (hp : InRange (z.R + BitVec.ofNat 64 o) 8 p) :
    ¬ l.Bytes z p := fun hb ↦ by
  obtain ⟨hnw, e, -⟩ := FrameAddress.frame_sub H (j := o + 8) (n := 8) (by omega)
    (by show o + 8 + 8 ≤ 2808; omega) (by decide)
  rw [Nat.add_sub_cancel] at hnw e
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e] at hp
  have h8 : 8 ≤ z.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  have := hl.bytes H hb
  omega

/-- **A frame word at `R + o`** (`o + 8` within the frame past `R`) of a memory that agrees with
the entry's on the frame but the calls' return slot and the result's bytes, none of the word's. -/
theorem frameWord_of_agree (H : HFrame z) {o v : Nat} (ho : o + 16 ≤ frameRegBytes)
    (hb : ∀ p, InRange (z.R + BitVec.ofNat 64 o) 8 p → ¬ l.Bytes z p)
    (hag : ∀ p, InRange (frameReg z.R).1 (frameReg z.R).2 p → ¬ InRange (z.R - 8#64) 8 p →
      ¬ l.Bytes z p → m.dmem.get? p = z.m0.dmem.get? p)
    (hw : WordAt z.m0.dmem (z.R + BitVec.ofNat 64 o) 8 v) :
    WordAt m.dmem (z.R + BitVec.ofNat 64 o) 8 v := by
  obtain ⟨hnw, e, hfr⟩ := FrameAddress.frame_sub H (j := o + 8) (n := 8) (by omega) (by omega)
    (by decide)
  rw [show o + 8 - 8 = o by omega] at hnw e hfr
  have h8 : 8 ≤ z.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  have e8 : (z.R - 8#64).toNat = z.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  have hnw8 : NoWrap (z.R - 8#64) 8 := by unfold NoWrap; rw [e8]; have := hnw; unfold NoWrap at this; omega
  refine hw.of_agree fun i hi ↦ ?_
  have hin : InRange (z.R + BitVec.ofNat 64 o) 8 (z.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    simp only [InRange]
    rw [show z.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (z.R + BitVec.ofNat 64 o) =
      BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
    omega
  refine hag _ (hfr _ hin) (fun hr ↦ ?_) (hb _ hin)
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw8, e8] at hr
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e] at hin
  omega

/-- **A frame word at `R + o`** (`o + 8` within the frame past `R`, none of the result's bytes) is
the entry's. -/
theorem GSt.frameWord (H : HFrame z) (hS : GSt z l σ h s tb m) {o v : Nat}
    (ho : o + 16 ≤ frameRegBytes) (hb : ∀ p, InRange (z.R + BitVec.ofNat 64 o) 8 p → ¬ l.Bytes z p)
    (hw : WordAt z.m0.dmem (z.R + BitVec.ofNat 64 o) 8 v) :
    WordAt m.dmem (z.R + BitVec.ofNat 64 o) 8 v :=
  frameWord_of_agree H ho hb (fun _ hp hn hb' ↦ hS.keep H hp hn hb') hw

/-- **The words the walks know**, at a cut's machine on its segment. -/
theorem GSt.gWords (H : HFrame z) (hl : LocOk z l) (hw0 : GWords z z.m0.dmem)
    (hS : GSt z l σ h s tb m) (hr : rspOf m = z.R) (hdf : m.df = false) : GWords z m.dmem :=
  ⟨by
    have := hS.frameWord H (o := 0) (by decide) (fun _ ↦ hl.not_word H (by decide) (.inl rfl))
      (by rw [BitVec.add_zero]; exact hw0.seg)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this,
   hS.frameWord H (o := 496) (by decide) (fun _ ↦ hl.not_word H (by decide) (.inr le_rfl))
     hw0.cache,
   (hS.on H hl hr hdf).held.full.g⟩

end

/-! ## `Post` from the model -/

public section

variable [Host] {E : RunCfg} {k : Nat} {z : HCtx} {cp : Copy} {x : K} {b e : Nat} {s' : SegMem GPow}
  {st : MachineState}

/-- **The logarithm `e`**, `g_log_below` leaving `s'`: at the join below the bound, else at the
miss. -/
theorem post_of (hg : z.s.gLogBelow x b = (if e < b then some e else none, s'))
    (hjoin : e < b → st.pc = Host.addrOf (k + cp.join) ∧ cp.dst.Res z st.data e)
    (hmiss : ¬ e < b → st.pc = Host.addrOf (k + cp.miss)) (hE : GLogEnd z cp s' st.data) :
    Post E k cp z x b st := by
  by_cases he : e < b
  · simp only [he, ↓reduceIte] at hg
    exact .inl ⟨(hjoin he).1, e, s', hg, (hjoin he).2, hE⟩
  · simp only [he, ↓reduceIte] at hg
    exact .inr (.inl ⟨hmiss he, by rw [hg], by rw [hg]; exact hE⟩)

/-- **No logarithm**, `g_log_below` leaving `s'`: at the miss. -/
theorem post_none (hg : z.s.gLogBelow x b = (none, s'))
    (hpc : st.pc = Host.addrOf (k + cp.miss)) (hE : GLogEnd z cp s' st.data) :
    Post E k cp z x b st :=
  .inr (.inl ⟨hpc, by rw [hg], by rw [hg]; exact hE⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
