module

public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.Glue

/-!
# `walk::<Segment>`'s hints: a piece's end lifted to the handler's entry

A handler runs pieces one after the other (`GetKit`'s observe, `GLog`'s `g_log_below`, the
allocation path at 4242), each stated over a context at its own entry: the handler's context `c`
with the machine stepped so far (`HCtx.after`). Its writes (`W_after`) are the handler's when RSP
is the loop's. `HandlerNext.of_step`: a piece's next hint, after a step from the handler's entry,
is the handler's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The handler's context after a step** to the runtime `σ'`, the tables `h'`, the machine `s'`,
`TABLE` `tb'`, at the machine `m`. -/
def HCtx.after (c : HCtx) (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c with σ := σ', h := h', s := s', tb := tb', m0 := m }

end

public section

variable [Kraken.Labels] {c : HCtx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {m1 : MachineData}

omit [Kraken.Labels] in
/-- **A later piece writes what the handler writes**, RSP the same. -/
theorem W_after (hr : rspOf m1 = rspOf c.m0) : (c.after σ1 h1 s1 tb1 m1).W = c.W := by
  funext p
  simp only [HCtx.W, HCtx.after, scratchRet, hr]

/-- **A piece's next hint is the handler's**: a step from the handler's entry to `m1` (RSP `R`,
the registers `kept` and the frame's bytes outside `fw` kept), then the piece from `m1` to its
next hint, writing in the frame only within `fw`. -/
theorem HandlerNext.of_step (H : HFrame c) {fw fw' : BitVec 64 → Prop} {kept : List Reg64}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1)
    (hr : rspOf m1 = c.R) (hown : s1.seg.own = c.s.seg.own)
    (hsaved : ∀ r ∈ kept, reg m1 r = reg c.m0 r)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw p →
      m1.dmem.get? p = c.m0.dmem.get? p)
    (hfw : ∀ p, fw' p → fw p) {s' : SegMem GPow} {m : MachineData}
    (hN : HandlerNext (c.after σ1 h1 s1 tb1 m1) fw' kept s' m) : HandlerNext c fw kept s' m := by
  have hr0 : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  obtain ⟨σ2, h2, tb2, hs2⟩ := hN.step
  rw [show (c.after σ1 h1 s1 tb1 m1).W = c.W from W_after hr0] at hs2
  refine
    { rsp := hN.rsp
      saved := fun r hr' ↦ (hN.saved r hr').trans (hsaved r hr')
      df := hN.df
      keep := fun p hp hf ↦ (hN.keep p hp fun h ↦ hf (hfw p h)).trans (hkeep p hp hf)
      step := ⟨σ2, h2, tb2, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 hown
        fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rwa [hr0]) h2).mono
        fun p hp ↦ hp.elim id id⟩ }

end

end ProverX64V3Clmul.Execute.SegWalk
