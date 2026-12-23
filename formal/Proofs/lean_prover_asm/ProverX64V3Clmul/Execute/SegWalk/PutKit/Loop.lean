module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a loop of copies

The six bit and limb handlers run a copy of `put` once per iteration of a loop (`PutEach`). Each
iteration is a piece (`PCtx`) whose context is the handler's at the loop's head: the runtime,
tables and machine after the iterations so far, the head's machine as the entry.

- `HCtx.at`: the handler's context `c` with the runtime, the tables, the machine and the entry
  machine replaced;
- `HFrame.at`: a step from the handler's entry to the head (RSP `R`) gives the head's `HFrame`;
- `PutStep.of_stepped`: an iteration's `put`, stepped from the head, is one more write of the
  loop (`PutEach.PutStep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg putEachSeg_succ putEachSeg_own)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The handler's context at a later machine** `m`: `c`'s with the runtime `σ'`, the tables
`h'`, the machine `s'` and `TABLE` `tb'`. -/
def _root_.ProverX64V3Clmul.Execute.SegWalk.HCtx.at (c : HCtx) (σ' : RtState) (h' : SegHdrs)
    (s' : SegMem GPow) (tb' : Option GPowHdr) (m : MachineData) : HCtx :=
  { c with σ := σ', h := h', s := s', tb := tb', m0 := m }

end

public section

variable [Host] {c : HCtx} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
  {tb' : Option GPowHdr} {m : MachineData}

/-- **The frame at a later machine**: a step from the handler's entry to `m`, RSP `R`, the
direction flag clear. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.HFrame.at (H : HFrame c)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m) (hr : rspOf m = c.R) (hdf : m.df = false) : HFrame (c.at σ' h' s' tb' m) where
  rsp := hr
  on := H.on.of_step hs (hr.trans H.rsp.symm) hdf fun _ h ↦ W_ro H h
  align := H.align
  frame := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  lookupsOff := (FrameOk.of_step H.on H.frame H.lookupsOff hs).2

/-- **One more write of the loop**: at the head `m` (RSP `R`) after `j` writes, an iteration whose
piece `X` has the head's context and steps to `m'` with `put(b + j, f j)` writing only the frame
ranges `fr`, is the head after `j + 1` writes. -/
theorem PutStep.of_stepped (H : HFrame c) {s1 : SegMem GPow} {b : Nat} {f : Nat → E} {j : Nat}
    (hown : s1.seg.own = c.s.seg.own)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
      (putEachSeg s1 b f j) tb' c.m0 m) (hr : rspOf m = c.R) (X : PCtx)
    (hX : X.d = c.at σ' h' (putEachSeg s1 b f j) tb' m) {fr : List (Nat × Nat)}
    (hfr : FrIn X fr) {m' : MachineData}
    (hst : Stepped X fr ((putEachSeg s1 b f j).put (b + j) (f j)) (fun _ ↦ True) m') :
    PutStep c s1 b f (j + 1) m' := by
  rcases X with ⟨d, t, v, ex⟩
  dsimp only at hX hfr hst
  subst hX
  obtain ⟨σ2, h2, tb2, hs2, -⟩ := hst
  have hsr : rspOf m = rspOf c.m0 := hr.trans H.rsp.symm
  refine ⟨σ2, h2, tb2, ?_⟩
  rw [putEachSeg_succ]
  refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 ((putEachSeg_own j).trans hown)
    fun p hp hn ↦ absurd (by unfold scratchRet at hp ⊢; rwa [hsr]) hn).mono fun p hp ↦ ?_
  rcases hp with hp | hp | hp | ⟨q, hq, hin⟩
  · exact hp
  · left
    unfold scratchRet at hp ⊢
    rwa [← hsr]
  · exact .inr (slot_frame (X := ⟨c, t, v, ex⟩) H hp)
  · exact .inr (hfr q hq p hin)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
