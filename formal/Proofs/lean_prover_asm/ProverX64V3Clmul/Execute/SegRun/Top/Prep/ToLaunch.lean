module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StopSpecs
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Keep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.OwnHeld

/-!
# `segments::run`'s dispatch's preparation (x86-64): from `Ready` to the launch

`ready_toLaunch`: part (b) (`ready_launch`) with what the dispatch keeps (`LaunchKeep`) and the pool's state at the launch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr gpowNewFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (ownFrame outBytes)
open ProverX64V3Clmul.Execute.SegRun.Top (LaunchKeep)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

public section

/-- **From `Ready` (1873) to `Launch` (2006)**, or an allocation failure's stop. At the launch: part (b)'s facts (`LaunchFacts`) from `Ready`'s
(`FxOk`), what the dispatch keeps (`LaunchKeep`), RBX the outputs' bytes, the pool's state, the bounds' pointer in the frame's word `112`. -/
theorem ready_toLaunch [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit}
    {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState} (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hown : OwnSpecA c.rt (c.S + WalkMem.walkFrame - ownFrame)) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame)) (hN : GPowNewSpecA c.rt (c.S + WalkMem.walkFrame - gpowNewFrame))
    (hR : Ready c s t yp p n es' bl own σ tb st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ (bl' own' : List Region) (σ' : RtState) (it bp ob : BitVec 64) (hm : MemHdrs) (pg : Nat → BitVec 64),
        Launch c s t yp p n es' bl' own' σ' tb st' ∧ PoolAt c σ' tb (bl' ++ own') st'.data.dmem ∧
        FxOk c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es') bl ∧
        LaunchFacts c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es') ob pg bl' own' σ' st'.data ∧
        LaunchKeep c yp p n ob pg (c.es0 ++ es') bl' own' σ' tb st'.data.dmem ∧
        reg st'.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads) ∧
        ProverAsm.Runtime.WordAt st'.data.dmem (c.R + 112#64) 8 bp.toNat) st := by
  refine (ready_launch hp hL hown hRA hcpy hN hR hP).mono fun st' h ↦ h.imp_right ?_
  rintro ⟨bl', own', σ', it, bp, ob, hm, pg, hr, hLa, hF, hsub, h112, pp, hpp, ho⟩
  obtain ⟨hK, hrb⟩ := launch_keep hL hR hr hLa hF hsub (launch_ownHeld hL hR hr hLa hF hpp ho)
  exact ⟨bl', own', σ', it, bp, ob, hm, pg, hLa, hF.pool, hr, hF, hK, hrb, h112⟩

end

#guard_axioms ready_toLaunch

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
