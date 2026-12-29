module

public import ProverAsm.Model.Segments.LoopsDet
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FailRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalfDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.OutDrop
import ProverAsm.Heavy

/-!
# From the joined segments to the first merge, or to the return with `Ok(false)` (x86-64)

`ran_head` joins `Merge.ran_next` (2131 to 2241 or 4355) with `Fail.run` (4355 to 4843): from the end of the segments' dispatch (`AtRan`) the
run reaches the merge of output `0` (`MergeHead`), or, some segment having failed, the epilogue with `Ok(false)` written, or a failed allocation
ends the process.

`AtRet` alone holds the result of some run of the model. The model has one result (`Loops.det`), and after a failed dispatch it is `ok none`
(`Failed.loops`), so the result's words are those of `Ok(false)` (`AtRet.okFalse`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut LinksBy Loops RunSegs segMachine segmentCount execDriver reach)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts failed_dispatch)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (body_of_ready)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- **After a failed dispatch the model's run from the entry ends with `Ok(false)`.** -/
theorem Failed.loops [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (h : Failed c p n yp)
    (hP : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)) : c.Run' c.x0 (.ok none) := by
  obtain ⟨v, hP, hy⟩ := hP
  refine hP.cont _ (Loops.abort hP.walk (body_of_ready hP.prep (d := none) ?_))
  rw [← hy]
  exact failed_dispatch h

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **The result's words at the epilogue are those of `Ok(false)`** where the model's run ends so: the `Ok` niche, then the byte `0`. -/
theorem AtRet.okFalse (h : AtRet c st) (hr : c.Run' c.x0 (.ok none)) :
    WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 0 := by
  obtain ⟨_, _, _, _, hR, -⟩ := h
  obtain ⟨r, hr', hm⟩ := hR.run
  obtain rfl : r = .ok none := Loops.det hr' hr
  obtain ⟨-, -, h1, h2⟩ := hm
  exact ⟨h1, h2⟩

/-- **From the joined segments (2131) to the merge of output `0` (2241), or to the epilogue (4843) with `Ok(false)`**, or to a failed allocation.

- `hlk`: the links' lists at the pass's head `s` are within its steps. `AtRan` does not give it: it is the loop head's.
- `hk`, `hpin`: the caller chooses what the merge carries (`ObPin`); its `links` holds.
- `hsi`, `hls`: the pool there, and the links' table's static group, beside `AtRan`.
- `hL`, `hpre`, `hdc`: the call's layout, its entry's facts, and the counts that a merged dispatch keeps.
- `hfree`, `hcpy`, `hout`, `hdrop`: the callees, on the call's stack. -/
theorem ran_head [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame))
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hk : ObPin.links) (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hls : ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ MergeHead c s t yp p n 0 es' bl own σ tb st' ∨
      (Failed c p n yp ∧ AtRet c st' ∧ WordAt st'.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st'.data.dmem (c.res + 8#64) 1 0)) st := by
  obtain ⟨hR, hbx, ⟨ob, pg, obl, hS, hK, hC⟩, hcb⟩ := h
  have hF : ∀ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      Fits s'.1 s'.2.1 gs := fun s' gs hr ↦ by
    simpa using fits_of_countsBy (j := 0) (segs := segmentCount n c.threads) ⟨hcb, hlk⟩ hR.pass hr rfl
  refine (ran_next hL (headInWalk hp hL) (headInDrop hp hL (outDropSpec hout _ _)) hR hbx hS hK hF hC
    (hpin ob hK.keep.outVec.2) hsi fun _ ↦ hls).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨-, h1⟩ | ⟨own', σ', -, h1⟩
  · exact .done _ (.inl h1)
  · exact .done _ (.inr (.inl h1))
  · exact (h1.run hp hL hpre hfree hcpy hdrop hdc hk).mono fun _ h2 ↦
      .inr (.inr ⟨h1.failed, h2, h2.okFalse (h1.failed.loops h1.pass)⟩)

end

#guard_axioms ran_head

end ProverX64V3Clmul.Execute.SegRun.Top
