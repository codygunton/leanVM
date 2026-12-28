module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FailRun
import ProverAsm.Heavy

/-!
# From the joined segments to `finish`, or to the return with `Ok(false)` (x86-64)

`ran_ends`: from the end of the segments' dispatch (`AtRan`, 2131), whatever the segments and the merge do:

- every output merged: `finish`'s entry (`AtFin`, 3625), with the pool's site;
- the model's dispatch failed (`Failed`): the error of a conflict is dropped, the outputs are dropped, and
  `segments::run` returns `Ok(false)` to its caller (`SegRunPost`);
- a failed allocation ends the process; where the model's dispatch fails, a capacity overflow of a conflict's message
  may end it too (`FailStop`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverX64V3Clmul.Runtime (FailStop)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **From the joined segments (2131) to `finish` (3625), or to `segments::run`'s return with `Ok(false)`.** -/
theorem ran_ends (L : MergeLib c.rt (c.S + walkFrame)) (hp : NativeRustcX64.Placed code c.k) (E : EntryFacts c)
    (hpre : EntryPre c) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) (hdc : DispatchCounts c)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → c.pin ob) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧
        SiteAt c σ' tb' (bl' ++ own') st'.data.dmem ∧
          ∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → c.pin ob) ∨
      (Failed c p n yp ∧ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
        ExecOnce.SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0 st'.data) ∨
      FailStop (Failed c p n yp) st') st := by
  refine (ran_atFin (L.callees hp E) (L.writes hp E) h hlk hpin).bind fun st1 h1 ↦ ?_
  rcases h1 with (h1 | ⟨_, _, _, _, hF⟩) | h1
  · exact .done _ (.inr (.inr h1))
  · exact (hF.run hp E.layout hpre L.free L.memcpy hdrop hdc).mono fun _ h2 ↦ .inr (.inl ⟨hF.failed, h2⟩)
  · exact .done _ (.inl h1)

end

#guard_axioms ran_ends

end ProverX64V3Clmul.Execute.SegRun.Top
