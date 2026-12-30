module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FailRun
import ProverAsm.Heavy

/-!
# From the joined segments to `finish`, or to the epilogue with `Ok(false)` (x86-64)

`ran_ends`: from the end of the segments' dispatch (`AtRan`, 2131), whatever the segments and the merge do:

- every output merged: `finish`'s entry (`AtFin`, 3625), with the pool's site and the links' table's static group (`LinksStatic`);
- the model's dispatch failed (`Failed`): the error of a conflict is dropped, the outputs are dropped, and
  `segments::run` is at its epilogue with `Ok(false)` written (`AtRet`);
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

/-- **From the joined segments (2131) to `finish` (3625), or to `segments::run`'s epilogue (4843) with `Ok(false)`.** -/
theorem ran_ends [I : ObPin] (L : MergeLib c.rt (c.S + walkFrame)) (hp : NativeRustcX64.Placed code c.k) (E : EntryFacts c)
    (hpre : EntryPre c) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) (hdc : DispatchCounts c)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧
        SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
          (∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → ObPin.holds ob) ∧
            ExecOnce.LinksStatic st'.data.dmem c.ma) ∨
      (Failed c p n yp ∧ AtRet c st') ∨
      FailStop (Failed c p n yp ∧ ¬ WalkMem.BareKit c.K) st') st := by
  let _ : ObPin := ⟨I.holds, True⟩
  refine (ran_atFin (L.callees hp E) (L.writes hp E) h hlk hpin hsi fun _ ↦ hls).bind fun st1 h1 ↦ ?_
  rcases h1 with (h1 | ⟨_, _, _, _, hF⟩) | ⟨bl', own', σ', tb', hs, hA, hsi', hp', hl⟩
  · exact .done _ (.inr (.inr h1))
  · exact (hF.run hp E.layout hpre L.free L.memcpy hdrop hdc trivial).mono fun _ h2 ↦ .inr (.inl ⟨hF.failed, h2⟩)
  · exact .done _ (.inl ⟨bl', own', σ', tb', hs, hA, hsi', hp', hl trivial⟩)

end

#guard_axioms ran_ends

end ProverX64V3Clmul.Execute.SegRun.Top
