import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
import ProverAsm.Heavy

/-!
# P.07: the statement of `ran_ends`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.P07.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegRun.Top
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

/-- **P.07: from the join (2131) to `finish`, or to the epilogue with `Ok(false)`.** The text was not fixed in advance: it repeats the landed
statement.

The row says: "Reach finish or failed merge under AtRan, LinksBy and MergeLib."

The statement covers this. The run can also end at a failed allocation (`FailStop`). It has more premises than the row names, the pool's site
(`SiteIn`) and the call's facts among them. -/
def ran_ends : Prop :=
  ∀ [Host] {c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {σ : RtState} {tb : Option GPowHdr} {st : MachineState} [ObPin], MergeLib c.rt (c.S + walkFrame) → NativeRustcX64.Placed code c.k →
    EntryFacts c → EntryPre c → DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame) → DispatchCounts c → AtRan c s t yp p n es' bl own σ tb st →
    LinksBy s → (∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob) → SiteIn c σ tb (bl ++ own) st.data.dmem →
    ExecOnce.LinksStatic st.data.dmem c.ma →
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧
        SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
          (∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → ObPin.holds ob) ∧
            ExecOnce.LinksStatic st'.data.dmem c.ma) ∨
      (Failed c p n yp ∧ AtRet c st') ∨
      FailStop (Failed c p n yp ∧ ¬ BareMerge c) st') st

theorem ran_ends_eq : Deployment.P07.Target.ran_ends = type_of% @ProverX64V3Clmul.Execute.SegRun.Top.ran_ends := rfl

theorem ran_ends_holds : Deployment.P07.Target.ran_ends := @ProverX64V3Clmul.Execute.SegRun.Top.ran_ends

end

#guard_axioms ran_ends_eq
#guard_axioms ran_ends_holds

end Deployment.P07.Target
