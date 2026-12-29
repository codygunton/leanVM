module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.RanSeeds
import ProverAsm.Heavy

/-!
# From the joined segments to `finish`, or to the return with `Ok(false)` (x86-64)

`ran_fin`: from the end of the segments' dispatch (`AtRan`, 2131) every output is merged and `finish` is next (`AtFin`, 3625: the state from which
`Shim.P08.Append` runs), or the model's dispatch fails and `segments::run` is at its epilogue with `Ok(false)` written, or the process ends.
The second half of an output's merge (`MergeWrites`) is a premise.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverX64V3Clmul.Runtime (FailStop)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpecAbort argsFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemGrowHoleSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **From the joined segments (2131) to `finish` (3625)**, every output merged; **or to the epilogue (4843) with `Ok(false)`**, the model's dispatch
failed; or the process ends, at a failed allocation or, only where the model's dispatch fails, at a capacity overflow (`FailStop`).

The premises: the placed code and the entry's facts (`hp`, `hL`, `hpre`, `hdc`); the callees on the call's stack (`hfree` to `hdrop`); `TABLE` at the
entry (`htab`); the workers' kit shares only the plan's reads (`hks`); `hk`: what the merge carries of the links holds; `hW`: **the second half of each
output's merge**, not proved here; and for the state at 2131 `ran_head`'s: its docstring names them. -/
theorem ran_fin [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c) (hdc : DispatchCounts c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (halloc : RustAllocSpec c.rt (c.S + walkFrame))
    (hcmp : BcmpSpec (c.S + walkFrame)) (hdk : DfKept) (hargs : ArgsSpecAbort c.rt (c.S + walkFrame - argsFrame))
    (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame))
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (htab : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hks : ∀ q, c.KSreads q → c.K.reads q) (hk : ObPin.links) (hW : MergeWrites c)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hls : ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (Failed c p n yp) st' ∨
      (∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        (∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → ObPin.holds ob) ∧ ExecOnce.LinksStatic st'.data.dmem c.ma) ∨
      RetFalse c p n yp st') st := by
  have C : Callees c := {
    code := hp
    layout := hL
    alloc := halloc
    free := hfree
    bcmp := hcmp
    df := hdk
    args := hargs
    grow := hgrow
    drop := outDropSpec hout _ _
    table0 := htab
    kit := .of_reads fun q hq ↦ .inr (.inl (hks q hq)) }
  refine (ran_atFin C hW h hlk hpin hsi fun _ ↦ hls).bind fun st1 h1 ↦ ?_
  rcases h1 with (h1 | ⟨bl1, own1, σ1, tb1, h1⟩) | ⟨bl1, own1, σ1, tb1, hs, h1, h2, h3, h4⟩
  · exact .done _ (.inl h1)
  · exact (h1.retFalse hp hL hpre hfree hcpy hdrop hdc hk).mono fun _ h2 ↦ .inr (.inr h2)
  · exact .done _ (.inr (.inl ⟨bl1, own1, σ1, tb1, hs, h1, h2, h3, h4 hk⟩))

end

#guard_axioms ran_fin

end ProverX64V3Clmul.Execute.SegRun.Top
