module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.BcmpStepDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalfPart
public import ProverX64V3Clmul.Execute.SegRun.Top.RanHead
import ProverAsm.Heavy

/-!
# From an output's merge head to its seeds' check, or to the return with `Ok(false)` (x86-64)

- `merge_seeds`: from the head of output `j`'s merge (`MergeHead`, 2241) the first checks all pass (`SeedsAt`, 2462), or one fails: the outputs are
  dropped and `segments::run` is at its epilogue with `Ok(false)` written; or a failed allocation ends the process.
- `ran_seeds`: the same for output `0` from the end of the segments' dispatch (`AtRan`, 2131), by `ran_head`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym.Cfg (At2)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **Output `j`'s first checks passed** (`cSeedsIn`, 2462), for some workers' lines and ghosts. -/
def SeedsAt [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat) (es' : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (tb : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ (lines : Nat → BitVec 64 × Nat) (it : BitVec 64) (g : Nat → BitVec 64), BaseG c it g ∧
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeedsIn (SeedsP c s t yp p n j es' bl own tb lines) g st c.rel

/-- **At the epilogue (4843) with `Ok(false)`**, the model's dispatch failed: the result's words are the `Ok` niche and the byte `0`. -/
def RetFalse [Host] (c : Ctx) (p : Prediction Arg) (n : Nat) (yp : WalkState GPow) (st : MachineState) : Prop :=
  Failed c p n yp ∧ AtRet c st ∧ WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 0

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **From the outputs' drops of a failed dispatch (4355) to the epilogue with `Ok(false)`.** -/
theorem Fail.retFalse [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) (hdc : DispatchCounts c) (hk : ObPin.links)
    (h : Fail c s t yp p n es' bl own σ tb st) : Eventually (step1 Host.exe) (RetFalse c p n yp) st :=
  (h.run hp hL hpre hfree hcpy hdrop hdc hk).mono fun _ h2 ↦ ⟨h.failed, h2, h2.okFalse (h.failed.loops h.pass)⟩

/-- **From the head of output `j`'s merge (2241) to its seeds' check (2462), or to the epilogue (4843) with `Ok(false)`**, or to a failed
allocation. The premises are the callees on the call's stack, the call's facts as in `ran_head`, and `hk`: what the merge carries of the links holds. -/
theorem merge_seeds [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (halloc : RustAllocSpec c.rt (c.S + walkFrame))
    (hcmp : BcmpSpec (c.S + walkFrame)) (hdk : DfKept)
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hk : ObPin.links) (hM : MergeHead c s t yp p n j es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ SeedsAt c s t yp p n j es' bl own tb st' ∨ RetFalse c p n yp st') st := by
  obtain ⟨lines, hlo, hlines⟩ := hM.site.lines
  have hD : OutDropSpec c.KS c.rt (c.S + walkFrame) := outDropSpec hout _ _
  have out : ∀ st1, (AllocAbort st1 ∨ ∃ own' σ', own' ⊆ own ∧ Fail c s t yp p n es' bl own' σ' tb st1) →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ SeedsAt c s t yp p n j es' bl own tb st' ∨ RetFalse c p n yp st') st1 := by
    rintro st1 (h1 | ⟨own', σ', -, h1⟩)
    · exact .done _ (.inl h1)
    · exact (h1.retFalse hp hL hpre hfree hcpy hdrop hdc hk).mono fun _ h2 ↦ .inr (.inr h2)
  exact mergeHead_toSeeds hp hL halloc hfree hcmp hdk hM hlo hlines (fun _ h ↦ .inl h)
    (fun _ _ _ h ↦ (FailA.next hp hL hfree hD h).bind out) (fun _ _ _ _ h ↦ (FailB.next hp hL hfree hD h).bind out)
    fun it g _ hg h ↦ .done _ (.inr (.inl ⟨lines, it, g, hg, h⟩))

/-- **From the joined segments (2131) to the seeds' check of output `0` (2462), or to the epilogue (4843) with `Ok(false)`**, or to a failed
allocation. The premises are `merge_seeds`' and, for the state at 2131, `ran_head`'s: its docstring names them (`hlk`: the links' lists at the
pass's head are within its steps). -/
theorem ran_seeds [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (halloc : RustAllocSpec c.rt (c.S + walkFrame))
    (hcmp : BcmpSpec (c.S + walkFrame)) (hdk : DfKept)
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hk : ObPin.links) (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hls : ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ SeedsAt c s t yp p n 0 es' bl own tb st' ∨ RetFalse c p n yp st') st := by
  refine (ran_head hp hL hpre hfree hcpy hout hdrop hdc hk h hlk hpin hsi hls).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact .done _ (.inl h1)
  · exact merge_seeds hp hL hpre hfree hcpy halloc hcmp hdk hout hdrop hdc hk h1
  · exact .done _ (.inr (.inr h1))

end

#guard_axioms merge_seeds

#guard_axioms ran_seeds

end ProverX64V3Clmul.Execute.SegRun.Top
