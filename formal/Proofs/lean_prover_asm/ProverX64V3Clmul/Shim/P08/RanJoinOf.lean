module

public import ProverX64V3Clmul.Shim.P08.RanJoin
public import ProverX64V3Clmul.Execute.SegRun.Top.RanFinOf
import ProverAsm.Heavy

/-!
# `ran_drops` from the runtime's contracts (x86-64)

`ran_drops_of_contracts`: `ran_drops` with its eight contracts of the callees and `htab` replaced by `RuntimeContracts` at `S0`, `DfKept`, the placed code (`FinPlaced`) and the stack
condition `S0 + 176 + argsFrame ≤ c.S + walkFrame` (`libs_of_contracts`). `htab` is `h0.table.1`. `AppendCalls` stays a premise.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemGrowHoleSpec)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpecAbort argsFrame)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan KitImage MergeWrites)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Pool.FinishCall

public section

theorem ran_drops_of_contracts [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} {Sd off : Nat} {z : StackParts} {S0 Sw : Nat} {tb' cell : BitVec 64} {off' : Nat}
    (hp : Placed Execute.SegmentsRun.code c.k) (hL : Layout c) (hpre : EntryPre c) (hdc : DispatchCounts c)
    (hP : FinPlaced) (hR : RuntimeContracts c.rt S0 Sw tb' cell off') (hdk : DfKept) (hS : S0 + 176 + argsFrame ≤ c.S + walkFrame)
    (hks : ∀ q, c.KSreads q → c.K.reads q) (hW : ∀ [ObPin], MergeWrites c)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (A : AppendCalls c.rt (c.S + walkFrame) Sd (c.σ0.tls 0) off z) (hro : ReadsOff c) (hoff : ScratchDtpoff off)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : Execute.ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ RetFalse c p n yp st' ∨
      ∃ (bl' own' : List Region) (σ' : RtState) (tb' : Option GPowHdr) (fin : MachineState) (P : PoolPlace) (l : Nat → BitVec 64 × Nat)
        (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)),
        own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧
          (finG c P σ' l fin.data.dmem obl fx z).RowSetForm fin.data.dmem ∧ DropsEnd c (finG c P σ' l fin.data.dmem obl fx z) obl st') st := by
  obtain ⟨hfree, hcpy, halloc, hcmp, hargs, hgrow, hout, hdrop⟩ := libs_of_contracts hP hR hdk hS
  exact ran_drops hp hL hpre hdc hfree hcpy halloc hcmp hdk hargs hgrow hout hdrop h0.table.1 hks hW h0 A hro hoff h hlk hsi hls

#guard_axioms ran_drops_of_contracts

end

end ProverX64V3Clmul.Wave0
