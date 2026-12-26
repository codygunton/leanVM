module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverX64V3Clmul.Execute.SegRun.Worker.SiteCallees

/-!
# The merge's output drops, from the runtime's contracts

`drop_glue::<Out>`'s contract (`OutDropSpec`) at the merge's kit and stack, from `free`'s
(`SiteCallees.outDrop_of_contracts`), and what took it as a hypothesis with it discharged:

- `ran_merge_of_contracts`: part (d) (`ran_merge`), its `Fits` from `CountsBy` at the pass's head;
- `FailA.next_of_contracts`, `FailB.next_of_contracts`: a failed merge to `Fail`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (outBytes OutDropSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab bb : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState} {ob : BitVec 64} {pg : Nat → BitVec 64}
  {obl : Nat → List Region} {S0 off kd ks kr : Nat} {tbk cell : BitVec 64}

/-- **`drop_glue::<Out>`'s contract at the merge**, from the runtime's at `S0 ≤ c.S`: `walk::<Mem>`'s
frame holds the glue's 80 bytes. -/
theorem outDrop_run (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S) :
    OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame) :=
  Worker.SiteCallees.outDrop_of_contracts hpd hps hpr hdk hc (by
    show S0 + 80 ≤ c.S + 2688
    omega) c.KSreads c.KSentries

/-- **Part (d) from the runtime's contracts**: `ran_merge`, `drop_glue::<Out>`'s contract from
`free`'s, the merge's words from `CountsBy` at the pass's head. -/
theorem ran_merge_of_contracts (hp : Placed code c.k) (hL : Layout c)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S) (hs : CountsBy s)
    (hR : Ran c s t yp p n es' bl own σ tb st)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hRS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hC : RanCounts c ob (segmentCount n c.threads) st.data.dmem)
    (hU : ¬ ProverAsm.Runtime.PoolUninit st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      (MergeAt c 2241 s t yp p n 0 es' bl own σ tb st' ∧
        MergeHead c s t yp p n 0 es' bl own σ tb st') ∨
      ∃ own' σ', own' ⊆ own ∧ Fail c s t yp p n es' bl own' σ' tb st') st :=
  ran_merge hp hL (outDrop_run hpd hps hpr hdk hc hS) hR hbx hRS hK (fun _ _ hr ↦
    fits_of_countsBy (j := 0) (segs := 0) hs hR.pass hr rfl) hC hU

/-- **From `FailA`** (4339) to `Fail`, or a stop, from the runtime's contracts. -/
theorem FailA.next_of_contracts (hp : Placed code c.k) (hL : Layout c)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (h : FailA c s t yp p n j es' bl own ab σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb st') st :=
  h.next hp hL (Worker.SiteCallees.free_of_contracts hc (Nat.le_trans hS (Nat.le_add_right _ _)))
    (outDrop_run hpd hps hpr hdk hc hS)

/-- **From `FailB`** (4332) to `Fail`, or a stop, from the runtime's contracts. -/
theorem FailB.next_of_contracts (hp : Placed code c.k) (hL : Layout c)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hdk : DfKept)
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (h : FailB c s t yp p n j es' bl own ab bb σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb st') st :=
  h.next hp hL (Worker.SiteCallees.free_of_contracts hc (Nat.le_trans hS (Nat.le_add_right _ _)))
    (outDrop_run hpd hps hpr hdk hc hS)

end

#guard_axioms ran_merge_of_contracts
#guard_axioms FailA.next_of_contracts
#guard_axioms FailB.next_of_contracts

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
