module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinDone
import ProverAsm.Heavy

/-!
# `finish` and the tail (x86-64)

`AtFin.finish_run`: from `finish`'s first block (`AtFin`, 3625) the code stops, or starts the next pass at the dispatch's result, or is at
`segments::run`'s epilogue (`AtRet`, 4843).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr rowSetBlocks lanesBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (DropsDone AgainAt EntryPre DispatchCounts)
open ProverX64V3Clmul.Pool.FinishCall (FinG FinKept AtR)
open ProverX64V3Clmul.Trace.Append (Tbl)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st st' : MachineState} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {nn : Nat → Nat} {hd : Nat → List Region}
  {σ1 σ2 σ' σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat} {m1 m2 d1 dS : DataMem} {b pp : BitVec 64} {m : MachineData} {hh : VecHdr}

/-- **`finish`, from its first block to the next pass or the return** (x86-64). From the cut `AtFin` (3625) the process ends at a failed allocation, or, where the run has more Keccak states than steps, at an allocation failure's entry (`FailStop`), or
is at `continue 'loops` with the dispatch's result, or is at `segments::run`'s epilogue (4843).
The premises: those of `AtFin.finish_drops`, and the C library's contracts at the tail's stack. -/
theorem AtFin.finish_run (h : AtFin c s t yp p n es' bl own σ tb st) (hpre : EntryPre c) (hLy : Layout c)
    (S : AtSite c P σ l0 tb (bl ++ own) st.data.dmem) (S0 : PoolHeld c P σ l0 st.data.dmem) (I : FinInput c P σ l0 tb st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd)
    {kt kc ka kd ks kk ko kr kg kE kR kF : Nat} (hp : NativeRustcX64.Placed Execute.SegmentsRun.code c.k)
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka) (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks) (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpRs : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg) (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hdk : DfKept) (hd : ClaimDrains c.rt P.Sd P.cell P.off) (h208 : 208 ≤ P.Sd) (hbud : c.rt.budget ≤ P.Sd) (hSr : P.Sd + 128 ≤ z.Sr)
    (hcpy : MemcpySpec z.Sm) (halloc : RustAllocSpec c.rt z.Sa) (hmalSd : MallocSpec c.rt P.Sd) (hreSd : ReallocSpec c.rt P.Sd)
    (htls : TlsGetAddrSpec c.rt z.Sap (P.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec c.rt z.Sap) {Sf : Nat} (hfreeO : FreeSpec c.rt Sf)
    (hSf : Sf + 80 ≤ z.Sap) (hfreeT : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hcpyT : MemcpySpec (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame)) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) st' ∨
      (∃ w, Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧
        ∃ i es' bl' buf σ' tb', AgainAt c i w es' bl' buf σ' tb' st' ∧ PoolAt c σ' tb' (bl' ++ buf) st'.data.dmem) ∨
      AtRet c st') st := by
  refine (h.finish_drops hpre hLy S S0 I hls hz hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hpE hpR hpF hdk hd h208 hbud hSr
    hcpy halloc hmalSd hreSd htls hplt hfree hfreeO hSf).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨es2, bl', own', σ', tb', D, hS, hls'⟩
  · exact .done _ (.inl h1)
  have hT0 : 0 < c.threads := by
    obtain ⟨_, _, hS, -⟩ := hS
    obtain ⟨_, _, -, -, -, -, h1⟩ := hS.ready.1.1
    exact h1
  obtain ⟨_, _, hD, -⟩ := D.model
  exact (D.run hp hLy hpre hfreeT hcpyT hdrop (Leave.dispatchCounts_of_entry hpre) (hS.poolAt hD.base.sofar hT0 hls')).mono fun _ h2 ↦ .inr (.inl h2)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish_run
