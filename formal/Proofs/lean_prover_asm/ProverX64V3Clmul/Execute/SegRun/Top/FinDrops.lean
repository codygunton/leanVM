module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
public import ProverX64V3Clmul.Pool.FinishCall.ToDrops
import ProverAsm.Heavy

/-!
# `finish` from the segments' run's cut to the end of the outputs' drops (x86-64)

`AtFin.finish_to_drops`: `finish_to_drops` with `finish`'s values read from the cut's memory (`finG`). Its premises on them all come from `AtFin`, the
call's own precondition and the pool at the cut (`AtFin.finIn`). What is left is the placed code, the contracts of the callees, and the stacks' sizes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (ReserveAllocFor)
open ProverAsm.Runtime.X64.GrowOneAlloc (GrowOneAllocFor)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Pool.FinishCall

public section

/-- **`finish`, from the cut `AtFin` to the end of the outputs' drops**, or a stop entry. The outputs' blocks `obl` (in the order of their drops) and the
fixups' counts `fx` are chosen; `S` is the pool at the cut, `hz` the callees' stacks. -/
theorem AtFin.finish_to_drops [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit}
    {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState} (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : EntryHeld c) {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat}
    (S : AtSite c P σ l0 tb (bl ++ own) st.data.dmem) {z : StackParts} (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd)
    {kt kc ka kd ks kk ko kr kg : Nat} (hp : NativeRustcX64.Placed Execute.SegmentsRun.code c.k)
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka) (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks) (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpR : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg)
    (hdk : DfKept) (hd : ClaimDrains c.rt P.Sd P.cell P.off) (h208 : 208 ≤ P.Sd) (hbud : c.rt.budget ≤ P.Sd)
    (hres : ReserveAllocFor coreReserveSym 200 8 c.rt z.Sr) (hcpy : MemcpySpec z.Sm) (halloc : RustAllocSpec c.rt z.Sa)
    (hgrow : GrowOneAllocFor eventGrowOneSym 32 8 c.rt z.Sap) (hmal : MallocSpec c.rt z.Sap)
    (hres24 : ReserveAllocFor coreReserveSym 24 8 c.rt z.Sap) (htls : TlsGetAddrSpec c.rt z.Sap (P.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec c.rt z.Sap) {Sf : Nat} (hfreeO : FreeSpec c.rt Sf) (hSf : Sf + 80 ≤ z.Sap) :
    ∃ (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (F : FinG), F = finG c P σ l0 st.data.dmem obl fx z ∧ F.RowSetForm F.d ∧
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64) (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState)
        (l : Nat → BitVec 64 × Nat), F.FixOut c.rt σ1 l1 m1 ∧ (F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ AtR c.k 4690 F.R st' ∧
        F.LeftOff c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
        (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
          RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
        ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧ (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧
          BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE ∧ (F.C σ2 m2).StepsAl hh) st := by
  obtain ⟨obl, fx, sb, hF, hx, hc, hpcs, e, o, f, -⟩ := h.finIn h0 S hz
  exact ⟨obl, fx, _, rfl, f, Pool.FinishCall.finish_to_drops (Stp := AtAllocFailure) (few := fun _ ↦ True) hp hpT hpC hpA hpD hpS hpK hpO hpR hpG hdk hd h208 hbud
    hres.stopFew (fun _ _ ↦ trivial) hcpy halloc hgrow.stop hmal hres24.stop htls
    hplt hfree hfreeO hSf hF hx hc hpcs e o h.base.at'.1 h.base.at'.2 h.base.df rfl⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish_to_drops
