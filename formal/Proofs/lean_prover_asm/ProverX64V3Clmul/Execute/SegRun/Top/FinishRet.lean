module

public import ProverX64V3Clmul.Execute.SegRun.Top.SrcPcs
public import ProverX64V3Clmul.Pool.FinishCall.ToRet

/-!
# `finish` from the segments' run to `RowSet::append`'s return (x86-64)

`AtFin.finish_to_ret`: `finish_to_ret_placed` from the cut `AtFin` of `segments::run`. `AtFin` gives the bound on the source rows' pcs
(`AtFin.srcPcs`), the pc, RSP and the direction flag; `finish`'s values `F` have its memory and its frame. What remains of `finish`'s
own premises are `FinPre`, `FixPre` and `CntPre`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (ReserveAllocFor)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Pool.FinishCall (FinG finish_to_ret_placed)
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AppendRetOff)

public section

/-- **`finish` from `AtFin` to `RowSet::append`'s return**, or a stop entry. The premises are `finish_to_ret_placed`'s but `SrcPcs`, which
`AtFin` gives. -/
theorem AtFin.finish_to_ret [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    (hA : AtFin c s t yp p n es' bl own σ tb st)
    {kt kc ka kd ks kk kE kR kF : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code c.k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks)
    (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hdk : DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveAllocFor coreReserveSym 200 8 rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hmalSd : MallocSpec rt F.Sd) (hreSd : ReallocSpec rt F.Sd)
    (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hd0 : F.d = st.data.dmem) (hR : F.R = c.R) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧
        F.CalledAl c.k rt σ2 l2 m2 σ' pp m ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        ∃ (σE : RtState) (l : Nat → BitVec 64 × Nat), AppendRetOff rt F.Sap (F.callG m2 l2 σ' pp) m σE l st') st :=
  finish_to_ret_placed hp hpT hpC hpA hpD hpS hpK hpE hpR hpF hdk hd h208 hbud hres hcpy halloc hmalSd hreSd htls hplt hfree h hx hc
    (hA.srcPcs hd0 hR h.stack h.rows) hA.base.at'.1 (hA.base.at'.2.trans hR.symm) hA.base.df hd0.symm

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish_to_ret
