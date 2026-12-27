module

public import ProverX64V3Clmul.Pool.FinishCall.Finish
public import ProverX64V3Clmul.Trace.Append.Body.Whole

/-!
# From `finish`'s first block to `RowSet::append`'s return (x86-64)

`finish_to_ret` joins `finish_to_append` (`L567` of the pinned `segments::run` to `RowSet::append`'s entry) with `append_whole` (the
entry to the return): the state in which `finish` goes on at `4669`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AppendRet append_whole)

public section

/-- **`finish`, from its first block to `RowSet::append`'s return** (x86-64). From `L567` (directive `3625`) the code reaches a stop
entry (`AtStop`; nothing is said of why), or the append's return address with `AppendRet`, for the runtime `σE` and the workers' lines
`l` there. The entry `m`, called from directive `4663`, had `AppendCallSite` for the caller's values `F.callG m2 l2 σ' pp`.

The premises are `finish_to_append`'s, `append_whole`'s callee contracts, and the code placed: `hpA` `RowSet::append`'s, `hpD`, `hpS` and
`hpK` its trampolines'. NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_ret [Host] {k kt kc ka kd ks kk : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks)
    (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveSpecFor coreReserveSym 24 8 true rt F.Sap) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        F.Called k rt σ2 l2 m2 σ' pp m ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        ∃ (σE : RtState) (l : Nat → BitVec 64 × Nat), AppendRet rt F.Sap (F.callG m2 l2 σ' pp) m σE l st') st := by
  refine (finish_to_append hp hpT hpC hdk hd h208 hbud hres hcpy halloc h hx hc hpcs hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC, hret, -, hS⟩
  · exact .done _ (.inl h1)
  exact (append_whole hpA hpD hpS hpK hd hgrow hmal hres24 htls hplt hfree (by omega) (hbud.trans (Nat.le_add_right _ _)) hS
    hpc1).mono fun st2 h2 ↦ h2.imp_right fun h2 ↦ ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, st1.data, hF, hC, hret, hS, h2⟩

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_ret
