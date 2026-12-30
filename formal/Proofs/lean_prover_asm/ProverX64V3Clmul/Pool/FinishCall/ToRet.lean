module

public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Runtime.GrowthAlloc
public import ProverX64V3Clmul.Pool.FinishCall.Finish
public import ProverX64V3Clmul.Trace.Append.Body.Whole
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.Mono

/-!
# From `finish`'s first block to `RowSet::append`'s return (x86-64)

`finish_to_ret` joins `finish_to_append` (`L567` of the pinned `segments::run` to `RowSet::append`'s entry) with `append_whole` (the
entry to the return): the state in which `finish` goes on at `4669`. `finish_to_ret_placed` derives the callee contracts on
`append`'s stack from their suppliers.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (AllocEnds ReserveAllocFor ReserveStopFew ReserveStopFor GrowOneStopFor)
open ProverAsm.Runtime.X64.GrowOneAlloc (GrowOneAllocFor)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AppendRetOff append_whole_in)

public section

/-- **`finish`, from its first block to `RowSet::append`'s return** (x86-64). From `L567` (directive `3625`) the code reaches a stop
entry (`Stp`), or the append's return address with `AppendRetOff`, for the runtime `σE` and the workers' lines
`l` there. The entry `m`, called from directive `4663`, had `AppendCallSite` for the caller's values `F.callG m2 l2 σ' pp`.

The premises are `finish_to_append`'s, `append_whole`'s callee contracts, and the code placed: `hpA` `RowSet::append`'s, `hpD`, `hpS` and
`hpK` its trampolines'. NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_ret [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {few : Nat → Prop} {k kt kc ka kd ks kk : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks)
    (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hdk : DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveStopFew Stp few coreReserveSym 200 8 rt F.Sr) (hfew : ∀ j < F.L, few (F.len0 + lanesLen F.nl (j + 1)))
    (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveStopFor Stp coreReserveSym 24 8 rt F.Sap) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧
        F.CalledAl k rt σ2 l2 m2 σ' pp m ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        ∃ (σE : RtState) (l : Nat → BitVec 64 × Nat), AppendRetOff rt F.Sap (F.callG m2 l2 σ' pp) m σE l st') st := by
  refine (finish_to_append_in (Stp := Stp) hp hpT hpC hdk hd h208 hbud hres hfew hcpy halloc h hx hc hpcs hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC, hret, -, hS⟩
  · exact .done _ (.inl h1)
  exact (append_whole_in (Stp := Stp) hpA hpD hpS hpK hd hgrow hmal hres24 htls hplt hfree (by omega) (hbud.trans (Nat.le_add_right _ _)) hS
    hpc1).mono fun st2 h2 ↦ h2.imp_right fun h2 ↦ ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, st1.data, hF, hC, hret, hS, h2⟩

/-- **`finish_to_ret`, its premises `hgrow`, `hmal` and `hres24` derived**: in their place are the placements of the three pinned copies
(`hpE`, `RawVec<segments::Event>`'s `grow_one`; `hpR`, `lean_vm_core`'s `do_reserve_and_handle`; `hpF`, the `finish_grow` that both
call), and the C library's `malloc` and `realloc` at `F.Sd` (`hmalSd`, `hreSd`). The stack that they need, `F.Sd + 128 ≤ F.Sap`, is
`drain`'s frame (`FinStack.sd`). -/
theorem finish_to_ret_placed [Host] {k kt kc ka kd ks kk kE kR kF : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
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
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧
        F.CalledAl k rt σ2 l2 m2 σ' pp m ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        ∃ (σE : RtState) (l : Nat → BitVec 64 × Nat), AppendRetOff rt F.Sap (F.callG m2 l2 σ' pp) m σE l st') st := by
  have hsd : F.Sd + 128 ≤ F.Sap := h.stack.sd
  have hgrow : GrowOneAllocFor eventGrowOneSym 32 8 rt F.Sap :=
    ProverX64V3Clmul.Runtime.event_alloc hpE hpF hmalSd hreSd hsd
  have hres24 : ReserveAllocFor coreReserveSym 24 8 rt F.Sap :=
    ProverX64V3Clmul.Runtime.reserve_core_allocFor hpR hpF hmalSd hreSd hsd (by decide) (by decide) (by decide)
  have hmal : MallocSpec rt F.Sap := hmalSd.up (by omega)
  exact finish_to_ret (Stp := AtAllocFailure) (few := fun _ ↦ True) hp hpT hpC hpA hpD hpS hpK hdk hd h208 hbud hres.stopFew (fun _ _ ↦ trivial) hcpy halloc
    hgrow.stop hmal hres24.stop htls hplt hfree h hx hc hpcs
    hpc hrsp hdf hmem

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_ret
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_ret_placed
