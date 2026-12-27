module

public import ProverX64V3Clmul.Pool.FinishCall.ToCopy
public import ProverX64V3Clmul.Trace.Append.Body.Tls

/-!
# From `finish`'s first block to the `XOR` table's call of `__tls_get_addr` in `RowSet::append` (x86-64)

`finish_to_tls` joins `finish_to_copy` (`L567` of the pinned `segments::run` to the `XOR` table's job) with `append_tls` (the job's
words and the call of `__tls_get_addr`, to its return). The state between them is the machine's own.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtTls PoolWay append_tls AtTls.way)

public section

/-- **`finish`, from its first block to the return of the `XOR` table's call of `__tls_get_addr` in `RowSet::append`** (x86-64).
From `L567` (directive `3625`) the code reaches a stop entry (`AtStop`; nothing is said of why), or the return of that call
(`AtTls`, directive 208 of `xorRsz`, where the publication's test of `IN_TASK` starts): the job's words in the frame, RAX the
thread's block of thread-local storage. The entry `m`, called from directive `4663`, had `AppendCallSite` for the caller's
values `F.callG m2 l2 σ' pp`. With two threads or more, what the pool's contract needs of the way from the entry still holds
(`PoolWay`).

The premises are `finish_to_copy`'s and two more:
- `htls`, `__tls_get_addr`'s contract on `append`'s stack `F.Sap`, for the block `F.tbs 0`: the caller's `CallG.tbk`, whose
  `IN_TASK` the call's precondition names (`CallG.it`). It is the dispatching thread's: worker `0` is the caller
  (`AppendCallSite.tb0`), and the pool's scratches (`TlsScratch`) name its block `σ.tls 0`. It is assumed of the C library;
  `TlsGetAddrSpec.up` gives it at `F.Sap` from a smaller stack;
- `hplt`: the procedure linkage table entry `__tls_get_addr@PLT` jumps through its GOT slot, a hypothesis on the host's link.

NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_tls [Host] {k kt kc ka : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveSpecFor coreReserveSym 24 8 true rt F.Sap) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr")
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        AtTls ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
        (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem)) st := by
  refine (finish_to_copy hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 h hx hc hpcs hpc hrsp hdf
    hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2, -⟩
  · exact .done _ (.inl h1)
  exact (append_tls hpA htls hplt hS.toAppendCallPre h2).mono fun st3 h3 ↦
    .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h3, fun hT ↦ h3.way hS hT⟩

#guard_axioms finish_to_tls

end

end ProverX64V3Clmul.Pool.FinishCall
