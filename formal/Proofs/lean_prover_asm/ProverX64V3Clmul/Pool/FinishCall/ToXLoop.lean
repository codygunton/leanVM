module

public import ProverX64V3Clmul.Pool.FinishCall.ToXInline
public import ProverX64V3Clmul.Trace.Append.Body.XTask

/-!
# From `finish`'s first block to the end of the `XOR` table's inline tasks in `RowSet::append` (x86-64)

`finish_to_xloop` joins `finish_to_xinline` (to `POOL`'s test, the inline tasks' loop's head for task `0`, or its end with no task)
with `append_xloop` (every task's rows written, to `.LBB507_95`). The state between them is the machine's own.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtXPool AtXEnd AtXNone PoolWay append_xloop AtXTask0.task)

public section

/-- **`finish`, from its first block to the end of the `XOR` table's inline tasks in `RowSet::append`** (x86-64). From `L567`
(directive `3625`) the code reaches a stop entry (`AtStop`; nothing is said of why), `POOL`'s test with two tasks and two threads
at least (`AtXPool`, block 50), the inline tasks done (`AtXEnd`, `.LBB507_95`, one task at least, every task's rows written), or
`.LBB507_95` with no task (`AtXNone`). The entry `m`, called from directive `4663`, had `AppendCallSite` for the caller's values
`F.callG m2 l2 σ' pp`. At `POOL`'s test and with no task, with two threads or more, what the pool's contract needs of the way from
the entry still holds (`PoolWay`); after the inline tasks this is not stated.

The premises are exactly `finish_to_xhead`'s: the inline path calls no contract. NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_xloop [Host] {k kt kc ka : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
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
        ((AtXPool ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∨ AtXNone rt F.Sap (F.callG m2 l2 σ' pp) m st') ∧
            (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem) ∨
          AtXEnd rt F.Sap (F.callG m2 l2 σ' pp) m st')) st := by
  refine (finish_to_xinline hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt h hx hc hpcs hpc hrsp
    hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2 | h2 | h2, hw⟩
  · exact .done _ (.inl h1)
  · exact .done _ (.inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inl ⟨.inl h2, hw⟩⟩)
  · exact (append_xloop hpA hS.toAppendCallPre (h2.task hpA)).mono fun st3 h3 ↦
      .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inr h3⟩
  · exact .done _ (.inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inl ⟨.inr h2, hw⟩⟩)

#guard_axioms finish_to_xloop

end

end ProverX64V3Clmul.Pool.FinishCall
