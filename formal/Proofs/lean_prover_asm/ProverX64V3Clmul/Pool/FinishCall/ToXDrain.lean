module

public import ProverX64V3Clmul.Pool.FinishCall.ToXWake
public import ProverX64V3Clmul.Trace.Append.Body.XWake

/-!
# From `finish`'s first block to `drain`'s call in the `XOR` table's publication of `RowSet::append` (x86-64)

`finish_to_xdrain` joins `finish_to_xwake` (`L567` of the pinned `segments::run` to the wake loop's setup or the inline path)
with `append_xwake` (the wake loop, to `drain`'s call, the lock held).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtXDrain AtXInline PoolWay append_xwake)

public section

/-- **`finish`, from its first block to `drain`'s call in the `XOR` table's publication of `RowSet::append`** (x86-64). From
`L567` (directive `3625`) the code reaches a stop entry (`AtStop`; nothing is said of why), `drain`'s call with the lock held, the
job's window written and the workers woken, two tasks and two threads at least (`AtXDrain`, `.LBB507_50`), or the inline path
(`AtXInline`, `.LBB507_66`), with `PoolWay` there. The entry `m`, called from directive `4663`, had `AppendCallSite` for the
caller's values `F.callG m2 l2 σ' pp`.

The premises are `finish_to_xwake`'s and `syscall`'s futex wake on `F.Sw` bytes of stack (`hwake`, the wake loop's only
contract). NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_xdrain [Host] {k kt kc ka : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveSpecFor coreReserveSym 24 8 true rt F.Sap) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hwake : FutexWakeSpec F.Sw)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        (AtXDrain ka rt F.Sap F.Sw (F.callG m2 l2 σ' pp) m st' ∨
          (AtXInline rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
            (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem)))) st := by
  refine (finish_to_xwake hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt h hx hc hpcs hpc hrsp hdf
    hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2 | h2⟩
  · exact .done _ (.inl h1)
  · exact (append_xwake hpA hS hwake h2).mono fun st3 h3 ↦
      .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inl h3⟩
  · exact .done _ (.inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inr h2⟩)

#guard_axioms finish_to_xdrain

end

end ProverX64V3Clmul.Pool.FinishCall
