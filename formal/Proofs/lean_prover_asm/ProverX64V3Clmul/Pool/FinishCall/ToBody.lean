module

public import ProverX64V3Clmul.Pool.FinishCall.Finish
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch

/-!
# From `finish`'s first block into `RowSet::append`'s body (x86-64)

`finish_to_body` joins `finish_to_append` (`L567` of the pinned `segments::run` to `RowSet::append`'s entry) with
`append_start` (the entry to the body's first cut). The state at the entry is the machine's own.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallPre AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtStart PoolWay append_start AtStart.way)

public section

/-- **`finish`, from its first block to the first cut of `RowSet::append`'s body** (x86-64). From `L567` (directive `3625`) the
code reaches a stop entry (`AtStop`; nothing is said of why), or `RowSet::append`'s first cut (`AtStart`): the `XOR` table's
parts' loop, or with no output its tasks' end. The entry `m`, called from directive `4663`, had `AppendCallSite` for the
caller's values `F.callG m2 l2 σ' pp`; its return address and callee-saved registers are in the frame (`AtStart`). With two
threads or more, what the pool's contract needs of the way from the entry holds at the cut (`PoolWay`).

The premises are `finish_to_append`'s, whose docstring names each one's supplier, and `hpA`: the host places
`RowSet::append`'s pinned code too. NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_body [Host] {k kt kc ka : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        AtStart ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
        (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem)) st := by
  refine (finish_to_append hp hpT hpC hdk hd h208 hbud hres hcpy halloc h hx hc hpcs hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hret, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC, hP, hS⟩
  · exact .done _ (.inl h1)
  exact (append_start hpA hP hpc1).mono fun st2 h2 ↦
    .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, st1.data, hF, hC, hret, hS, h2, fun hT ↦ h2.way hS hT⟩

#guard_axioms finish_to_body

end

end ProverX64V3Clmul.Pool.FinishCall
