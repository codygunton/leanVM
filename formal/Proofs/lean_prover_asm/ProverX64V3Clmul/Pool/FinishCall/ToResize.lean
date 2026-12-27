module

public import ProverX64V3Clmul.Pool.FinishCall.ToTasks
public import ProverX64V3Clmul.Trace.Append.Body.Resized

/-!
# From `finish`'s first block to the `XOR` table's resized chunks in `RowSet::append` (x86-64)

`finish_to_resize` joins `finish_to_tasks` (`L567` of the pinned `segments::run` to the end of the `XOR` table's tasks' loop) with
`append_resize` (that cut to the point where the code copies the chunks' pointers). The state between them is the machine's own.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtResized PoolWay append_resize AtResized.way)

public section

/-- **`finish`, from its first block to the end of the `XOR` table's resize in `RowSet::append`** (x86-64). From `L567` (directive
`3625`) the code reaches a stop entry (`AtStop`; nothing is said of why), or the end of that resize (`AtResized`): the copy of the
chunks' pointers is next, or with no chunk the job. The entry `m`, called from directive `4663`, had `AppendCallSite` for the
caller's values `F.callG m2 l2 σ' pp`. With two threads or more, what the pool's contract needs of the way from the entry still
holds (`PoolWay`), though the resize may have given back the table's old chunks' buffer.

The premises are `finish_to_tasks`'s and the two contracts that `append_resize` takes, on `append`'s stack: `hmal`, `malloc`'s,
assumed of the C library; `hres24`, `do_reserve_and_handle`'s for the 24-byte chunks' `Vec`s (`hres` is the same function's for `finish`'s own
200-byte elements, on another stack). `hres24`'s supplier is `Reserve.reserve_core_spec`. It needs the placements of the pinned
`do_reserve_and_handle` and of the `finish_grow` that it calls (`Runtime.FinishGrowCore`), and `MallocSpec rt Sr` and
`ReallocSpec rt Sr` with `Sr + 128 ≤ F.Sap`. No premise here states any of these. NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_resize [Host] {k kt kc ka : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveSpecFor coreReserveSym 24 8 true rt F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        AtResized ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
        (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem)) st := by
  refine (finish_to_tasks hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow h hx hc hpcs hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2, -⟩
  · exact .done _ (.inl h1)
  refine (append_resize hpA hmal hres24 hS.toAppendCallPre h2).mono fun st3 h3 ↦ ?_
  rcases h3 with h3 | h3
  · exact .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h3, fun hT ↦ h3.way hS hT⟩
  · exact .inl h3

#guard_axioms finish_to_resize

end

end ProverX64V3Clmul.Pool.FinishCall
