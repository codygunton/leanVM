module

public import ProverX64V3Clmul.Pool.FinishCall.ToMulOpen
public import ProverX64V3Clmul.Trace.Append.Body.SetNext

/-!
# From `finish`'s first block to the `DEREF` table's entry (x86-64)

`finish_to_next` joins `finish_to_xguarded` with both ways through the `XOR` table, each through the `MUL` and `SET` tables'
dispatches: the pooled publication (`append_xopen`, `xor_next`) and the inline path (`xinline_dropped`, `xdropped_next`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (NextAt append_xopen xdropped_next xinline_dropped xor_next)

public section

/-- **`finish`, from its first block to the `DEREF` table's entry** (x86-64). From `L567` (directive `3625`) the code reaches a stop
entry (`AtStop`; nothing is said of why), or, by every way of the `XOR`, `MUL` and `SET` tables' dispatches, `.LBB507_321`, where
the `DEREF` table's dispatch starts (`NextAt .set .deref`), for the runtime `σF` and the workers' lines `l` there. The entry `m`,
called from directive `4663`, had `AppendCallSite` for the caller's values `F.callG m2 l2 σ' pp`.

The premises are `finish_to_mulOpen`'s and the two trampolines' code placed: `hpTr` the 24-byte rows', `hpTs` the `SET` table's.
NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_next [Host] {k kt kc ka kr ks : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpTr : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kr)
    (hpTs : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks)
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
        ∃ (σF : RtState) (l : Nat → BitVec 64 × Nat),
          NextAt .set .deref (ka + Execute.RowSetAppend.b391Offset) rt F.Sap (F.callG m2 l2 σ' pp) m σF l st') st := by
  have h56 : 56 ≤ F.Sd := by omega
  have hbud' : rt.budget ≤ F.Sd + drainFrame := hbud.trans (Nat.le_add_right _ _)
  refine (finish_to_xguarded hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt h hx hc hpcs hpc hrsp
    hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2 | ⟨h2, -⟩⟩
  · exact .done _ (.inl h1)
  · refine (append_xopen hpA hS h2).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, r, x⟩ := id ho
    exact (xor_next hd hS hfree hgrow hmal hres24 hpA hpTr hpTs h56 hbud' ho r x).mono fun st3 h3 ↦ h3.imp_right fun h3 ↦
      ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h3⟩
  · exact (xinline_dropped hpA hfree hS h2).bind fun stD hD ↦
      (xdropped_next hd hS hfree hgrow hmal hres24 hpA hpTr hpTs h56 hbud' hD).mono fun st3 h3 ↦ h3.imp_right fun h3 ↦
        ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h3⟩

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_next
