module

public import ProverX64V3Clmul.Pool.FinishCall.ToXLoop
public import ProverX64V3Clmul.Trace.Append.Body.MulEntry

/-!
# From `finish`'s first block through the `MUL` table's tasks after the `XOR` table's inline dispatch (x86-64)

`finish_to_mulTasks` joins `finish_to_xloop` (to `POOL`'s test, or to `.LBB507_95` on the inline path) with `append_xclearR` (the
dispatch's end, R14 the parts' array), `append_xdropR` (the frees), `append_mulStart` (the `MUL` table's tasks' loop's start) and
`append_mulTasks` (the loop, `part_loop` with `mul_loopCode`). The state between them is the machine's own.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtXPool MulEnd PoolWay append_xclearR append_xdropR append_mulStart append_mulTasks)

public section

/-- **`finish`, from its first block through the `MUL` table's tasks after the `XOR` table's inline dispatch** (x86-64). From
`L567` (directive `3625`) the code reaches a stop entry (`AtStop`; nothing is said of why), `POOL`'s test with two tasks and two
threads at least (`AtXPool`, block 50, with the way to a dispatch `PoolWay` for two threads or more), or the end of the `MUL`
table's tasks' loop after the inline path's dispatch and its frees (`MulEnd`: `TEnd .mul` against the machine at `.LBB507_105`;
with two threads or more, `PoolWay`). The entry `m`, called from directive `4663`, had `AppendCallSite` for the caller's values
`F.callG m2 l2 σ' pp`.

The premises are `finish_to_xloop`'s and `free`'s contract `FreeSpec` at the append's stack `F.Sap`. NOTHING ON THIS BASE
SUPPLIES `hpcs`. -/
theorem finish_to_mulTasks [Host] {k kt kc ka : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveSpecFor coreReserveSym 24 8 true rt F.Sap) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        (AtXPool ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
            (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem) ∨
          MulEnd ka rt F.Sap (F.callG m2 l2 σ' pp) m st')) st := by
  refine (finish_to_xloop hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt h hx hc hpcs hpc hrsp
    hdf hmem).bind fun st1 h1 ↦ ?_
  have tail : ∀ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
      (m2 : DataMem) (b : BitVec 64) (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 →
      F.CntOut rt σ1 l1 m1 σ2 l2 m2 b → retOf m = Host.addrOf (k + 4669) →
      AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m → ∀ st2,
      Eventually (step1 Host.exe) (ProverX64V3Clmul.Trace.Append.Body.AtXClearedR ka rt F.Sap (F.callG m2 l2 σ' pp) m) st2 →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem)
          (b : BitVec 64) (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧
          F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ retOf m = Host.addrOf (k + 4669) ∧
          AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
          (AtXPool ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
              (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem) ∨
            MulEnd ka rt F.Sap (F.callG m2 l2 σ' pp) m st')) st2 :=
    fun σ1 l1 m1 σ2 l2 m2 b σ' pp m hF hC hret hS st2 e ↦
      e.bind fun st3 h3 ↦ (append_xdropR hpA hS.toAppendCallPre hfree h3).bind fun st4 h4 ↦
        (append_mulStart hpA hS h4).bind fun st5 h5 ↦ (append_mulTasks hpA hgrow hS h5).mono fun st6 h6 ↦
          h6.elim (fun h6 ↦ .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inr h6⟩) .inl
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, ⟨h2 | h2, hw⟩ | h2⟩
  · exact .done _ (.inl h1)
  · exact .done _ (.inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inl ⟨h2, hw⟩⟩)
  · exact tail σ1 l1 m1 σ2 l2 m2 b σ' pp m hF hC hret hS st1 (append_xclearR hpA hS.toAppendCallPre (.inr h2))
  · exact tail σ1 l1 m1 σ2 l2 m2 b σ' pp m hF hC hret hS st1 (append_xclearR hpA hS.toAppendCallPre (.inl h2))

#guard_axioms finish_to_mulTasks

end

end ProverX64V3Clmul.Pool.FinishCall
