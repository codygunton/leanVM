module

public import ProverX64V3Clmul.Pool.FinishCall.ToXGuarded
public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin

/-!
`finish_to_xrelease` joins `finish_to_xguarded` (`L567` of the pinned `segments::run` to the guard's end or the inline path) with
`append_xopen` (to the dispatch's opening store) and `xor_release` (the dispatch under the pool's contract, the wait, the release),
to `.LBB507_95`, the release's end.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtXInline PoolWay XOut XRelW append_xopen xor_release)

public section

/-- **`finish`, from its first block to the end of the `XOR` table's dispatch lock's release in `RowSet::append`** (x86-64).
From `L567` (directive `3625`) the code reaches a stop entry (`AtStop`; nothing is said of why), the inline path (`AtXInline`,
`.LBB507_66`, with `PoolWay` there), or `.LBB507_95` with the release's writes (`XRelW`) from a state at the wait's `out` (`XOut`).
The entry `m`, called from directive `4663`, had `AppendCallSite` for the caller's values `F.callG m2 l2 σ' pp`.

The dispatch's and the release's lock state is ONE witness: `AtXOpen` is destructured once and its `XHead` and `XOpenSt` go to
`xor_release`, which gives them to both. The release's tests take their values at `out` from the pool contract's `DrainEnd` of the
view (`xpost_vals`): the release depends on `DrainEnd`, so on `hd`. The premises are `finish_to_xguarded`'s, and the trampoline's
placement `hpTr` (the `XOR` claims' code, `TraceRowsClosure0`), which no linked image supplies on this base yet. `56 ≤ F.Sd` is
`h208`'s; the runtime's budget within `drain`'s stack is `hbud`'s. Nothing is said after `.LBB507_95`. NOTHING ON THIS BASE
SUPPLIES `hpcs`. -/
theorem finish_to_xrelease [Host] {k kt kc ka kr : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpTr : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kr)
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
        ((st'.pc = Kraken.label! ".LRowSetAppend_95" ∧ ∃ so, XOut ka (F.callG m2 l2 σ' pp).p (F.callG m2 l2 σ' pp).F so ∧
            XRelW (F.callG m2 l2 σ' pp).p (F.callG m2 l2 σ' pp).F so.data.dmem st'.data) ∨
          (AtXInline rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
            (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem)))) st := by
  have h56 : 56 ≤ F.Sd := by omega
  have hbud' : rt.budget ≤ F.Sd + drainFrame := hbud.trans (Nat.le_add_right _ _)
  refine (finish_to_xguarded hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt h hx hc hpcs hpc hrsp
    hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2 | h2⟩
  · exact .done _ (.inl h1)
  · refine (append_xopen hpA hS h2).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, r, x⟩ := id ho
    exact (xor_release hd hS hpA hpTr h56 hbud' ho r x).mono fun st3 h3 ↦
      .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inl h3⟩
  · exact .done _ (.inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, .inr h2⟩)

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_xrelease
