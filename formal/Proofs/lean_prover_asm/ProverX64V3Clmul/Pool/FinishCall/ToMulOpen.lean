module

public import ProverX64V3Clmul.Pool.FinishCall.ToXGuarded
public import ProverX64V3Clmul.Trace.Append.Body.XInline
public import ProverX64V3Clmul.Trace.Append.Body.XTask
public import ProverX64V3Clmul.Trace.Append.Body.XClear
public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd
public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverX64V3Clmul.Trace.Append.Body.MulPooled

/-!
# From `finish`'s first block to the `MUL` table's opening in `RowSet::append` (x86-64)

`finish_to_mulOpen` joins `finish_to_xguarded` with both ways through the `XOR` table: the pooled publication (`append_xopen`,
`xor_mulOpen`) and the inline path (`xinline_dropped`, `xdropped_mulOpen`). Both end at the `MUL` table's opening store
(`AtMOpen`) or at its inline path (`AtMInline`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite CallG)
open ProverX64V3Clmul.Trace.Append.Body (AtMOpen AtXDropped AtXInline EntryClosed LockFree MInline MLoopEndAt ResultFree
  append_xclear append_xdrop append_xinline append_xloop append_xopen mulCtx mulKr xdropped_mulOpen xor_mulOpen)

@[expose] public section

/-- **At the `MUL` table's inline path** (`.LBB507_172`), from either way through the `XOR` table: `MInline` with the `MUL`
table's tasks' loop's end facts (`MLoopEndAt`) from its start's machine `mS`, runtime `σL` and workers' lines `l`. The lines are
the entry's, or there are two threads or more (after the pooled `XOR` publication, whose `DrainEnd` returned them). With two
threads or more the dispatch lock, `Pool::entry` and the result mutex are free at `mS`. -/
def AtMInline [Host] (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (mS : MachineData) (σL σT : RtState) (d0 : DataMem) (hv : VecHdr) (l : Nat → BitVec 64 × Nat),
    MLoopEndAt rt S C m σT d0 mS σL hv l ∧ (l = C.lines ∨ 2 ≤ C.T) ∧
    (2 ≤ C.T → LockFree C mS.dmem ∧ EntryClosed C mS.dmem ∧ ResultFree C mS.dmem) ∧
    MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st

end

public section

/-- **The `XOR` table's inline path to its frees' end** (x86-64): from `.LBB507_66` (`AtXInline`), the tasks' loop or none, the
dispatch's end and the frees, to `.LBB507_105` (`AtXDropped`). -/
theorem xinline_dropped [Host] {K0 S Sw Sd : Nat} {rt : Runtime} {C : CallG} {m : MachineData}
    (hcode : NativeRustcX64.Placed Execute.RowSetAppend.code K0) (hfree : FreeSpec rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXInline rt S C m st) : Eventually (step1 Host.exe) (AtXDropped K0 rt S C m) st := by
  have hP := h.toAppendCallPre
  refine (append_xinline hcode hP hs).bind fun s1 h1 ↦ ?_
  refine Eventually.bind ?_ fun s2 h2 ↦ (append_xclear hcode hP h2).bind fun s3 h3 ↦ append_xdrop hcode hP hfree h3
  rcases h1 with h1 | h1
  · exact (append_xloop hcode hP (h1.task hcode)).mono fun _ ↦ .inl
  · exact .done _ (.inr h1)

/-- **`finish`, from its first block to the `MUL` table's opening** (x86-64). From `L567` (directive `3625`) the code reaches a
stop entry (`AtStop`; nothing is said of why), the `MUL` table's inline path (`AtMInline`, `.LBB507_172`: fewer than two tasks or
threads), or the `MUL` table's opening store (`AtMOpen`), with the result mutex free and the dispatch lock's poison byte `0`
there. Both ways through the `XOR` table are joined: its pooled publication and its inline path. The entry `m`, called from
directive `4663`, had `AppendCallSite` for the caller's values `F.callG m2 l2 σ' pp`.

The premises are `finish_to_xmulstart`'s: `finish_to_xguarded`'s, the placement `hpTr` of the trampoline of the pool's jobs,
and `free`'s contract `hfree` at the append's stack `F.Sap`. The `MUL` table's loop, resize and copy take `hgrow`, `hmal` and
`hres24`, which the `XOR` table's have already. NOTHING ON THIS BASE SUPPLIES `hpcs`. -/
theorem finish_to_mulOpen [Host] {k kt kc ka kr : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpTr : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kr)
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
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        (AtMInline ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∨
          AtMOpen ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧ ResultFree (F.callG m2 l2 σ' pp) st'.data.dmem ∧
            WordAt st'.data.dmem ((F.callG m2 l2 σ' pp).p + BitVec.ofNat 64 540) 1 0)) st := by
  have h56 : 56 ≤ F.Sd := by omega
  have hbud' : rt.budget ≤ F.Sd + drainFrame := hbud.trans (Nat.le_add_right _ _)
  refine (finish_to_xguarded hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 htls hplt h hx hc hpcs hpc hrsp
    hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, h2 | ⟨h2, -⟩⟩
  · exact .done _ (.inl h1)
  · refine (append_xopen hpA hS h2).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, r, x⟩ := id ho
    refine (xor_mulOpen hd hS hfree hgrow hmal hres24 hpA hpTr h56 hbud' ho r x).mono fun st3 h3 ↦ h3.imp_right ?_
    rintro ⟨stD, l, σL, σT, d0, hv, hE, hlf, hcl, hrf, h3⟩
    exact ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, 
      h3.imp_left fun h3 ↦ ⟨stD.data, σL, σT, d0, hv, l, hE, .inr hT, fun _ ↦ ⟨hlf, hcl, hrf⟩, h3⟩⟩
  · refine (xinline_dropped hpA hfree hS h2).bind fun stD hD ↦ ?_
    refine (xdropped_mulOpen hpA hgrow hmal hres24 hS hD).mono fun st3 h3 ↦ h3.imp_right ?_
    rintro ⟨σL, σT, d0, hv, hE, h3⟩
    exact ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, hret, hS, 
      h3.imp_left fun h3 ↦ ⟨stD.data, σL, σT, d0, hv, _, hE, .inl rfl, fun hT ↦ AtXDropped.free hS hT hD, h3⟩⟩

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.xinline_dropped
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_mulOpen
