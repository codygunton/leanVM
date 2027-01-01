module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.Prologue
public import ProverX64V3Clmul.Trace.Append.Body.Tasks
public import ProverX64V3Clmul.Trace.Append.Body.Copied
public import ProverX64V3Clmul.Trace.Append.Body.Tls
public import ProverX64V3Clmul.Trace.Append.Body.XPool
public import ProverX64V3Clmul.Trace.Append.Body.XGuard
public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverX64V3Clmul.Trace.Append.Body.XInlineDrop
public import ProverX64V3Clmul.Trace.Append.Body.SetNext
public import ProverX64V3Clmul.Trace.Append.Body.DrowJoin
public import ProverX64V3Clmul.Trace.Append.Body.KecEnd

/-!
# `RowSet::append`, from its entry to its return (x86-64)

`append_whole` joins the six tables' dispatches, each by its inline path or its pooled one, with the frees and the return.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **`RowSet::append`, whole** (x86-64): from its entry, for a call with `AppendCallSite`, the pinned code placed (`K0` the function's,
`KD`, `KS` and `KT` the trampolines' of the 24-byte rows, of `SET` and of `KECCAK`), under the callees' contracts and the pool's, the code
reaches the entry's return address with `AppendRetOff` for the call's last runtime `σ'` and the workers' lines `l'`, or an allocation
failure's entry (`Stp`). -/
theorem append_whole_in [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {rt : Runtime} {S Sw Sd K0 KD KS KT : Nat} {C : CallG} {st : MachineState}
    (hcode : Placed code K0) (hpD : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KD)
    (hpS : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KS)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code KT) (hd : ClaimDrains rt Sd C.cell C.off)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (htls : TlsGetAddrSpec rt S C.tbk) (hplt : PltJmp "__tls_get_addr")
    (hfree : FreeSpec rt S) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) (h : AppendCallSite rt S Sw Sd C st.data)
    (hpc : st.pc = Kraken.label! rowSetAppendSym) :
    Eventually (step1 Host.exe)
      (fun st' ↦ Stp st' ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), AppendRetOff rt S C st.data σ' l' st') st := by
  have hP := h.toAppendCallPre
  -- The tables after `XOR`.
  have rest : ∀ {s : MachineState}, (Stp s ∨ ∃ (σF : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt .set .deref (K0 + b391Offset) rt S C st.data σF l' s) → Eventually (step1 Host.exe)
      (fun st' ↦ Stp st' ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), AppendRetOff rt S C st.data σ' l' st') s := by
    rintro s (hs | ⟨_, _, hs⟩)
    · exact .done _ (.inl hs)
    refine (deref_next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpD h56 hbud hs).bind fun s1 h1 ↦ ?_
    rcases h1 with h1 | ⟨_, _, h1⟩
    · exact .done _ (.inl h1)
    refine (jump_next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpD h56 hbud h1).bind fun s2 h2 ↦ ?_
    rcases h2 with h2 | ⟨_, _, h2⟩
    · exact .done _ (.inl h2)
    exact kec_finish (Stp := Stp) hd h hfree hgrow hmal hres hcode hpT h56 hbud h2
  refine (append_start hcode hP hpc).bind fun s1 h1 ↦ (append_tasks (Stp := Stp) hcode hgrow hP h1).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | h2
  swap
  · exact .done _ (.inl h2)
  refine (append_resize (Stp := Stp) hcode hmal hres hP h2).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | h3
  swap
  · exact .done _ (.inl h3)
  refine (append_copy (Stp := Stp) hcode hmal hP h3).bind fun s4 h4 ↦ ?_
  rcases h4 with h4 | h4
  swap
  · exact .done _ (.inl h4)
  refine (append_tls hcode htls hplt hP h4).bind fun s5 h5 ↦ (append_xhead hcode hP h5).bind fun s6 h6 ↦ ?_
  rcases h6 with h6 | h6
  · refine (append_xpool hcode hP h6).bind fun s7 h7 ↦ (append_xlock hcode h h7).bind fun s8 h8 ↦
      (append_xguard hcode h h8).bind fun s9 h9 ↦ (append_xopen hcode h h9).bind fun o ho ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, r, x⟩ := id ho
    exact (xor_next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpD hpS h56 hbud ho r x).bind fun _ ↦ rest
  · exact (xinline_dropped hcode hfree h h6).bind fun _ h7 ↦
      (xdropped_next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpD hpS h56 hbud h7).bind fun _ ↦ rest

/-- **`RowSet::append`, whole** (x86-64): from its entry, for a call with `AppendCallSite`, the pinned code placed (`K0` the function's,
`KD`, `KS` and `KT` the trampolines' of the 24-byte rows, of `SET` and of `KECCAK`), under the callees' contracts and the pool's, the code
reaches the entry's return address with `AppendRet` for the call's last runtime `σ'` and the workers' lines `l'`, or a stop entry
(`AtStop`: an allocation's failure, a panic or an abort; nothing is said of why). -/
theorem append_whole [Host] {rt : Runtime} {S Sw Sd K0 KD KS KT : Nat} {C : CallG} {st : MachineState}
    (hcode : Placed code K0) (hpD : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KD)
    (hpS : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KS)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code KT) (hd : ClaimDrains rt Sd C.cell C.off)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (htls : TlsGetAddrSpec rt S C.tbk) (hplt : PltJmp "__tls_get_addr")
    (hfree : FreeSpec rt S) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) (h : AppendCallSite rt S Sw Sd C st.data)
    (hpc : st.pc = Kraken.label! rowSetAppendSym) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), AppendRet rt S C st.data σ' l' st') st :=
  (append_whole_in (Stp := AtStop) hcode hpD hpS hpT hd hgrow.stop hmal hres.stop htls hplt hfree h56 hbud h hpc).mono fun _ h ↦
    h.imp_right fun ⟨σ', l', r⟩ ↦ ⟨σ', l', r.toRet⟩

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_whole
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_whole_in
