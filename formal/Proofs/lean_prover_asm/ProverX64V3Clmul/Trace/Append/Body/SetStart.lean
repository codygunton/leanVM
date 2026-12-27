module

public import ProverX64V3Clmul.Trace.Append.Body.MulPoolFree

/-!
# The `SET` table's tasks' loop's start after the pooled `MUL` publication (x86-64)

`AtMOpen.setStart`: from the `MUL` table's opening store (`AtMOpen`), the one dispatch, the release, the fix-up and the frees
(`AtMOpen.setReady`), then the `SET` table's entry (`set_start_of`), to `SetStartAt` for the frees' last runtime and the lines
that the pool returns, with the dispatch lock free, `Pool::entry` closed and the result mutex free there.

Both ways to that opening are joined to it: `xor_setStart` from the pooled `XOR` publication's opening (`xor_mulOpen`),
`xdropped_setStart` from the `XOR` table's inline path (`xdropped_mulOpen`). Each leaves the `MUL` table's inline path (`MInline`,
fewer than two tasks or threads) and a stop as its other ends.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 KT : Nat}

/-- **The pooled `MUL` publication from its opening `o` to the `SET` table's tasks' loop's start** (x86-64): `AtMOpen.setReady` to
the frees' end `stD`, then `set_start_of`: `SetStartAt` at `stD` (so `IN_TASK` `0` there) for the frees' last runtime `σL` and the
lines `l2` that `DrainEnd` returns, with the dispatch lock free, `Pool::entry` closed and the result mutex free at `stD`. -/
theorem AtMOpen.setStart (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o)
    (hrf : ResultFree C o.data.dmem) (hpz : WordAt o.data.dmem (C.p + BitVec.ofNat 64 540) 1 0) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ (stD : MachineState) (σL : RtState) (l2 : Nat → BitVec 64 × Nat),
      SetStartAt K0 rt S C m stD.data σL l2 s ∧ LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧
        ResultFree C stD.data.dmem) o :=
  (ho.setReady hd h hfree hcode hpT h56 hbud hrf hpz).bind
    fun stD ⟨σF, l2, hpc, hrsp, hdf, hrbx, hr14, _, hw, hlo, hlf, hcl, hrF, x⟩ ↦
      (set_start_of hcode h x (fun _ ↦ ⟨hw, hlo⟩) hpc hrsp hdf hrbx hr14).mono
        fun _ hs ↦ ⟨stD, σF, l2, hs, hlf, hcl, hrF⟩

/-- **The pooled `XOR` publication from its opening `o` to the `SET` table's tasks' loop's start** (x86-64): `xor_mulOpen`, then
`AtMOpen.setStart`; or the `MUL` table's inline path (`MInline`, from the loop's start `stD` with the lock free, `Pool::entry`
closed and the result mutex free), or a stop. -/
theorem xor_setStart (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨
      (∃ (stD : MachineState) (l2 : Nat → BitVec 64 × Nat) (σL σT : RtState) (d0 : DataMem) (hv : VecHdr),
        MLoopEndAt rt S C m σT d0 stD.data σL hv l2 ∧ LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧
        ResultFree C stD.data.dmem ∧ MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s) ∨
      ∃ (stD : MachineState) (σL : RtState) (l2 : Nat → BitVec 64 × Nat), SetStartAt K0 rt S C m stD.data σL l2 s ∧
        LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem) o := by
  refine (xor_mulOpen hd h hfree hgrow hmal hres hcode hpT h56 hbud ho r x).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, hrf, h1 | ⟨h1, hr, hpz⟩⟩
  · exact .done _ (.inl h1)
  · exact .done _ (.inr (.inl ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, hrf, h1⟩))
  · exact (h1.setStart hd h hfree hcode hpT h56 hbud hr hpz).mono fun _ h' ↦ .inr (.inr h')

/-- **The `XOR` table's inline path to the `SET` table's tasks' loop's start** (x86-64): from `.LBB507_105` (`AtXDropped`),
`xdropped_mulOpen`, then `AtMOpen.setStart`; or the `MUL` table's inline path (`MInline`, from the loop's start `st`, for the
entry's lines), or a stop. -/
theorem xdropped_setStart (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨
      (∃ (σL σT : RtState) (d0 : DataMem) (hv : VecHdr), MLoopEndAt rt S C m σT d0 st.data σL hv C.lines ∧
        MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s) ∨
      ∃ (stD : MachineState) (σL : RtState) (l2 : Nat → BitVec 64 × Nat), SetStartAt K0 rt S C m stD.data σL l2 s ∧
        LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem) st := by
  refine (xdropped_mulOpen hcode hgrow hmal hres h hs).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σL, σT', d0, hv', hE, h1 | ⟨h1, hr, hpz⟩⟩
  · exact .done _ (.inl h1)
  · exact .done _ (.inr (.inl ⟨σL, σT', d0, hv', hE, h1⟩))
  · exact (h1.setStart hd h hfree hcode hpT h56 hbud hr hpz).mono fun _ h' ↦ .inr (.inr h')

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.setStart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_setStart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xdropped_setStart
