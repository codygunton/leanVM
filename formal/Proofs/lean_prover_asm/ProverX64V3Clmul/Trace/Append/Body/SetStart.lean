module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulPooled
public import ProverX64V3Clmul.Trace.Append.Body.MulDrop
public import ProverX64V3Clmul.Trace.Append.Body.SetEntry
public import ProverX64V3Clmul.Trace.Append.Body.TabFree

/-!
# The `SET` table's tasks' loop's start after every way of the `MUL` table's dispatch (x86-64)

`AtMOpen.setStart`: from the `MUL` table's opening store (`AtMOpen`), the one dispatch, the release, the fix-up and the frees
(`AtMOpen.setReady`), then the `SET` table's entry (`set_start_of`), to `SetStartAt` for the frees' last runtime and the lines
that the pool returns, with the dispatch lock free, `Pool::entry` closed and the result mutex free there. `MInline.setStart`: the
same from the `MUL` table's inline path (`MInline`, fewer than two tasks or threads), for any loop's start `m0` and lines `l`:
`MInline.drop`, `append_setStart_at`, and with two threads or more the lock's facts from `m0` (`AtTDroppedAt.free`).

`xor_setStart` joins both to the pooled `XOR` publication's opening (`xor_mulOpen`; the inline path for the lines that the `XOR`
dispatch returned), `xdropped_setStart` to the `XOR` table's inline path (`xdropped_mulOpen`; the inline path for the entry's
lines). The only other end is a stop. `set_start_pub` (`SetPubFree.lean`) takes their end.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 KT : Nat}

/-- **The pooled `MUL` publication from its opening `o` to the `SET` table's tasks' loop's start** (x86-64): `AtMOpen.setReady` to
the frees' end `stD`, then `set_start_of`: `SetStartAt` at `stD` (so `IN_TASK` `0` there) for the frees' last runtime `σL` and the
lines `l2` that `DrainEnd` returns, with the dispatch lock free, `Pool::entry` closed and the result mutex free at `stD`. -/
theorem AtMOpen.setStart (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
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

/-- **The `MUL` table's inline path to the `SET` table's tasks' loop's start** (x86-64): from `.LBB507_172` (`MInline`), after the
tasks' loop from its start `m0` for the lines `l` (`MLoopEndAt`), under `free`'s contract: `SetStartAt` at the frees' end `stD`
for `l`, with two threads or more the dispatch lock free, `Pool::entry` closed and the result mutex free there if they are at
`m0`. -/
theorem MInline.setStart (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) {σT : RtState}
    {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT dT m0 σL hv l) {T : Nat} {st : MachineState}
    (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st)
    (hfr : 2 ≤ C.T → LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ (stD : MachineState) (σF : RtState), SetStartAt K0 rt S C m stD.data σF l s ∧
      (2 ≤ C.T → LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem)) st :=
  (MInline.drop hcode h hfree hE hs).bind fun stD hD ↦ (append_setStart_at hcode h hD).mono fun _ ⟨σF, h'⟩ ↦
    ⟨stD, σF, h', fun hT ↦ have x := hfr hT; AtTDroppedAt.free h hT hD x.1 x.2.1 x.2.2⟩

/-- **The pooled `XOR` publication from its opening `o` to the `SET` table's tasks' loop's start** (x86-64): `xor_mulOpen`, then
`AtMOpen.setStart` or `MInline.setStart` for the lines that the `XOR` dispatch returned; or a stop. With two threads or more the
dispatch lock is free, `Pool::entry` closed and the result mutex free at the loop's start `stD`. -/
theorem xor_setStart {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨
      ∃ (stD : MachineState) (σL : RtState) (l : Nat → BitVec 64 × Nat), SetStartAt K0 rt S C m stD.data σL l s ∧
        (2 ≤ C.T → LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem)) o := by
  refine (xor_mulOpen (Stp := Stp) hd h hfree hgrow hmal hres hcode hpT h56 hbud ho r x).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, hrf, h1 | ⟨h1, hr, hpz⟩⟩
  · exact .done _ (.inl h1)
  · exact (h1.setStart hcode h hfree hE fun _ ↦ ⟨hlf, hcl, hrf⟩).mono fun _ ⟨stD', σF, h2, h3⟩ ↦
      .inr ⟨stD', σF, l2, h2, h3⟩
  · exact (h1.setStart hd h hfree hcode hpT h56 hbud hr hpz).mono fun _ ⟨stD', σF, l3, h2, h3⟩ ↦
      .inr ⟨stD', σF, l3, h2, fun _ ↦ h3⟩

/-- **The `XOR` table's inline path to the `SET` table's tasks' loop's start** (x86-64): from `.LBB507_105` (`AtXDropped`),
`xdropped_mulOpen`, then `AtMOpen.setStart` or `MInline.setStart` for the entry's lines (the lock's facts from
`AtXDropped.free`); or a stop. -/
theorem xdropped_setStart {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨
      ∃ (stD : MachineState) (σL : RtState) (l : Nat → BitVec 64 × Nat), SetStartAt K0 rt S C m stD.data σL l s ∧
        (2 ≤ C.T → LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem)) st := by
  refine (xdropped_mulOpen (Stp := Stp) hcode hgrow hmal hres h hs).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σL, σT', d0, hv', hE, h1 | ⟨h1, hr, hpz⟩⟩
  · exact .done _ (.inl h1)
  · exact (h1.setStart hcode h hfree hE fun hT ↦ AtXDropped.free h hT hs).mono fun _ ⟨stD', σF, h2, h3⟩ ↦
      .inr ⟨stD', σF, _, h2, h3⟩
  · exact (h1.setStart hd h hfree hcode hpT h56 hbud hr hpz).mono fun _ ⟨stD', σF, l3, h2, h3⟩ ↦
      .inr ⟨stD', σF, l3, h2, fun _ ↦ h3⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.setStart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.setStart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_setStart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xdropped_setStart
