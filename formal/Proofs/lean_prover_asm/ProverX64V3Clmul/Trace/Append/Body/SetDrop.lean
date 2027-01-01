module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.TabFrees
public import ProverX64V3Clmul.Trace.Append.Body.SetClear

/-!
# The frees after the `SET` table's dispatch, from its inline path (x86-64)

After the `SET` table's dispatch (`AtSCleared`, directive 43 of `setEndSeg`, directive 2 of `setDropSeg`: `cmpq $0, 104(%rsp)`),
`RowSet::append` frees `dst` and the tasks' `Vec` (blocks 387 to 391, `setDropSeg`) with the `XOR` table's code
(`setDropCode`). `append_sdrop` is `tab_drop_at` (`TabFrees.lean`) for the `SET` table: its resize keeps `setKr`, its job's head
writes `sJobW` (`SRaw.toT`), its loop's end is `SLoopEndAt` for the lines `l`; `PoolWayNew` is kept for `l`.

- `append_sdrop`: from `AtSCleared` to `.LRowSetAppend_321` (`AtSDropped`), each free unless its capacity is `0`.
- `SInline.next`: the inline path from its entry to the next table's entry (`NextAt .set .deref`).
- `set_end_drop`: from `SetEndAt`, all of it, to `AtSDropped`, or `POOL`'s test (`SPool`, an end cut), or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **After the `SET` table's frees** (`.LRowSetAppend_321`, directive 13 of `setDropSeg`, the next table's entry):
`AtTDroppedAt` for the `SET` table, from its dispatch's end at directive 43 of `setEndSeg` (`XJEndGC setFC`), for the tasks'
loop's start `m0` and the lines `l`. -/
def AtSDropped (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (l : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop :=
  AtTDroppedAt setFC (K0 + b381Offset) (K0 + b391Offset) .set (setKr C m) rt S C m m0 l st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `SET` table's job at its inline path, for the frees** (`TRaw .set`): `SRaw` and its job's facts (`SRaw.jobSt`). -/
theorem SRaw.toT (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : SLoopEndAt rt S C m σT dT m0 σL hv l) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : SRaw rt S C m σT dT σ hc cp dp dJ md) :
    TRaw .set (setKr C m) rt S C m σT dT hv σ hc cp dp dJ md := by
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, -, -, -, -, hhdrM, -, -, -, -⟩ := id hE
  obtain ⟨J, offOf, itNL, hdrNL⟩ := r.jobSt h hl hle hptr hwn hdone g hown hit0 hhdrM
  exact ⟨r.a, r.dst, r.kept, fun q hq ↦ r.same q fun h' ↦ hq (h'.imp_left .inl), r.words, r.it1, J, offOf, itNL, hdrNL⟩

/-- **The `SET` table's frees** (x86-64): from the end of its dispatch on the inline path (`AtSCleared`, the lines `l`), for a
call with `AppendCallSite`, under `free`'s contract `FreeSpec` at the call's stack, the pinned code, placed at `K0`, frees `dst`
and the tasks (each unless its capacity is `0`; the `XOR` table's code, `setDropCode`) and reaches `.LRowSetAppend_321`
(`AtSDropped`): `tab_drop_at` for the `SET` table, at the loop's start `m0` and for the lines `l`. -/
theorem append_sdrop (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hs : AtSCleared K0 rt S C m m0 l st) :
    Eventually (step1 Host.exe) (AtSDropped K0 rt S C m m0 l) st := by
  obtain ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d311, hE, r, hk, hm, hx⟩ := hs
  have e43 : K0 + b381Offset + setFC.iEnd = K0 + b387Offset + 2 := by
    have : b381Offset + setFC.iEnd = b387Offset + 2 := by decide
    omega
  have e13 : K0 + b387Offset + 13 = K0 + b391Offset := by
    have : b387Offset + 13 = b391Offset := by decide
    omega
  have hK : ∀ q, setKr C m q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr .set q := fun q hq ↦
    ⟨hq.2, by obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq; exact hnh .set ht'⟩
  have d := tab_drop_at (tb := .set) h hfree (by decide) (by decide) (by decide) hK setDropCode (setDropSeg_placed hcode) e43 hE
    (r.toT h.toAppendCallPre hE) hk hm hx
  rw [e13] at d
  exact d

/-- **The `SET` table's inline path to the next table's entry** (x86-64): from `.LRowSetAppend_280` (`SInline`, fewer than two
tasks or threads), after the tasks' loop from its start `m0` for the lines `l` (`SLoopEndAt`), under `free`'s contract, to
`.LRowSetAppend_321` (`NextAt .set .deref`) for the frees' last runtime and the lines `l`: with two threads or more, if the
dispatch lock is free, `Pool::entry` closed and the result mutex free at `m0`. -/
theorem SInline.next (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) {σT : RtState}
    {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : SLoopEndAt rt S C m σT dT m0 σL hv l) {T : Nat} {σ : RtState} {st : MachineState}
    (hs : SInline K0 rt S m (setKr C m) (tblCtx C .set σT dT) T σ st)
    (hfr : 2 ≤ C.T → LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σF, NextAt .set .deref (K0 + b391Offset) rt S C m σF l st') st :=
  (hs.clear hcode h.toAppendCallPre hE).bind fun _ h1 ↦ (append_sdrop hcode h hfree h1).mono fun _ h2 ↦
    AtTDroppedAt.next h h2 (fun _ hq ↦ hq) (by decide) hfr

/-- **From the `SET` table's tasks' end through its frees on the inline path** (x86-64): from `SetEndAt` for the lines `l`, for
a call with `AppendCallSite`, the pinned code placed at `K0`, under `malloc`'s, `do_reserve_and_handle`'s and `free`'s
contracts: with fewer than two tasks or threads, to `.LRowSetAppend_321` (`AtSDropped`, the next table's entry); or `POOL`'s
test (`SPool`, an end cut), with two threads or more `PoolWayNew` at the job's runtime; or a stop. -/
theorem set_end_drop {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hfree : FreeSpec rt S) (h : AppendCallSite rt S Sw Sd C m)
    {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtSDropped K0 rt S C m m0 l st' ∨
      (∃ σT d0 σ, SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st' ∧
        (2 ≤ C.T → PoolWayNew rt C m σ l st'.data.dmem)) ∨ Stp st') st := by
  refine (set_end_clear (Stp := Stp) hcode hmal hres h hE).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact (append_sdrop hcode h hfree h1).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SRaw.toT
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_sdrop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SInline.next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_drop
