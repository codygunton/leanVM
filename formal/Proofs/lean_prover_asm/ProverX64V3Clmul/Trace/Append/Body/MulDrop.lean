module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulFix
public import ProverX64V3Clmul.Trace.Append.Body.TabFrees

/-!
# The frees after the `MUL` table's dispatch, from its inline path (x86-64)

After the `MUL` table's dispatch (`AtMCleared`, directive 44 of `mulEndSeg`, directive 2 of `mulDropSeg`: `cmpq $0, 104(%rsp)`),
`RowSet::append` frees `dst` and the tasks' `Vec` (blocks 256 to 260, `mulDropSeg`) as after the `XOR` table's: the code is the
same (`mulDropCode`). `append_mdrop` is `tab_drop_at` (`TabFrees.lean`) for the `MUL` table: its resize keeps `mulKr`, its job's
head writes `jobW` (`MRaw.toT`), its loop's end is `MLoopEndAt` from the loop's start `m0`, for the lines `l`.

`MInline.drop`: the `MUL` table's inline path (`MInline`) from its entry to `AtMDropped`; `AtMDropped.linesOff`: the lines `l`
are none of the `SET` table's or a later table's blocks.

`append_mdrop`: from `AtMCleared` to `.LBB507_213` (`AtMDropped`), each free unless its capacity is `0`; the table's bytes
(`TTab .mul`: `IN_TASK`, `0`, its `RowSet` words, its chunks, their buffer) as at the dispatch's end; the later tables' fixed
bytes (`mulKr`) as at the entry, not the runtime's, in no live block; the parts' blocks and the later tables' blocks live, their
bytes as at the entry; what the runtime's state keeps; the frame's words the next table reads; with two threads or more,
`PoolWayNew`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **After the `MUL` table's frees** (`.LBB507_213`, directive 13 of `mulDropSeg`, the next table's entry): `AtTDroppedAt`
for the `MUL` table, from its dispatch's end at directive 44 of `mulEndSeg` (`XJEndG`), for the tasks' loop's start `m0` (where
the pool's lock, entry and result mutex are known) and the lines `l`. -/
def AtMDropped (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  AtTDroppedAt xFC (K0 + b250Offset) (K0 + b260Offset) .mul (mulKr C m) rt S C m m0 l st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's job at its inline path, for the frees** (`TRaw .mul`): `MRaw` and its job's facts (`MRaw.jobSt`); the
job's head writes `jobW`, in `tJobW`. -/
theorem MRaw.toT (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : MRaw rt S C m σT dT σ hc cp dp dJ md) :
    TRaw .mul (mulKr C m) rt S C m σT dT hv σ hc cp dp dJ md := by
  obtain ⟨J, offOf, itNL, hdrNL, -, -⟩ := r.jobSt h hE
  exact ⟨r.a, r.dst, r.kept, fun q hq ↦ r.same q fun h' ↦ hq (h'.elim (fun h' ↦ .inl (.inl (.inl h'))) .inr), r.words, r.it1, J,
    offOf, itNL, hdrNL⟩

/-- **The `MUL` table's frees** (x86-64): from the end of its dispatch on the inline path (`AtMCleared`), for a call with
`AppendCallSite`, under `free`'s contract `FreeSpec` at the call's stack, the pinned code, placed at `K0`, frees `dst` and the
tasks (each unless its capacity is `0`; the `XOR` table's code, `mulDropCode`) and reaches `.LBB507_213` (`AtMDropped`):
`tab_drop_at` for the `MUL` table, at the loop's start `m0` and for the lines `l`. -/
theorem append_mdrop (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hs : AtMCleared K0 rt S C m m0 l st) :
    Eventually (step1 Host.exe) (AtMDropped K0 rt S C m m0 l) st := by
  obtain ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d203, hE, r, hk, hm, hx⟩ := hs
  have e44 : K0 + b250Offset + xFC.iEnd = K0 + b256Offset + 2 := by
    have : b250Offset + xFC.iEnd = b256Offset + 2 := by decide
    omega
  have e13 : K0 + b256Offset + 13 = K0 + b260Offset := by
    have : b256Offset + 13 = b260Offset := by decide
    omega
  have hK : ∀ q, mulKr C m q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr .mul q := fun q hq ↦
    ⟨hq.2, by obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq; exact hnh .mul ht'⟩
  have d := tab_drop_at (tb := .mul) h hfree (by decide) (by decide) (by decide) hK mulDropCode (mulDropSeg_placed hcode) e44 hE
    (MRaw.toT h.toAppendCallPre hE r) hk hm hx
  rw [e13] at d
  exact d

/-- **The `MUL` table's inline path to its frees' end** (x86-64): from `.LBB507_172` (`MInline`, fewer than two tasks or
threads), after the tasks' loop from its start `m0` for the lines `l` (`MLoopEndAt`), under `free`'s contract, to `.LBB507_213`
(`AtMDropped` at `m0` and `l`). -/
theorem MInline.drop (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) {σT : RtState}
    {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT dT m0 σL hv l) {T : Nat} {st : MachineState}
    (hs : MInline K0 rt S m (mulKr C m) (mulCtx C σT dT) T st) :
    Eventually (step1 Host.exe) (AtMDropped K0 rt S C m m0 l) st :=
  (MInline.clear hcode h.toAppendCallPre hE hs).bind fun _ h1 ↦ append_mdrop hcode h hfree h1

/-- **From the `XOR` table's inline path through the `MUL` table's inline path, dispatch's end and frees** (x86-64): from
`.LBB507_105` after the `XOR` table's inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code,
placed at `K0`, under `grow_one`'s, `malloc`'s, `do_reserve_and_handle`'s and `free`'s contracts: with fewer than two tasks or
threads, to `.LBB507_213` (`AtMDropped`, the next table's entry, for the loop's start `st` and the entry's
lines); or `POOL`'s test (`MPool`, an end cut); or a stop. -/
theorem mul_xdropped_drop {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hfree : FreeSpec rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtMDropped K0 rt S C m st.data C.lines st' ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ Stp st') st := by
  refine (mul_xdropped_clear (Stp := Stp) hcode hgrow hmal hres h hs).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact (append_mdrop hcode h hfree h1).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr h1))

/-- **`IN_TASK` is `0`** after the `MUL` table's frees. -/
theorem AtMDropped.inTask {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hs : AtMDropped K0 rt S C m m0 l st) : WordAt st.data.dmem C.it 1 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, stE, _, _, _, -, -, -, -, hx, -, -, -, -, -, -, -, -, htab, -⟩ := hs
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  exact hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1

/-- **The lines after the `MUL` table's frees**, with two threads or more: none of the `SET` table's blocks, a later table's or
the parts' (`MLoopEndAt`'s from the `MUL` table on). -/
theorem AtMDropped.linesOff (hT : 2 ≤ C.T) {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hs : AtMDropped K0 rt S C m m0 l st) : LinesOff C l .set := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE, -⟩ := hs
  have hl := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  exact fun i hi hp ↦ ⟨fun t' ht ↦ (hl i hi hp).1 t' (Nat.le_trans (by decide) ht), (hl i hi hp).2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.toT
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_mdrop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MInline.drop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_drop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMDropped.inTask
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMDropped.linesOff
