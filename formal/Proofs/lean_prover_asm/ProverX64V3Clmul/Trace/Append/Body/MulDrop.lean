module

public import ProverX64V3Clmul.Trace.Append.Body.MulFix
public import ProverX64V3Clmul.Trace.Append.Body.TabDrop

/-!
# The frees after the `MUL` table's dispatch, from its inline path (x86-64)

After the `MUL` table's dispatch (`AtMCleared`, directive 44 of `mulEndSeg`, directive 2 of `mulDropSeg`: `cmpq $0, 104(%rsp)`),
`RowSet::append` frees `dst` and the tasks' `Vec` (blocks 256 to 260, `mulDropSeg`) as after the `XOR` table's: the code is the
same (`mulDropCode`). `append_mdrop` is `tab_drop` (`TabDrop.lean`) for the `MUL` table: its resize keeps `mulKr`, its job's
head writes `jobW` (`MRaw.toT`), its loop's end is `MLoopEndAt` for the entry's lines `C.lines`.

`append_mdrop`: from `AtMCleared` to `.LBB507_213` (`AtMDropped`), each free unless its capacity is `0`; the table's bytes
(`TTab .mul`: `IN_TASK`, `0`, its `RowSet` words, its chunks, their buffer) as at the dispatch's end; the later tables' fixed
bytes (`mulKr`) as at the entry, not the runtime's, in no live block; the parts' blocks and the later tables' blocks live, their
bytes as at the entry; what the runtime's state keeps; the frame's words the next table reads; with two threads or more,
`PoolWay`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **After the `MUL` table's frees** (`.LBB507_213`, directive 13 of `mulDropSeg`, the next table's entry): `AtTDropped` for
the `MUL` table, from its dispatch's end at directive 44 of `mulEndSeg` (`XJEndG`), for the entry's lines. -/
def AtMDropped (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  AtTDropped xFC (K0 + b250Offset) (K0 + b260Offset) .mul (mulKr C m) rt S C m C.lines st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's job at its inline path, for the frees** (`TRaw .mul`): `MRaw` and its job's facts (`MRaw.jobSt`); the
job's head writes `jobW`, in `sJobW`. -/
theorem MRaw.toT (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT dT m0 σL hv ln) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : MRaw rt S C m σT dT σ hc cp dp dJ md) :
    TRaw .mul (mulKr C m) rt S C m σT dT hv σ hc cp dp dJ md := by
  obtain ⟨J, offOf, itNL, hdrNL, -, -⟩ := r.jobSt h hE
  exact ⟨r.a, r.dst, r.kept, fun q hq ↦ r.same q fun h' ↦ hq (h'.elim (fun h' ↦ .inl (.inl h')) .inr), r.words, r.it1, J,
    offOf, itNL, hdrNL⟩

/-- **The `MUL` table's frees** (x86-64): from the end of its dispatch on the inline path (`AtMCleared`), for a call with
`AppendCallSite`, under `free`'s contract `FreeSpec` at the call's stack, the pinned code, placed at `K0`, frees `dst` and the
tasks (each unless its capacity is `0`; the `XOR` table's code, `mulDropCode`) and reaches `.LBB507_213` (`AtMDropped`):
`tab_drop` for the `MUL` table. -/
theorem append_mdrop (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    {st : MachineState} (hs : AtMCleared K0 rt S C m st) : Eventually (step1 Host.exe) (AtMDropped K0 rt S C m) st := by
  obtain ⟨σT, dT, m0, σL, hv, σ, hc, cp, dp, dJ, md, d203, hE, r, hk, hm, hx⟩ := hs
  have e44 : K0 + b250Offset + xFC.iEnd = K0 + b256Offset + 2 := by
    have : b250Offset + xFC.iEnd = b256Offset + 2 := by decide
    omega
  have e13 : K0 + b256Offset + 13 = K0 + b260Offset := by
    have : b256Offset + 13 = b260Offset := by decide
    omega
  have hK : ∀ q, mulKr C m q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr .mul q := fun q hq ↦
    ⟨hq.2, by obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq; exact hnh .mul ht'⟩
  have d := tab_drop (tb := .mul) h hfree (by decide) (by decide) hK mulDropCode (mulDropSeg_placed hcode) e44 hE
    (r.toT h.toAppendCallPre hE) hk hm hx
  rw [e13] at d
  exact d

/-- **From the `XOR` table's inline path through the `MUL` table's inline path, dispatch's end and frees** (x86-64): from
`.LBB507_105` after the `XOR` table's inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code,
placed at `K0`, under `grow_one`'s, `malloc`'s, `do_reserve_and_handle`'s and `free`'s contracts: with fewer than two tasks or
threads, to `.LBB507_213` (`AtMDropped`, the next table's entry); or `POOL`'s test (`MPool`, an end cut); or a stop. -/
theorem mul_xdropped_drop (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hfree : FreeSpec rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtMDropped K0 rt S C m st' ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ AtStop st') st := by
  refine (mul_xdropped_clear hcode hgrow hmal hres h hs).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact (append_mdrop hcode h hfree h1).mono fun _ h' ↦ .inl h'
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr h1))

/-- **`IN_TASK` is `0`** after the `MUL` table's frees. -/
theorem AtMDropped.inTask {st : MachineState} (hs : AtMDropped K0 rt S C m st) : WordAt st.data.dmem C.it 1 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, stE, _, _, _, -, -, -, -, hx, -, -, -, -, -, -, -, -, htab, -⟩ := hs
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  exact hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MRaw.toT
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_mdrop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_drop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMDropped.inTask
