module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulDrop
public import ProverX64V3Clmul.Trace.Append.Body.TabEntry

/-!
# The `SET` table's tasks, after the `MUL` table's inline dispatch (x86-64)

At `.LBB507_213` (`setSeg` directive 0, `AtMDropped`), the `SET` table's entry is the `MUL` table's but for the `RowSet`'s word
(`88(%rbx)`, `H = 64`) and the cuts (`set_entCode`): `tab_start_in` runs it to part `0`'s head (`TOut .set`) or, with no part, the
tasks' end (`TEnd .set`). From there `part_loop` with `set_loopCode` runs the loop to its end or a stop.

`set_start_of` is `tab_start_in` for every way of the `MUL` table's dispatch, from `TabIn .mul`; `append_setStart_at` is it after the
inline path (`AtTDroppedAt.tabIn`), `AtMOpen.setStart` (`SetStart.lean`) after the pooled one. What the entry takes at `.LBB507_213`
(`TabIn .mul`, `PoolWayNew` and the lines):

- what the runtime's state keeps at `σF` (`RsRt`) and the frame's words (`IN_TASK`'s address, the `RowSet`, the parts, their
  end and count);
- the `SET` table's `THyp`: its parts' words are fixed bytes the `MUL` table's resize keeps (`mulKr`) or bytes of a block that the
  `MUL` table's dispatch keeps live (`fpKr`); none is the `MUL` table's (`fpWr`), so it is a parts' block or a later table's,
  live at `σF` with its bytes as at the entry; its length word is a `RowSet` word of the `SET` table, among `mulKr`;
- `TabGap .set` (what the `SET` table's resize needs): its `RowSet` words and kept bytes (`Krd .set`, among `mulKr`) as at the
  entry, not the runtime's, in no live block; its old buffer, old chunks, the parts' blocks and the later tables' blocks live at
  `σF`, their bytes as at the entry; `IN_TASK` in no live block;
- `IN_TASK` `0`, not the runtime's; with two threads or more, `PoolWayNew` at `σF` (the loop's start: the baseline) for lines
  that are none of the `SET` table's blocks, a later table's or the parts'.

`SetStartAt` and `SetEndAt` are `MulStartAt` and `MulEndAt` for the `SET` table, with `IN_TASK` `0` at `m0` and not
the runtime's at `σL`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The bytes the `SET` table's resize keeps**: its resize's (`Krd .set`) but `IN_TASK`. -/
def setKr [Kraken.Labels] (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  (C.ghost m.dmem).Krd .set q ∧ ¬ InRange C.it 1 q

section
variable [Host]

/-- The `SET` table's loop's ghosts: its kept bytes, its parts' words. -/
abbrev setK (C : CallG) : BitVec 64 → Prop := PartsBytes Tbl.set.H (C.Q .set)

/-- **The `SET` table's tasks' loop's start**, at `TOut .set` part `0` or `TEnd .set` with no part, against the machine `m0` at
`.LBB507_213` and the runtime `σL` there: `THyp` at `m0`; the `SET` table's `RowSet` words as at the entry `m`; the frame's
word at `F + 8`, `IN_TASK`'s address, at `m0`; `IN_TASK` `0` at `m0`, not the runtime's at `σL`; what the table's resize needs
at `m0` and `σL` (`TabGap .set`, its kept bytes `setKr`); with two threads or more, `PoolWayNew` at `m0`. -/
def SetStartAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop :=
    THyp Tbl.set.H S m0 C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) ∧
    (TOut .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it C.sf 0
        st ∨
      TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it C.sf st) ∧
    (∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem (slot C.F 8) 8 C.it.toNat ∧
    WordAt m0.dmem C.it 1 0 ∧ ¬ σL.own C.it ∧ TabGap .set S C m m0 σL (setKr C m) ∧
    (2 ≤ C.T → PoolWayNew rt C m σL l m0.dmem ∧ LinesOff C l .set)

/-- **The `SET` table's tasks' loop's end** (`TEnd .set`), as `SetStartAt` says it from `m0`, `TabGap .set` at `m0` and `σL`;
with two threads or more, `PoolWayNew` at `m0` (the loop's start) and at the machine's memory. -/
def SetEndAt (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m m0 : MachineData) (σL : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop :=
    THyp Tbl.set.H S m0 C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) ∧
    TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set) (C.start .set) C.it C.sf st ∧
    (∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) ∧ WordAt m0.dmem C.it 1 0 ∧ ¬ σL.own C.it ∧
    TabGap .set S C m m0 σL (setKr C m) ∧
    (2 ≤ C.T → PoolWayNew rt C m σL l m0.dmem ∧ LinesOff C l .set) ∧ (2 ≤ C.T → ∃ σ, PoolWayNew rt C m σ l st.data.dmem)

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `SET` table's tasks' loop's start** (x86-64): from `.LBB507_213` after any way of the `MUL` table's dispatch and its
frees, with `TabIn .mul` for the runtime `σF` there and, with two threads or more, `PoolWayNew` for the lines `l`, none of them the
`SET` table's blocks, a later table's or the parts': for a call with `AppendCallSite`, the pinned code, placed at `K0`, resets
the tasks' `Vec`, stores the `SET` table's length as `end` and reaches part `0`'s head (`TOut .set`) or, with no part, the
tasks' end (`TEnd .set`): `SetStartAt` at the machine `st.data`, for `σF` and `l`. No contract is called. -/
theorem set_start_of (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (x : TabIn .mul rt S C m σF st.data.dmem)
    (hway : 2 ≤ C.T → PoolWayNew rt C m σF l st.data.dmem ∧ LinesOff C l .set)
    (hpc : st.pc = Host.addrOf (K0 + b260Offset)) (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false)
    (hrbx : reg st.data .rbx = C.sf) (hr14 : reg st.data .r14 = (C.Q .mul).pp) :
    Eventually (step1 Host.exe) (SetStartAt K0 rt S C m st.data σF l) st :=
  (tab_start_in h (by decide) (setSeg_placed hcode) set_entCode rfl x hpc hrsp hdf hrbx hr14).mono
    fun _ ⟨hy, h', hhdr, w8, hit0, hitO, gap⟩ ↦ ⟨hy, h', hhdr, w8, hit0, hitO, gap, hway⟩

/-- **The `SET` table's tasks' loop's start** (x86-64): from `.LBB507_213` after the `MUL` table's inline dispatch and frees
(`AtMDropped`, the tasks' loop's start `m0` and the lines `l`), `set_start_of`: `SetStartAt` at the machine `st.data` there, for a
runtime state `σL` and the lines `l`. No contract is called. -/
theorem append_setStart_at (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    {m0 : MachineData} {l : Nat → BitVec 64 × Nat} (hs : AtMDropped K0 rt S C m m0 l st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σL, SetStartAt K0 rt S C m st.data σL l st') st := by
  obtain ⟨σF, x, hway, hpc, hrsp, hdf, hrbx, hr14⟩ := AtTDroppedAt.tabIn hs fun _ hq ↦ hq
  exact (set_start_of hcode h x (fun hT ↦ ⟨(hway hT).1, hs.linesOff hT⟩) hpc hrsp hdf hrbx hr14).mono fun _ h' ↦ ⟨σF, h'⟩

/-- **The `SET` table's tasks' loop** (x86-64): from `SetStartAt` at `m0` and `σL`, under `grow_one`'s contract, `part_loop` with
`set_loopCode` runs the loop to its end (`SetEndAt` at the same `m0` and `σL`, with `PoolWayNew` for two threads or more) or a stop
entry (`Stp`). -/
theorem append_setTasks_at {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData} {σL : RtState} {st : MachineState}
    {l : Nat → BitVec 64 × Nat} (hs : SetStartAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ SetEndAt K0 rt S C m m0 σL l st' ∨ Stp st') st := by
  obtain ⟨hy, hcut, hhdr, -, hit, hown, g, hw⟩ := hs
  have fin : ∀ st', TEnd .set (K0 + b260Offset) rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] (C.Q .set)
      (C.start .set) C.it C.sf st' → SetEndAt K0 rt S C m m0 σL l st' := fun st' ht ↦
    ⟨hy, ht, hhdr, hit, hown, g, hw, fun hT ↦ by
      obtain ⟨-, σ, hv, hl, -⟩ := ht
      exact ⟨σ, PoolWayNew.of_loop h hT (hw hT).1 hl⟩⟩
  rcases hcut with hcut | hcut
  · exact (part_loop (Stp := Stp) set_loopCode (setSeg_placed hcode) hy hgrow _ 0 rfl st hcut).mono fun st' h' ↦ h'.imp_left (fin st')
  · exact .done _ (.inl (fin st hcut))

/-- **From the `XOR` table's inline path to the `SET` table's tasks' end** (x86-64): from `.LBB507_105` after the `XOR` table's
inline dispatch and frees (`AtXDropped`), for a call with `AppendCallSite`, the pinned code, placed at `K0`, under `grow_one`'s,
`malloc`'s, `do_reserve_and_handle`'s and `free`'s contracts: with fewer than two `MUL` tasks or threads, the `MUL` table's inline
dispatch and frees, then the `SET` table's entry and tasks' loop, to its end (`SetEndAt`, before the `SET` table's resize); or
`POOL`'s test for the `MUL` table (`MPool`, an end cut); or a stop. -/
theorem mul_xdropped_setTasks {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hfree : FreeSpec rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ m0 σL, SetEndAt K0 rt S C m m0 σL C.lines st') ∨
      (∃ σT d0, MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st') ∨ Stp st') st := by
  refine (mul_xdropped_drop (Stp := Stp) hcode hgrow hmal hres hfree h hs).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · refine (append_setStart_at hcode h h1).bind fun st2 ⟨σL, h2⟩ ↦ ?_
    exact (append_setTasks_at (Stp := Stp) hcode hgrow h h2).mono fun _ h' ↦
      h'.elim (fun h3 ↦ .inl ⟨_, σL, h3⟩) fun h3 ↦ .inr (.inr h3)
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_start_of
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_setStart_at
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.append_setTasks_at
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_setTasks
