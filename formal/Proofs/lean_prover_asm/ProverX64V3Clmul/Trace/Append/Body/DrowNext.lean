module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.TabFrees
public import ProverX64V3Clmul.Trace.Append.Body.DrowTab
public import ProverX64V3Clmul.Trace.Append.Body.MulFix
public import ProverX64V3Clmul.Trace.Append.Body.TabEntry

/-!
# A table of 24-byte rows, from its entry to its publication, and its inline path to the next table's entry (x86-64)

For any table `D` whose code is `DrowTab.Ok` (`DEREF`, `JUMP`; `MUL` has it too), after a table `tb`:

- `DrowTab.Ok.pub_at`: from `D`'s entry (`NextAt tb D.t`) through its tasks' loop, resize, copy, job's words and `IN_TASK`'s test, to
  its inline path (`TabInline`) or `POOL`'s test (`TabPool`), with the loop's end facts (`TLoopEndAt`) from the machine at the entry.
- `DrowTab.Ok.inline_next`: from the inline path through the rows, the dispatch's end and the frees to the next table's entry
  (`NextAt D.t nx`).

The pooled path from `TabPool` on is not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {D : DrowTab}

/-- **From a table's entry to its `IN_TASK` test and beyond** (x86-64): from `NextAt tb D.t` at `D`'s entry, for a call with
`AppendCallSite`, the pinned code placed at `K0`, under `grow_one`'s, `malloc`'s and `do_reserve_and_handle`'s contracts: the inline
path (`TabInline`) or `POOL`'s test (`TabPool`), for the resize's context at the tasks' end, with the loop's end facts from the
machine `st.data` at the entry, the runtime `σF` and the lines `l` there (`TLoopEndAt`); or a stop. -/
theorem DrowTab.Ok.pub_at {Stp : MachineState → Prop} [AllocEnds Stp] (O : D.Ok) (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m)
    {tb : Tbl} (hnx : D.t.idx = tb.idx + 1) {st : MachineState} {σF : RtState} {l : Nat → BitVec 64 × Nat}
    (hs : NextAt tb D.t (K0 + D.oT) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σT d0 hv, TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 st.data σF hv l ∧
      (TabInline D.lIn (K0 + D.oR) rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st' ∨
        TabPool (K0 + D.oP) (K0 + D.oR) rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st')) ∨ Stp st') st := by
  have hp := O.pT hcode
  have hA := O.at_ hcode
  obtain ⟨lb, h1, h2⟩ := O.endT
  refine (tab_start_of h hnx hp O.ent O.rPart hs).bind fun st1 hs1 ↦ ?_
  refine (tab_tasks_at (Stp := Stp) hp O.loop hgrow hs1).bind fun st2 hs2 ↦ ?_
  rcases hs2 with ⟨-, hE, hhdr, hit, hown, g, hw⟩ | hs2
  · have x := tab_end_pub (Stp := Stp) O.H O.cbT O.rsz O.mal O.copy hA ((hp.label h1).symm.trans (hA.seg.label h2)) O.job O.pub
      (O.pP hcode) (by rw [Nat.add_assoc, O.kJob]) hmal hres h (K := tabKr D.t C m) (fun _ hk hi ↦ ⟨hk, hi⟩) hE hhdr g hown hit
      fun hT ↦ ⟨(hw hT).1.way, (hw hT).2⟩
    rw [O.inM] at x
    exact x
  · exact .done _ (.inr hs2)

/-- **A table's inline path to the next table's entry** (x86-64): from `TabInline` (fewer than two tasks or threads), after the
tasks' loop from its start `m0` for the lines `l` (`TLoopEndAt`), under `free`'s contract, to `D`'s next table's entry
(`NextAt D.t nx`) for the frees' last runtime and the lines `l`: with two threads or more, if the dispatch lock is free,
`Pool::entry` closed and the result mutex free at `m0`. -/
theorem DrowTab.Ok.inline_next (O : D.Ok) (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    {nx : Tbl} (hnx : D.t.idx ≤ nx.idx) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT dT m0 σL hv l) {T : Nat} {st : MachineState}
    (hs : TabInline D.lIn (K0 + D.oR) rt S m (tabKr D.t C m) (tblCtx C D.t σT dT) T st)
    (hfr : 2 ≤ C.T → LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σF, NextAt D.t nx (K0 + D.oN) rt S C m σF l st') st := by
  have hP := h.toAppendCallPre
  refine (tab_inline_end O.kind O.inl O.xl O.fix O.endM O.endL (O.pI hcode) O.inIL (O.pL hcode) O.headL (O.pE hcode)
    (O.pE' hcode) O.endE hP hE hs).bind fun st1 h1 ↦ ?_
  obtain ⟨σT', dT', σL', hv', σ, hc, cp, dp, dJ, md, d203, hE', r, hk, hm, hx⟩ := h1
  have hK : ∀ q, tabKr D.t C m q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr D.t q := fun q hq ↦
    ⟨hq.2, by obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq; exact hnh D.t ht'⟩
  have d := tab_drop_at (tb := D.t) h hfree O.nkec (by rw [O.kind]; decide) (by rw [O.kind]; decide) hK O.drop (O.pD hcode)
    (fc := xFC) (by have := O.kDrop; show K0 + D.oE + 44 = _; omega) hE' (r.toT O.kind hP hE') hk (by rw [O.kind]; exact hm) hx
  rw [Nat.add_assoc, O.kNext] at d
  exact d.mono fun _ h2 ↦ AtTDroppedAt.next h h2 (fun _ hq ↦ hq) hnx hfr

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DrowTab.Ok.pub_at
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DrowTab.Ok.inline_next
