module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.SetClear
public import ProverX64V3Clmul.Trace.Append.Body.TabFree

/-!
# From the `SET` table's tasks' loop's start to its `POOL` test, between two dispatches (x86-64)

`set_start_pub` (`mul_start_pub` for the `SET` table, with the lock's facts): from `SetStartAt` at any machine `m0`, runtime `σL`
and lines `l`, the tasks' loop (`append_setTasks_at`), then the resize, the copy, the job's head and `IN_TASK`'s test
(`set_end_pub`), to the inline path (`SInline`) or `POOL`'s test (`SPool`), with the loop's end facts (`SLoopEndAt`) from the same
`m0`, `σL` and `l`. With two threads or more the dispatch lock free, `Pool::entry` closed and the result mutex free at `m0`
are so there (`PoolWayFreeNew`): the `Pool`'s bytes are `m0`'s (`SPubAt.pool`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `Pool`'s bytes at the `SET` table's publication** (`SPubAt`, its `POOL` test or inline path) are the tasks' loop's
start's: `TLoopEndAt.pool`, the job's head's writes (`sJobW`, the call's stack) and `IN_TASK`'s set are off them. -/
theorem SPubAt.pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {k : Nat} {σT : RtState} {d0 : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l)
    {σ : RtState} {st : MachineState} (hs : SPubAt k rt S m (setKr C m) (tblCtx C .set σT d0) σ st) :
    ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨s, r15, hj, -, -, -, -, -, -, -, hso, -⟩ := hs
  obtain ⟨-, hc, cp, dp, dJ, a, -, -, hsJ, -⟩ := hj
  intro q hq
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  obtain ⟨eJ, -, hlo, nL⟩ := TLoopEndAt.pool h hT hE a q hq
  refine (hso q fun hi ↦ nL (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩)).trans ((hsJ q fun h' ↦ ?_).trans eJ)
  exact h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦ hlo (callSt_low hF h')

/-- **From the `SET` table's tasks' loop's start to its `IN_TASK` test and beyond** (x86-64): from `SetStartAt` at `m0`, `σL` and
`l`, with two threads or more the dispatch lock free, `Pool::entry` closed and the result mutex free at `m0`, for a call with
`AppendCallSite`, the pinned code, placed at `K0`, under `grow_one`'s, `malloc`'s and `do_reserve_and_handle`'s contracts: the
`SET` table's inline path (`SInline`) or `POOL`'s test (`SPool`), for the resize's context at the tasks' end and the job's
runtime `σ`, with the loop's end facts from `m0`, `σL`, `l` (`SLoopEndAt`) and, with two threads or more, `PoolWayFreeNew` at `σ` for
`l`; or a stop. -/
theorem set_start_pub {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m)
    {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st1 : MachineState}
    (h1 : SetStartAt K0 rt S C m m0 σL l st1)
    (hfr : 2 ≤ C.T → LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σT d0 hv σ, SLoopEndAt rt S C m σT d0 m0 σL hv l ∧
      (SInline K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st' ∨
        SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st') ∧
      (2 ≤ C.T → PoolWayFreeNew rt C m σ l st'.data.dmem)) ∨ Stp st') st1 := by
  refine (append_setTasks_at (Stp := Stp) hcode hgrow h h1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  swap
  · exact .done _ (.inr h2)
  obtain ⟨σT, hv, hl, hfm, hdone, hw⟩ := set_end_pub (Stp := Stp) hcode hmal hres h h2
  have hE := h2.loopEnd hl hfm hdone
  refine hw.mono fun st3 h3 ↦ h3.imp_left fun ⟨σ, hs, hway⟩ ↦ ⟨σT, _, hv, σ, hE, hs, fun hT ↦ ?_⟩
  have keep := SPubAt.pool h hT hE (hs.elim (fun x ↦ x.2.2) fun x ↦ x.2.2.2)
  obtain ⟨hlf, hcl, hrf⟩ := hfr hT
  exact ⟨hway hT, hlf.of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    hcl.of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    hrf.of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SPubAt.pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_start_pub
