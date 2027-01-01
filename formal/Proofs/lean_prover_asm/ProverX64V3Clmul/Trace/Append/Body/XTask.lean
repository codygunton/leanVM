module

public import ProverX64V3Clmul.Trace.Append.Body.XJob

/-!
# The `XOR` table's inline tasks, one by one (x86-64)

From the inline path's entry (`AtXTask0`, `.LBB507_69`, task `0`), `RowSet::append` runs the `XOR` dispatch's closure inline, a
task at a time (`XLoop.lean`), on the job of `xLayout` whose invariant the head's state gives (`XHead.ctx`):

- `AtXTask K0 … t`: task `t`'s head (`.LBB507_69`): the head's state `XHead` at a memory `m0` (the loop's start), and from `m0`
  the tasks before `t` written, outside the spill slot at `F + 32` (`XOuter`);
- `AtXEnd`: the tasks done, at `.LBB507_95` (`XDone`), after one task at least. With no task the entry goes to `.LBB507_95` too,
  but as `AtXNone`, `m0`'s state itself.

`append_xtask` runs one task: to task `t + 1`'s head, or to `AtXEnd` after the last. `append_xloop` runs them all. No contract is
called and no premise is taken but the call's: each bounds check's panic (`.LBB507_647` to `.LBB507_649`) is not reached, by the
job's invariant (the task's index below the tasks' length, each row's pc below its part's offsets' count, each row's chunk one
of the table's).

`IN_TASK` stays `1` (`AtXTask.inTask`, `AtXEnd.inTask`): the loop writes rows and the spill slot only, and `IN_TASK` is in
neither. The code clears it at `.LBB507_95`, which is not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **Task `t`'s head in the `XOR` table's inline loop** (`.LBB507_69`, the function placed at `K0`): fewer than two tasks or
threads, `t` below the task count; the head's state at the loop's start `m0` (`XHead`), and from there the tasks before `t`
written (`XOuter`). -/
def AtXTask (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (t : Nat) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2 m0, ((C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) ∧
    t < (C.Q .xor).idx (C.Q .xor).P 0 ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0 ∧
    XOuter (K0 + b74Offset) (xLayout C hv dp cp) C.F m0 t st

/-- **The `XOR` table's inline tasks done** (`.LBB507_95`), one task at least: the head's state at the loop's start `m0`, and
from there every task's rows written (`XDone`). -/
def AtXEnd (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2 m0, ((C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) ∧
    0 < (C.Q .xor).idx (C.Q .xor).P 0 ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0 ∧
    XDone (xLayout C hv dp cp) C.F m0 st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **Task `0`'s head** is the inline path's cut `AtXTask0`. -/
theorem AtXTask0.task (hcode : Placed code K0) {st : MachineState} (hs : AtXTask0 rt S C m st) :
    AtXTask K0 rt S C m 0 st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc, hfew, hpos, r, hrax, hrdi, -⟩ := hs
  refine ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, st.data, hfew, hpos, r,
    hpc.trans ((xLoopSeg_placed hcode).label rfl), ⟨r.frame.rsp, r.frame.df, hrax, hrdi, r.r15⟩, fun _ h ↦ h,
    fun q _ ↦ ?_⟩
  rw [show doneTo .drow (xLayout C hv dp cp) 0 0 0 st.data.dmem = st.data.dmem by simp [doneTo]]

/-- **One task of the `XOR` table's inline loop** (x86-64): from task `t`'s head, for a call with `AppendCallPre`, the pinned
code, placed at `K0`, writes task `t`'s rows and reaches task `t + 1`'s head, or `.LBB507_95` after the last task (`AtXEnd`).
No contract is called: it takes no premise but the call's. -/
theorem append_xtask (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {t : Nat} {st : MachineState}
    (hs : AtXTask K0 rt S C m t st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtXTask K0 rt S C m (t + 1) st' ∨ AtXEnd rt S C m st') st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, ht, r, hx⟩ := hs
  have hn64 : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ^ 64 := by
    have := r.frame.le
    have := hv.cap.isLt
    omega
  refine (xl_task (xLoopSeg_placed hcode) (r.ctx h) hn64 ht hx).mono fun st' h' ↦ ?_
  split at h'
  · exact .inr ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, by omega, r, h'⟩
  · next e =>
    have e' : ¬ t + 1 = (C.Q .xor).idx (C.Q .xor).P 0 := e
    exact .inl ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, by omega, r, h'⟩

/-- **The `XOR` table's inline loop** (x86-64): from task `t`'s head, every task's rows written, to `.LBB507_95`. -/
theorem append_xloop (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {t : Nat} {st : MachineState}
    (hs : AtXTask K0 rt S C m t st) : Eventually (step1 Host.exe) (AtXEnd rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, ht, r, hx⟩ := hs
  have hn64 : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ^ 64 := by
    have := r.frame.le
    have := hv.cap.isLt
    omega
  exact (xl_loop (xLoopSeg_placed hcode) (r.ctx h) hn64 ht hx).mono fun st' h' ↦
    ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, by omega, r, h'⟩

/-- **`IN_TASK` is `1` at every task's head.** -/
theorem AtXTask.inTask (h : AppendCallPre rt S Sw Sd C m) {t : Nat} {st : MachineState} (hs : AtXTask K0 rt S C m t st) :
    WordAt st.data.dmem C.it 1 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, hm⟩ := hs
  exact r.inTask.of_agree fun i hi ↦ r.itKept h hm (inRange_off0 hi (by decide))

/-- **`IN_TASK` is `1` when the inline tasks are done**, at `.LBB507_95`, before the code clears it. -/
theorem AtXEnd.inTask (h : AppendCallPre rt S Sw Sd C m) {st : MachineState} (hs : AtXEnd rt S C m st) :
    WordAt st.data.dmem C.it 1 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, hm⟩ := hs
  exact r.inTask.of_agree fun i hi ↦ r.itKept h hm (inRange_off0 hi (by decide))

end

end

#guard_axioms AtXTask0.task
#guard_axioms append_xtask
#guard_axioms append_xloop
#guard_axioms AtXTask.inTask
#guard_axioms AtXEnd.inTask

end ProverX64V3Clmul.Trace.Append.Body
