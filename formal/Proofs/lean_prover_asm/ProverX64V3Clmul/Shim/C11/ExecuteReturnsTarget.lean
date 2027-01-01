import ProverX64V3Clmul.Shim.ExecuteJoin.Pieces
import ProverAsm.Heavy

/-!
# C11.06 and C11.07 for Execute: each return has its cause, and keeps the caller's state

- **`ClassifyExecuteReturns`** (C11.06): the first time that a call of `leanvm_prover_execute` is at its return address, it has one of the ways of `Way`, or the call was at an end with a name before.
- **`ExecuteAbiFrame`** (C11.07): each call comes to its return with the caller's state kept, or to an end with a name.

**Both are corollaries of Execute's join** (`first_return`, `entry_return`), and the rows have no proof of their own. So they have its four open premises: `CauseOfStart`, `CauseOfExecute`, `SetupStopHere`, `AgainOn`.

**This is the half of Execute.** The rows speak of both entries. Prove's half is in `Shim/ProveJoin/`.
-/

namespace Deployment.C11.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.Hrk (Seen)
open ProverAsm.Statement.Closed (End NoMemory NotLeft)
open ProverX64V3Clmul.DispKit (BackFrom Trace)
open ProverX64V3Clmul.Shim.ExecuteJoin

/-- C11.06, Execute · **The first time that the call is at its return address, its status has its cause, or an end with a name was before.**

`n` is this first time: `NotLeft r n` says that no place before is at the return address, at whatever RSP.

- `ExecuteOutcome`: the status and the output are right for the input.
- `NoMemory` with the status 4: a request for memory in this call got none.
- `Way`: status 4 comes from inside `start`; status 0 or 3 from a run of `cpu::execute::execute`, with its words; status 32 to 41 from its fault, with the PC. **No way has the status 1, 2 or 16 to 19** (`way_status`).

`AtExit`: the library's contracts hold also where data stands in place of the code at the return address. So no function of the library runs that code on its way. -/
def ClassifyExecuteReturns [Host] : Prop :=
  ∀ (c : Call), AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → AtExit c r V e → r 0 = c.start →
    ∀ n, (r n).pc = retOf c.m → NotLeft r n →
      (∃ j ≤ n, End e r j) ∨
      (ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap (r n).data.dmem (status (r n).data) ∧ (status (r n).data = 4 → NoMemory r 0 n) ∧ Way c r n)

/-- C11.07, Execute · **Each call comes to its return with the caller's state kept, or to an end with a name, and was not at the return address before.**

`BackFrom`: the return address and RSP. `Returned`: the callee-saved registers and the direction flag; the memory changed only in the output, the buffer, the stack and what is not the caller's; what was mapped is mapped; and a later call finds the state that it needs. -/
def ExecuteAbiFrame [Host] : Prop :=
  ∀ (c : Call), AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → AtExit c r V e → r 0 = c.start →
    ∃ j, NotLeft r j ∧ (End e r j ∨ BackFrom c.m (r j) ∧ Returned c (r j).data)

/-- **The statuses of the ways**: 0, 3, 4, or 32 to 41. -/
theorem way_status [Host] {c : Call} {r : Nat → MachineState} {n : Nat} (h : Way c r n) : status (r n).data ∈ [0, 3, 4] ∨ 32 ≤ status (r n).data ∧ status (r n).data ≤ 41 := by
  cases h with
  | refused _ _ _ _ _ s _ => exact .inl (by simp [s])
  | ran _ _ _ _ _ _ w =>
    refine .inl ?_
    have h := w.2
    split at h
    · simp [h.1]
    · simp [h.1]
  | @faulted _ _ e _ _ _ _ _ _ _ _ s _ =>
    rw [s]
    refine .inr ?_
    cases e.fault <;> simp [ProverAsm.Model.Shim.faultStatusOf]

/-- The first return, from the four open pieces. -/
private theorem first [Host] (cause : ∀ [Host], CauseOfStart) (causeExecute : ∀ [Host], CauseOfExecute) (setup : ∀ [Host], SetupStopHere) (again : ∀ [Host], AgainOn) : FirstReturn :=
  first_return (entry_return entry_to_start (startEnds_of_cause cause) started_ok started_refused to_execute_with (executeWithOn_of_causes causeExecute setup) from_execute_with
    ProverX64V3Clmul.Shim.ExecuteExit.success_returns ProverX64V3Clmul.Shim.ExecuteExit.fault_returns again)

theorem classifyExecuteReturns_of_pieces [Host] (cause : ∀ [Host], CauseOfStart) (causeExecute : ∀ [Host], CauseOfExecute) (setup : ∀ [Host], SetupStopHere) (again : ∀ [Host], AgainOn) :
    ClassifyExecuteReturns := by
  intro c hl hc r V e hr A h0 n hn hf
  obtain ⟨j, hj, h⟩ := first cause causeExecute setup again c hl hc r V e hr A h0
  have e0 : retOf (r 0).data = retOf c.m := by rw [h0]; rfl
  have hle : j ≤ n := Nat.le_of_not_lt fun hlt ↦ hj n hlt (hn.trans e0.symm)
  rcases h with h | h
  · exact .inl ⟨j, hle, h⟩
  · have : j = n := Nat.le_antisymm hle (Nat.le_of_not_lt fun hlt ↦ hf j hlt (h.back.1.trans e0.symm))
    subst this
    exact .inr ⟨h.outcome, h.refused, h.way⟩

theorem executeAbiFrame_of_pieces [Host] (cause : ∀ [Host], CauseOfStart) (causeExecute : ∀ [Host], CauseOfExecute) (setup : ∀ [Host], SetupStopHere) (again : ∀ [Host], AgainOn) :
    ExecuteAbiFrame := fun c hl hc r V e hr A h0 ↦
  let ⟨j, hj, h⟩ := first cause causeExecute setup again c hl hc r V e hr A h0
  ⟨j, hj, h.imp_right fun h ↦ ⟨h.back, h.returned⟩⟩

#guard_axioms way_status
#guard_axioms classifyExecuteReturns_of_pieces
#guard_axioms executeAbiFrame_of_pieces

end Deployment.C11.Target
