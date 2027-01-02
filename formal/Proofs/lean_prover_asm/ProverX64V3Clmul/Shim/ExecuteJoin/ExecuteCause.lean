import ProverX64V3Clmul.Shim.ExecuteJoin.ExecuteWith

/-!
# `execute_with` in one execution, from two open causes (x86-64)

`executeWith_ends` is proved: from its call `execute_with` comes to its return with the executor's result, or to a failed allocation, or to a stop inside a setup of the thread pool. Two things are not in the contracts of its callees, and here are open premises:

- **`CauseOfExecute`**: where an allocation has failed, this execution asked for memory and got none, or it is inside a dispatch to the pool, where the request can be another thread's;
- **`SetupStopHere`**: a stop inside a setup is one of this execution, which has entered the setup and not left it. `PoolEnd` says it only of some run from the entry.

**`executeWithOn_of_causes`**: `ExecuteWithOn` from these two alone.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Closed (End Inside NoMemory)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

section
variable [Host]

/-- **The call of `execute_with` in the execution `r`**, at the place `i`, which starts at the entry. -/
structure ExecuteCall (c : Call) (k ke : Nat) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m2 m : MachineData) (run : Run) (r : Nat → MachineState) (i : Nat) : Prop where
  placed : AllPlaced
  legal : c.Legal
  execute : AtExecute c k σ M t p bl m2
  call : AtExecuteWith c ke σ M t p bl m2 ⟨m, Kraken.label! executeWithLabel⟩
  ran : Ran c.x p run
  trace : Trace r
  start : r 0 = c.start
  here : r i = ⟨m, Kraken.label! executeWithLabel⟩

/-- **The cause of a failed allocation, open.** If `r` comes to one after the call, then it comes to a place where it returns, or where an allocation has failed with its cause, or to a stop inside a setup. -/
def CauseOfExecute : Prop := ∀ c k ke σ M t p bl m2 m run r i, ExecuteCall c k ke σ M t p bl m2 m run r i → ∀ j, i ≤ j → AllocAbort (r j) →
  ∃ j, i ≤ j ∧ ((BackFrom m (r j) ∧ WithBack c σ M t p m2 m run (r j).data) ∨ (AllocAbort (r j) ∧ (NoMemory r 0 j ∨ ∃ i, Inside r drainLabel i j)) ∨ PoolEnd c c.start (r j))

/-- **The place of a stop inside a setup, open.** If `r` comes after the call to a state in which some run from the entry stops inside a setup, then `r` comes to a place where it returns, or to an end of the end statement, which names the setup that `r` itself is in. -/
def SetupStopHere : Prop := ∀ c k ke σ M t p bl m2 m run r i, ExecuteCall c k ke σ M t p bl m2 m run r i → ∀ (e : BitVec 64) j, i ≤ j → PoolEnd c c.start (r j) →
  ∃ j, i ≤ j ∧ ((BackFrom m (r j) ∧ WithBack c σ M t p m2 m run (r j).data) ∨ End e r j)

/-- **`ExecuteWithOn` from the two causes alone.** -/
theorem executeWithOn_of_causes (h1 : CauseOfExecute) (h2 : SetupStopHere) : ExecuteWithOn := by
  intro c k ke σ M t p bl m2 m run hl hc ha hw hrun r e hr h0 i hi
  have C : ExecuteCall c k ke σ M t p bl m2 m run r i := ⟨hl, hc, ha, hw, hrun, hr, h0, hi⟩
  obtain ⟨j, hj, h⟩ := (executeWith_ends c k ke σ M t p bl m2 m run hl hc trivial ha hw hrun (h0 ▸ hi ▸ hr.runs (Nat.zero_le i))).along_trace hr (by rw [h0]; exact hc.thread) hi
  rcases h with h | h | h
  · exact ⟨j, hj, .inl h⟩
  · obtain ⟨j, hj, h | ⟨h, hn | ⟨_, hin⟩⟩ | h⟩ := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ C j hj h
    · exact ⟨j, hj, .inl h⟩
    · exact ⟨j, hj, .inr (.memory hn ⟨h.1, h.2.1⟩)⟩
    · exact ⟨j, hj, .inr (.taskMemory hin ⟨h.1, h.2.1⟩)⟩
    · exact h2 _ _ _ _ _ _ _ _ _ _ _ _ _ C e j hj h
  · exact h2 _ _ _ _ _ _ _ _ _ _ _ _ _ C e j hj h

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeWithOn_of_causes
