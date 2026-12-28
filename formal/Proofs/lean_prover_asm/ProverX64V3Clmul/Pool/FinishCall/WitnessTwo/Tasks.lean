module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Entry
public import ProverX64V3Clmul.Trace.Append.Body.OfCall

/-!
# The witness and the `XOR` table's tasks' loop: two parts, one task each

`tasks_premises_hold`: at the witness's entry `mEntry`, what `append_tasks` asks of the call (`AppendCallPre`) holds, so does what
the loop's proof takes of the entry (`THyp`), and the loop has two tasks to build. The tasks' `Vec` starts with no room, so
these are data for which the loop must call `grow_one`.

This is a STATIC witness of the memory, for the labels `witLabels`, which are not a placement of the code: it shows neither
a program with the pinned code nor a run, and it says nothing of `grow_one`'s contract.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl AppendCallPre)
open ProverX64V3Clmul.Trace.Append.Body (THyp append_call_pre)

public section

attribute [local instance] witLabels

/-- **The premises on the state of the `XOR` table's tasks' loop hold together at a state with two tasks to build.** -/
theorem tasks_premises_hold : ∃ C, AppendCallPre rt 336 0 208 C mEntry ∧
    THyp Tbl.xor.H 336 mEntry C.F ((C.ghost mEntry.dmem).Kd .xor) ((C.ghost mEntry.dmem).Zd .xor)
      ((C.ghost mEntry.dmem).Bd .xor) (C.Q .xor) (C.start .xor) ∧ (C.Q .xor).P = 2 ∧ (C.Q .xor).idx 2 0 = 2 :=
  have h := append_entry_holds.1.toAppendCallPre
  ⟨_, h, (append_call_pre h).thyp .xor, rfl, rfl⟩

#guard_axioms tasks_premises_hold

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
