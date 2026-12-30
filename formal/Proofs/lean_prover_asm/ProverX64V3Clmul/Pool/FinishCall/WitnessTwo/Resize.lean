module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Entry
public import ProverX64V3Clmul.Trace.Append.Body.OfCall

/-!
# The witness and the `XOR` table's resize: from no chunk to one

`resize_premises_hold`: at the witness's entry `mEntry`, what `append_resize` asks of the call (`AppendCallPre`) holds, so does what
the resize takes of the table at the entry (`RTab`). The table has no chunk and its buffer has capacity `0`, and the two parts'
rows need one chunk. So these are data for which the resize must call `do_reserve_and_handle` and then `malloc`.

There is no old buffer here, so THE CASE WHERE THE RESIZE GIVES ONE BACK HAS NO WITNESS. This is a static witness of the memory,
for the labels `witLabels`, which are not a placement of the code; it says nothing of the callees' contracts.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl AppendCallPre chunksOf)
open ProverX64V3Clmul.Trace.Append.Body (RTab append_call_pre)

public section

attribute [local instance] witLabels

/-- **The premises on the state of the `XOR` table's resize hold together at a state where it must allocate one chunk.** -/
theorem resize_premises_hold : ∃ C, AppendCallPre rt 336 0 208 C mEntry ∧
    RTab .xor mEntry ((C.ghost mEntry.dmem).Krd .xor) ((C.ghost mEntry.dmem).Zd .xor) ((C.ghost mEntry.dmem).Bd .xor)
      (C.start .xor) (C.sf + BitVec.ofNat 64 Tbl.xor.H) (C.c0 .xor) (C.cp0 .xor) (C.hc0 .xor) ∧
    C.c0 .xor = 0 ∧ (C.hc0 .xor).cap = 0 ∧ chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 1 :=
  have h := append_entry_holds.1.toAppendCallPre
  ⟨_, h, (append_call_pre h).rtab .xor, rfl, rfl, rfl⟩

#guard_axioms resize_premises_hold

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
