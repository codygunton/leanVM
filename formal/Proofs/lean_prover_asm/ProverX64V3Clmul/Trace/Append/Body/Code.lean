module

public import ProverX64V3Clmul.Trace.Append.Seg

/-!
# `RowSet::append`'s first segment (x86-64)

`xorTSeg`: the function's prologue and the `XOR` table's tasks' loop, blocks 0 to 11, from the function's own label to the
resize's first directive (`.LBB507_9`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The prologue and the `XOR` table's tasks' loop, blocks 0 to 11. -/
def xorTSeg : List Directive :=
  b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ (b8 ++ (b9 ++ (b10 ++ b11))))))))))

theorem xorTSeg_in_code : xorTSeg.IsInfixAt code b0Offset := by
  have h11 : b11.IsInfixAt code b11Offset := b11_in_code
  have h10 := isInfixAt_append_of' b10_in_code b10_next h11
  have h9 := isInfixAt_append_of' b9_in_code b9_next h10
  have h8 := isInfixAt_append_of' b8_in_code b8_next h9
  have h7 := isInfixAt_append_of' b7_in_code b7_next h8
  have h6 := isInfixAt_append_of' b6_in_code b6_next h7
  have h5 := isInfixAt_append_of' b5_in_code b5_next h6
  have h4 := isInfixAt_append_of' b4_in_code b4_next h5
  have h3 := isInfixAt_append_of' b3_in_code b3_next h4
  have h2 := isInfixAt_append_of' b2_in_code b2_next h3
  have h1 := isInfixAt_append_of' b1_in_code b1_next h2
  have h0 := isInfixAt_append_of' b0_in_code b0_next h1
  exact h0

/-- **The segment, placed.** -/
theorem xorTSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xorTSeg (K + b0Offset) :=
  Placed.infix hp xorTSeg_in_code (append_ne_nil (ne_nil_of_length b0_length (by decide)))

end

end ProverX64V3Clmul.Trace.Append.Body
