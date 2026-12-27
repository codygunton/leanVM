module

public import ProverX64V3Clmul.Trace.Append.Body.Code

/-!
# The code of the `XOR` table's resize and copy (x86-64)

`xorRsz`: blocks 11 to 45, from the tasks' end (`.LBB507_9`) to the job (its directive 195). It holds the resize of the table's chunks
(to its directive 47) and the copy of their pointers. `xorRsv` is the call of `do_reserve_and_handle`; `b846` and `b859` call
`handle_error`. `xorTab` puts them in the form (`Tab`) that the other tables' resizes have, though this one is other code.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

def xorRsz : List Directive := b11 ++ (b12 ++ (b13 ++ (b14 ++ (b15 ++ (b16 ++ (b17 ++ (b18 ++ (b19 ++ (b20 ++ (b21 ++ (b22 ++ (b23 ++ (b24 ++ (b25 ++ (b26 ++ (b27 ++ (b28 ++ (b29 ++ (b30 ++ (b31 ++ (b32 ++ (b33 ++ (b34 ++ (b35 ++ (b36 ++ (b37 ++ (b38 ++ (b39 ++ (b40 ++ (b41 ++ (b42 ++ (b43 ++ (b44 ++ (b45))))))))))))))))))))))))))))))))))

theorem xorRsz_in_code : xorRsz.IsInfixAt code b11Offset := by
  have h45 : b45.IsInfixAt code b45Offset := b45_in_code
  have h44 := isInfixAt_append_of' b44_in_code b44_next h45
  have h43 := isInfixAt_append_of' b43_in_code b43_next h44
  have h42 := isInfixAt_append_of' b42_in_code b42_next h43
  have h41 := isInfixAt_append_of' b41_in_code b41_next h42
  have h40 := isInfixAt_append_of' b40_in_code b40_next h41
  have h39 := isInfixAt_append_of' b39_in_code b39_next h40
  have h38 := isInfixAt_append_of' b38_in_code b38_next h39
  have h37 := isInfixAt_append_of' b37_in_code b37_next h38
  have h36 := isInfixAt_append_of' b36_in_code b36_next h37
  have h35 := isInfixAt_append_of' b35_in_code b35_next h36
  have h34 := isInfixAt_append_of' b34_in_code b34_next h35
  have h33 := isInfixAt_append_of' b33_in_code b33_next h34
  have h32 := isInfixAt_append_of' b32_in_code b32_next h33
  have h31 := isInfixAt_append_of' b31_in_code b31_next h32
  have h30 := isInfixAt_append_of' b30_in_code b30_next h31
  have h29 := isInfixAt_append_of' b29_in_code b29_next h30
  have h28 := isInfixAt_append_of' b28_in_code b28_next h29
  have h27 := isInfixAt_append_of' b27_in_code b27_next h28
  have h26 := isInfixAt_append_of' b26_in_code b26_next h27
  have h25 := isInfixAt_append_of' b25_in_code b25_next h26
  have h24 := isInfixAt_append_of' b24_in_code b24_next h25
  have h23 := isInfixAt_append_of' b23_in_code b23_next h24
  have h22 := isInfixAt_append_of' b22_in_code b22_next h23
  have h21 := isInfixAt_append_of' b21_in_code b21_next h22
  have h20 := isInfixAt_append_of' b20_in_code b20_next h21
  have h19 := isInfixAt_append_of' b19_in_code b19_next h20
  have h18 := isInfixAt_append_of' b18_in_code b18_next h19
  have h17 := isInfixAt_append_of' b17_in_code b17_next h18
  have h16 := isInfixAt_append_of' b16_in_code b16_next h17
  have h15 := isInfixAt_append_of' b15_in_code b15_next h16
  have h14 := isInfixAt_append_of' b14_in_code b14_next h15
  have h13 := isInfixAt_append_of' b13_in_code b13_next h14
  have h12 := isInfixAt_append_of' b12_in_code b12_next h13
  have h11 := isInfixAt_append_of' b11_in_code b11_next h12
  exact h11

/-- `do_reserve_and_handle`'s call on the `XOR` table's chunks' `Vec` (`.LBB507_83`). -/
def xorRsv : List Directive := b96 ++ b97

/-- The `XOR` table: `RowSet.xor` at 0, 24-byte rows. -/
def xorTab : Tab := ⟨0, 393216, xorRsz, xorRsv, b846, b859, ".LRowSetAppend_83", ".LRowSetAppend_11",
  ".LRowSetAppend_689", ".LRowSetAppend_696"⟩

theorem xorTab_at [Host] {K : Nat} (hp : Placed code K) :
    xorTab.At (K + b11Offset) (K + b846Offset) (K + b96Offset) (K + b859Offset) :=
  ⟨Placed.infix hp xorRsz_in_code (append_ne_nil (ne_nil_of_length b11_length (by decide))),
    Placed.infix hp b846_in_code (ne_nil_of_length b846_length (by decide)),
    Placed.infix hp (isInfixAt_append_of' b96_in_code b96_next b97_in_code)
      (append_ne_nil (ne_nil_of_length b96_length (by decide))),
    Placed.infix hp b859_in_code (ne_nil_of_length b859_length (by decide))⟩

end

end ProverX64V3Clmul.Trace.Append.Body
