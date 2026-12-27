module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `rows`: what its code needs and `RowsPre` does not say

`RowsMore` is a premise of the proof beside the trusted `RowsPre`. It is in `ProverAsm.Commit.X64.Rows`, and no trusted
text has it. Each caller gives it.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **What `rows` needs and `RowsPre` does not say**:

- `dispatch`: the call dispatches in its own code. It reads the `tls_index` of `IN_TASK`, and it panics if the
  dispatcher's `IN_TASK` is not 0;
- `arg`: the number of positions is a word of the caller's stack, above the return address. `RowsPre` says that it is
  mapped. It is not the runtime's, and the result is apart from it. The arm that rebuilds sub-blocks reads it again
  after its allocations;
- `size`: the result's bytes are at most `isize::MAX`. The code multiplies the positions by `num_ntts` with no test of
  the product, so a product that wraps gives a small buffer;
- `dim`: the domain has more than one row. `run_layers` asks it;
- `fits`: the whole codeword is at most `2^61` words, so no product of a row's number and `num_ntts` wraps;
- `subBlocks`: the words of a codeword kept before its deep layers (tag 1) are `2^e` rows, and no fewer than the
  `2^(N - deep)` rows of a sub-block. A claim takes one sub-block of them, and it panics if the words end inside it. -/
structure RowsMore [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (N numNtts : Nat) (positions : List Nat) (m : MachineData) : Prop where
  dispatch : InlineDispatchPre S σ T pool wp sc rowsVtables m
  arg : OffStack m S (off (rspOf m) 8) 8 ∧ (∀ i < 8, ¬ σ.own (off (off (rspOf m) 8) i)) ∧
    Apart (off (rspOf m) 8) 8 (reg m .rdi) 24
  size : 8 * (positions.length * numNtts) < 2 ^ 63
  dim : 0 < N
  fits : numNtts * 2 ^ N ≤ 2 ^ 61
  subBlocks : UsizeAt m.dmem (reg m .rdx) 1 → ∀ deep, UsizeAt m.dmem (off (reg m .rdx) 32) deep →
    ∃ e, N - deep ≤ e ∧ wordOf m.dmem (off (reg m .rdx) 64) 8 = numNtts * 2 ^ e

end

end ProverAsm.Commit.X64.Rows
