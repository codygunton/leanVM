module

public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Runtime.GrowOneAbort

/-!
# The rows' chunks fit

A table has one chunk for each started `CHUNK = 2 ^ 14` rows, and its row count is a 64-bit word: at most `2 ^ 50` chunks. So `grow_one` on a full `Vec` of
chunks never overflows its capacity (`RowsAt.outer_fits`), without a bound on the run's steps.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverX64V3Clmul.Runtime

public section

/-- **A full `Vec` of chunks can double.** -/
theorem RowsAt.outer_fits {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n)
    (he : h.outer.cap.toNat = h.chunks.length) : GrowFits 24 h.outer := by
  refine .of_lt (by decide) ?_
  have h1 : n < 2 ^ 64 := by have := E1.wordAt_lt H.2.1; simpa using this
  have h2 : h.chunks.length = (n + 16384 - 1) / 16384 := H.2.2.1
  omega

end

#guard_axioms RowsAt.outer_fits

end ProverX64V3Clmul.Execute.WalkMem
