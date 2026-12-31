module

public import ProverX64V3Clmul.Hints.Init

/-!
# The constants that `Rows/CPool.lean` copies

Apart from the rows, so that the real-run program does not import these proofs: a change of the original is seen here.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open ProverX64V3Clmul

/-- `le` of C12.08: `initStack Sc = Sc + 1376 + 112 + 48`. -/
example (S : Nat) : ProverX64V3Clmul.Hints.Init.initStack S = S + 1376 + 112 + 48 := rfl

end ProverX64V3Clmul.Runtime.RealRun
