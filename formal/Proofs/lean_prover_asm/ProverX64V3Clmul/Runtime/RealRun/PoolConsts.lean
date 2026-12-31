module

public import ProverX64V3Clmul.Hints.Init
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import ProverAsm.Commit.X64.Ood.Entry.Geo
public import ProverAsm.Transcript.X64Tier.SampleVec.Exec
public import ProverX64V3Clmul.Runtime.RealRun.Commit

/-!
# The constants that rows copy

Apart from the rows, so that the real-run program does not import these proofs: a change of the original is seen here.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open ProverX64V3Clmul NativeRustcX64

/-- `le` of C12.08: `initStack Sc = Sc + 1376 + 112 + 48`. -/
example (S : Nat) : ProverX64V3Clmul.Hints.Init.initStack S = S + 1376 + 112 + 48 := rfl

/-- `le#2` of C1.07. -/
example (S : Nat) : ProverX64V3Clmul.Mle.EvalPar.closedStack S = 1744 + (max S 24 + 152 + ProverAsm.Runtime.drainFrame) := rfl

/-- `le#3` of C1.07. -/
example : ProverAsm.Transcript.X64Tier.SampleVec.frameSize = 112 := rfl

/-- `OodEntry`'s read-only regions. -/
example [h : Host] (s : Stop) : ProverAsm.Commit.X64.Ood.Entry.oodRo = oodRoAreas h s := rfl

/-- `OodEntry`'s frame. -/
example (s : Stop) : ProverAsm.Commit.X64.Ood.Entry.frameR s.data = (s.frameAt 8, 2880) := rfl

end ProverX64V3Clmul.Runtime.RealRun
