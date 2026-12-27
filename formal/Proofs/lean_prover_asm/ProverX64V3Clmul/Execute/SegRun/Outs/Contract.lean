module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec

/-!
# The outputs' blocks (x86-64)

`outsBlocks`: the blocks of the first `n` outputs, in order.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (SegOut)

@[expose] public section

/-- The blocks of outputs `0` to `n - 1`. -/
def outsBlocks (bl : Nat → List Region) (n : Nat) : List Region := (List.range n).flatMap bl

end

end ProverX64V3Clmul.Execute.SegRun
