import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Run
import ProverAsm.Heavy

/-!
# C9.08: the sums of `SkipBlock::run`

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr

/-- **C9.08: the groups of one block.** In the closure of the skip stage, from the cleared sums (`b51`) under `StageIn`, the run reaches `b127` with the sums of `SkipBlock::run` over both halves, or stops. The weighted sums and
the protocol of the layer are C9.13. -/
def SkipAccumulate [Host] (k : Nat) : Prop := Placed SkipClmulSkipBlockClosure1.code k → Skip.StageSpec k

theorem SkipAccumulate_holds [Host] {k} : SkipAccumulate k := Skip.Stage.stageSpec

#guard_axioms SkipAccumulate_holds

end Deployment.C9.Target
