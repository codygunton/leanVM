import ProverX64V3Clmul.KeccakGkr.PolyEval.Spec
import ProverAsm.Heavy

/-!
# C9.07: the tables of `PolyEval`

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr

/-- **C9.07: `PolyEval::new`.** With `powers` and the library's contracts, the constructor returns the tables of the point `s` (`PolyEvalPost`), or stops at a failed allocation (`AllocAbort`), not at an overflow or a panic. That `s` is the sampled challenge, and the later
use of the tables, are C9.13. -/
def PolyEvalSetup [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k kp σ s, Placed PolyEvalNew.code k → Placed ProverX64V3Clmul.Field.FieldPowers.code kp →
    MallocSpec rt S → MemsetSpec rt S → MemmoveSpec rt S → FreeSpec rt S →
    ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! PolyEvalNew.entryLabel)
    (PolyEval.PolyEvalPre rt S σ s) (PolyEval.PolyEvalPost rt S σ s)

theorem PolyEvalSetup_holds [Host] {rt S} : PolyEvalSetup rt S :=
  fun _ _ σ s h1 h2 h3 h4 h5 h6 ↦ PolyEval.polyEval_spec_placed h1 h2 h3 h4 h5 h6 σ s

#guard_axioms PolyEvalSetup_holds

end Deployment.C9.Target
