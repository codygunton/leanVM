module

public import ProverX64V3Clmul.BitFold.Stop
import ProverAsm.Heavy

/-!
# `step_sums::<2>`'s folds: the allocations of a claim

`foldCalls`: the calls whose failures a claim names.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The calls whose failures are the claim's only stops**: the row's vector, its growth, and the two blocks of `BitFold::new`, placed at `kn`. -/
def foldCalls [Host] (k kn : Nat) : List LibSite :=
  .c "malloc" (Host.addrOf (k + 53)) VecExit :: .c "realloc" (Host.addrOf (k + 146)) VecExit :: BitFold.nullCalls kn

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2
