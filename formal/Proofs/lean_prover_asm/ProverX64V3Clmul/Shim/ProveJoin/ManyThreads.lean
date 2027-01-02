module

public import ProverAsm.Runtime.X64.AllocStop

/-!
# The end of an execution that has too many threads

`mle_eval_par` takes a `Vec` with room for each thread. With `2 ^ 56` threads or more its size in bytes can be too large for a `Vec`, and then std ends the process with no request for memory. No contract bounds the count of threads, so this is an end of its own.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The process ended for its threads at the place `j`**: `r` is at a handler of std that ends the process, and at `j` or before `TOPOLOGY` has a count of `2 ^ 56` threads or more. -/
def ManyThreads [Kraken.Labels] (r : Nat → MachineState) (j : Nat) : Prop :=
  AtStop (r j) ∧ ∃ i ≤ j, ∃ T, TopologyAt T (r i).data.dmem ∧ ¬ FewThreads T

end

end ProverX64V3Clmul.Shim.ProveJoin
