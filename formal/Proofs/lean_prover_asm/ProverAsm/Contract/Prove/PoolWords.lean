module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The words of the memory that name a pool (x86-64)

`PoolWords`: `POOL`'s address and its `Once`, and the workers' address in the pool. What follows from them is in `PoolStays.lean`, which has more imports.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The words that name the pool `p` with the workers `wp`.** -/
def PoolWords [Kraken.Labels] (p wp : BitVec 64) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d (addrOf poolLabel) 8 p.toNat ∧ ProverAsm.Runtime.WordAt d (addrOf poolLabel + 8#64) 4 0 ∧ ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat

end

end ProverAsm.Contract.Prove.EntryImage
