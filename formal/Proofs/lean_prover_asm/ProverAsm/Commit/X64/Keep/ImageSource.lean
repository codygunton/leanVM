module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Heavy
public import ProverAsm.Commit.X64.Keep.ClaimRead
import ProverAsm.Heavy

/-!
# Bytes that no heap block may have

- `threadStatics`: the thread-local bytes that a worker of the pool writes.
- `dispatchStatics`: the statics that a dispatch writes.
- `OffHeap`: an address is in no live heap block and is none of the runtime's.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The heap's clause -/

/-- The byte `q` is none of the runtime's and in no live heap block. -/
def OffHeap (σ : RtState) (q : BitVec 64) : Prop := ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

section
variable [Kraken.Labels]

/-! ## The two parts -/

/-- The statics that a dispatch reads, at their linked addresses. -/
abbrev dispatchStatics : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes),
    (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)]

/-- The statics that a worker's thread may write, at their linked addresses. -/
abbrev threadStatics : List (BitVec 64 × Nat) := startStatics.map fun l => (addrOf l.1, l.2)

end

end

end ProverAsm.Commit.X64.Keep
