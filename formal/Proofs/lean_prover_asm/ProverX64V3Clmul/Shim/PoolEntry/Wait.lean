module

public import ProverX64V3Clmul.Shim.PoolEntry.WaitStatement
import ProverX64V3Clmul.Runtime.HoleDrain
import ProverAsm.Heavy

/-!
# The wait of a dispatch, for the runtime that owns the hole

- `p05_wait`: `P05Wait` is a part of the runtime's contracts.
- `p05_holeWait`: `P05HoleWait` from `P05Wait`, by `drainSpec_hole` at each budget.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open ProverAsm.Runtime Wave0.Runtime

public section

variable [Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat}

theorem p05_wait (h : RuntimeContracts rt S Sw tb cell off) : P05Wait rt S Sw cell off := h.2.1

theorem p05_holeWait (h : P05Wait rt S Sw cell off) : P05HoleWait rt S Sw cell off := fun _ Sd h1 h2 ↦
  ProverX64V3Clmul.Runtime.drainSpec_hole (h Sd h1 h2)

end

#guard_axioms p05_wait
#guard_axioms p05_holeWait

end ProverX64V3Clmul.Shim.PoolEntry
