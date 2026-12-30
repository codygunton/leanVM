module

public import ProverX64V3Clmul.Execute.WalkMem.CallHoleOf
public import ProverX64V3Clmul.Execute.WalkMem.MemOfCalls
import ProverAsm.Heavy

/-!
# The functions on the `Mem`, the hole left alone, from the C library's contracts (x86-64)

`memGrowHole_of_lib`, `memLinkHole_of_lib`, `memConflictHole_of_lib`, `memSpreadHole_of_lib`: `Mem::grow`, `Mem::link`, `Mem::conflict` and `Mem::spread` as
the merge calls them (`WalkMem/CallHole.lean`, `WalkMem/CallHoleErr.lean`). `MemOfCalls.lean`'s contracts hold at every runtime that also owns bytes of the
hole (`LibSpecs.holed`), so the calls leave the hole alone.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`Mem::grow`.** -/
theorem memGrowHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 176 ≤ S) : MemGrowHoleSpec rt S :=
  memGrowHole_of_holed fun _ hH ↦ memGrow_of_lib hp (hc.holed hH) hS

/-- **`Mem::link`.** -/
theorem memLinkHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 248 ≤ S) : MemLinkHoleSpec rt S :=
  memLinkHole_of_holed fun _ hH ↦ memLink_of_lib hp (hc.holed hH) hS

/-- **`Mem::conflict`.** -/
theorem memConflictHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 656 ≤ S) : MemConflictHoleSpec rt S :=
  memConflictHole_of_holed fun _ hH ↦ (memConflict_of_lib hp (hc.holed hH) hS).wide

/-- **`Mem::spread`.** -/
theorem memSpreadHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 1008 ≤ S) : MemSpreadHoleSpec rt S :=
  memSpreadHole_of_holed fun _ hH ↦ memSpread_of_lib hp (hc.holed hH) hS

/-- **`Mem::conflict`, with fewer stops for a program without names.** -/
theorem memConflictBareHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 656 ≤ S) : MemConflictBareHoleSpec rt S :=
  memConflictBareHole_of_holed fun _ hH ↦ memConflict_of_lib hp (hc.holed hH) hS

/-- **`Mem::spread`, with fewer stops for a program without names.** -/
theorem memSpreadBareHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 1008 ≤ S) : MemSpreadBareHoleSpec rt S :=
  memSpreadBareHole_of_holed fun _ hH ↦ memSpread_of_lib hp (hc.holed hH) hS

end

#guard_axioms memGrowHole_of_lib
#guard_axioms memLinkHole_of_lib
#guard_axioms memConflictHole_of_lib
#guard_axioms memSpreadHole_of_lib
#guard_axioms memConflictBareHole_of_lib
#guard_axioms memSpreadBareHole_of_lib

end ProverX64V3Clmul.Execute.WalkMem
