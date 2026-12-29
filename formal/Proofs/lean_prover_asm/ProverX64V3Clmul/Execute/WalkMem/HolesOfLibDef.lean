module

public import ProverX64V3Clmul.Execute.WalkMem.CallHoleOfDef
public import ProverX64V3Clmul.Execute.WalkMem.MemOfCallsDef

/-!
# Part of `HolesOfLib` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.HolesOfLib`:
`memGrowHole_of_lib`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`Mem::grow`.** -/
theorem memGrowHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 176 ≤ S) : MemGrowHoleSpec rt S :=
  memGrowHole_of_holed fun _ hH ↦ memGrow_of_lib hp (hc.holed hH) hS

end

end ProverX64V3Clmul.Execute.WalkMem
