module

public import ProverX64V3Clmul.Execute.WalkMem.CallHoleOfDef
public import ProverX64V3Clmul.Execute.WalkMem.PlacedDef
public import ProverX64V3Clmul.Execute.LibSpecsDef
public import ProverX64V3Clmul.Execute.WalkMem.Callee.PagesGrow

/-!
# `Mem::grow` leaves the hole alone, from the C library's contracts (x86-64)

`memGrowHole_of_lib`: `Mem::grow`'s contract at each runtime that also owns bytes of the hole (`memGrowHole_of_holed`) from the page table's
`GrowSpecIn` (`memGrow_of_contracts`) and the library's contracts (`LibSpecs`) at that runtime (`LibSpecs.holed`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`Mem::grow`.** -/
theorem memGrowHole_of_lib (hp : MemFnsPlaced) (hc : LibSpecs rt S0) (hS : S0 + 176 ≤ S) : MemGrowHoleSpec rt S :=
  memGrowHole_of_holed fun _ hH ↦ by
    have h := Swap.memGrow_of_contracts (S := S - Grow.growFrame) hp.memGrow.choose_spec hp.cellGrowOne.choose_spec hp.finishGrow.choose_spec
      ((hc.holed hH).calloc.up (by unfold Grow.growFrame; omega)) (Sr := S0) (hc.holed hH).malloc (hc.holed hH).realloc
      (by unfold Grow.growFrame; omega)
    rwa [Nat.sub_add_cancel (by unfold Grow.growFrame; omega)] at h

#guard_axioms memGrowHole_of_lib

end

end ProverX64V3Clmul.Execute.WalkMem
