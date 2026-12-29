module

public import ProverX64V3Clmul.Runtime.GrowOneAbortsDef
import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.GrowLoop

/-!
# `Mem::grow` from the allocator's contracts

`grow_spec_alloc`: `Mem::grow`'s contract (`GrowLoop.grow_spec`), its call of `RawVec<Box<[Cell; PAGE]>>::grow_one` by
that copy's contract (`GrowOneAlloc.cell_alloc`).
-/

namespace ProverX64V3Clmul.Execute.GrowOne

open NativeRustcX64 ProverAsm.Runtime

/-- **`Mem::grow` meets its contract** from the allocator's contracts alone (`calloc`, `malloc`, `realloc`). -/
public theorem grow_spec_alloc [Host] {k kg kf : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemGrow.code k)
    (hpg : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    {rt : Runtime} {S Sr : Nat} (hcalloc : CallocSpec rt S) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : Grow.GrowSpec rt S :=
  Grow.grow_spec hp hcalloc (ProverX64V3Clmul.Runtime.cell_abort hpg hpf hmal hre hS)

#guard_axioms grow_spec_alloc

end ProverX64V3Clmul.Execute.GrowOne
