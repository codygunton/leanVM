module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverX64V3Clmul.Execute.GrowLoop
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `Mem::grow` from the allocator's contracts

`cell_abort`: `RawVec<Box<[Cell; PAGE]>>::grow_one` stops only at a failed allocation. `grow_spec_alloc`: `Mem::grow`'s
contract (`GrowLoop.grow_spec`), its call of that copy by `cell_abort`.
-/

namespace ProverX64V3Clmul.Execute.GrowOne

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64 ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.GrowOneCopies

/-- `grow_one` for `Box<[Cell; PAGE]>`. -/
public theorem cell_abort [Host] {k kf : Nat} {rt : ProverAsm.Runtime.Runtime} {S S0 : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : S0 + 128 ≤ S) : GrowOneAbortFor cellGrowOneSym 8 8 rt S :=
  grow_one_abort hp rfl (cellWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 8) 16])) (cellWP.trans rfl)
    (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (show S0 + 80 + 48 ≤ S by omega)
    (by decide) (by decide) (by decide) (by decide)

/-- **`Mem::grow` meets its contract** from the allocator's contracts alone (`calloc`, `malloc`, `realloc`). -/
public theorem grow_spec_alloc [Host] {k kg kf : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemGrow.code k)
    (hpg : Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    {rt : Runtime} {S Sr : Nat} (hcalloc : CallocSpec rt S) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : Grow.GrowSpecIn rt S :=
  Grow.grow_spec hp hcalloc (cell_abort hpg hpf hmal hre hS)

#guard_axioms grow_spec_alloc

end ProverX64V3Clmul.Execute.GrowOne
