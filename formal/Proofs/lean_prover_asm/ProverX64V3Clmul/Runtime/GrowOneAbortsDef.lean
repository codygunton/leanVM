module

public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import ProverX64V3Clmul.Runtime.GrowOneAbortDef
import all ProverAsm.Runtime.X64.GrowOneCopies

/-!
# Part of `GrowOneAborts` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.GrowOneAborts`:
`cell_abort`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.GrowOneCopies

public section

variable [Host] {k kf : Nat} {rt : ProverAsm.Runtime.Runtime} {S S0 Sf : Nat}

/-- `grow_one` for `Box<[Cell; PAGE]>`. -/
theorem cell_abort (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : S0 + 128 ≤ S) : GrowOneAbortFor cellGrowOneSym 8 8 rt S :=
  grow_one_abort hp rfl (cellWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 8) 16])) (cellWP.trans rfl)
    (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (show S0 + 80 + 48 ≤ S by omega)
    (by decide) (by decide) (by decide) (by decide)

end

end ProverX64V3Clmul.Runtime
