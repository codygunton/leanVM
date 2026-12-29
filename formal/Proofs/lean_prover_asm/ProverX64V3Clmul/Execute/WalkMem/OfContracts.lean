module

public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverX64V3Clmul.Execute.WalkMem.GrowAllocs
public import ProverX64V3Clmul.Execute.WalkMem.Handlers
import ProverAsm.Heavy

/-!
# `WalkMemCallees`' growing `Vec`s from the runtime's contracts

From `malloc`'s, `realloc`'s and `free`'s contracts at `rt` (`Contracts` has them; so has
`rt.holed H`, `ProverAsm/Runtime/Holed.lean`) and the placed code: the fields `drowVecGrowOne`,
`lanesGrowOne` and `u32Reserve` (`growFields_of_contracts`). The fields stated on the `Mem` held are
`MemOfCalls.lean`'s and `OfContractsMem.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (ReserveAlloc)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`WalkMemCallees`' `drowVecGrowOne`, `lanesGrowOne` and `u32Reserve`** from the runtime's
contracts. -/
theorem growFields_of_contracts {kg kl kr kf : Nat}
    (hpg : Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code kg)
    (hpl : Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code kl)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hS : S0 + 128 ≤ S) :
    GrowOneAbortFor drowVecGrowOneSym 24 8 rt S ∧ GrowOneAbortFor E5.Pre.lanesGrowOneSym 200 8 rt S ∧
      ReserveAlloc coreReserveSym 4 4 rt S :=
  ⟨GrowAllocs.drowVec_alloc hpg (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega),
    GrowAllocs.lanes_alloc hpl (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega),
    ProverX64V3Clmul.Runtime.reserve_core_alloc hpr hpf hmal hre hS (by decide) (by decide) (by decide) (by decide)⟩

end

#guard_axioms growFields_of_contracts

end ProverX64V3Clmul.Execute.WalkMem
