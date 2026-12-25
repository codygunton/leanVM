module

public import ProverAsm.Runtime.X64.OfContractsRest
public import ProverX64V3Clmul.Execute.WalkMem.Handlers
import ProverAsm.Heavy

/-!
# `WalkMemCallees`' growing `Vec`s from the runtime's contracts

From `malloc`'s, `realloc`'s and `free`'s contracts at `rt` (`Contracts` has them; so has
`rt.holed H`, `ProverAsm/Runtime/Holed.lean`) and the placed code: the fields `drowVecGrowOne`,
`lanesGrowOne` and `u32Reserve` (`growFields_of_contracts`), and `spread`
(`spreadField_of_contracts`), where the contracts of `Mem::grow` and `ExecError::new` at
`Mem::spread`'s stack stay. `readsGrowOne` (`ReadsGrowOneSpec`) is not one of them: it states
`RawVec<u32>::grow_one` on the `Mem` held, and has no proof from `u32GrowOne_of_contracts` yet.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.RawVec (GrowOneSpecFor ReserveSpecFor coreReserveSym)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)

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
    GrowOneSpecFor drowVecGrowOneSym 24 8 rt S ∧ GrowOneSpecFor E5.Pre.lanesGrowOneSym 200 8 rt S ∧
      ReserveSpecFor coreReserveSym 4 4 true rt S :=
  ⟨GrowOneCopies.drowVec_spec hpg (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega),
    GrowOneCopies.lanes_spec hpl (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega),
    Reserve.reserve_core_spec hpr hpf hmal hre hS (by decide) (by decide) (by decide)⟩

/-- **`WalkMemCallees.spread`** from the runtime's contracts, given `Mem::grow`'s below
`Mem::spread`'s frame (352) and `ExecError::new`'s below `Mem::conflict`'s (80 more). -/
theorem spreadField_of_contracts {k ku kf : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.MemSpread.code k)
    (hpu : Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code ku)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hfree : FreeSpec rt S0)
    (hS : S0 + 480 ≤ S) (hgrow : MemGrowSpec rt (S - 352))
    (herr : ExecErrorNewSpec rt (S - 432)) :
    ∃ k Ss, Placed ProverX64V3Clmul.Execute.MemSpread.code k ∧ Ss + 352 = S ∧
      MallocSpec rt Ss ∧ FreeSpec rt Ss ∧ MemGrowSpec rt Ss ∧
      GrowOneSpecFor u32GrowOneLabel 4 4 rt Ss ∧ ∃ Sc, Sc + 80 = Ss ∧ ExecErrorNewSpec rt Sc := by
  have hu : GrowOneSpecFor u32GrowOneLabel 4 4 rt (S - 352) :=
    GrowOneU32.u32_spec hpu (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega)
  exact ⟨k, S - 352, hp, by omega, hmal.up (by omega), hfree.up (by omega), hgrow, hu, S - 432,
    by omega, herr⟩

end

#guard_axioms growFields_of_contracts
#guard_axioms spreadField_of_contracts

end ProverX64V3Clmul.Execute.WalkMem
