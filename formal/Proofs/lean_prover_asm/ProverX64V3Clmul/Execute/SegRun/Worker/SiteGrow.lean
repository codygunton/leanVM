module

public import ProverAsm.Runtime.X64.OfContractsRest
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Handlers
public import ProverX64V3Clmul.Shim.Start.Callees.PushMutKrow
import ProverAsm.Heavy

/-!
# `SegWalkCallees`' growing `Vec`s from the runtime's contracts

NOT A CLOSED WORKER LINK. The fields of `SegWalkCallees rt S` that grow a `Vec`, from the runtime's
`Contracts rt S0 tb cell off` and the placed code:

* `growFields_of_contracts`: `event`, `lanesGrowOne`, `u32Reserve`, `krowPushMut`;
* `rowCallees_of_contracts`: `Arith.Row.Callees` (`pend`, `fixup`, `chunks`, `malloc`), the part
  `SegWalkCallees` extends, from `over`'s contract (`OverSpec`), which stays.

`heapBase`'s `event` is `Runtime.X64.OfContracts.eventGrowOne_of_contracts` at its own budget.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker.SiteGrow

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.OfContracts
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegWalk

public section

variable [Host] {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`Vec<Vec<Krow>>::push_mut`** from the runtime's contracts: its own 32 bytes and `grow_one`'s
128 above `S0`. -/
theorem krowPushMut_of_contracts {k kg kf : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.TraceKrowPushMut.code k)
    (hpg : Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 160 ≤ S) :
    ProverX64V3Clmul.Shim.Callees.PushGrow.KrowPushMutSpec rt S :=
  ProverX64V3Clmul.Shim.Start.PushMut.krowPushMut_spec hp
    (drowVecGrowOne_of_contracts hpg hpf hc (Nat.le_refl _)) (by omega)

/-- **`SegWalkCallees`' `event`, `lanesGrowOne`, `u32Reserve` and `krowPushMut`** from the
runtime's contracts. -/
theorem growFields_of_contracts {ke kl kr kp kg kf : Nat}
    (hpe : Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code ke)
    (hpl : Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code kl)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpp : Placed ProverX64V3Clmul.Execute.TraceKrowPushMut.code kp)
    (hpg : Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 160 ≤ S) :
    GrowOneSpecFor eventGrowOneSym 32 8 rt S ∧ GrowOneSpecFor lanesGrowOneSym 200 8 rt S ∧
      ReserveSpecFor coreReserveSym 4 4 true rt S ∧
      ProverX64V3Clmul.Shim.Callees.PushGrow.KrowPushMutSpec rt S :=
  ⟨eventGrowOne_of_contracts hpe hpf hc (by omega), lanesGrowOne_of_contracts hpl hpf hc (by omega),
    reserveCore_of_contracts hpr hpf hc (by omega) (by decide) (by decide) (by decide),
    krowPushMut_of_contracts hpp hpg hpf hc hS⟩

/-- **`Arith.Row.Callees`** from the runtime's contracts and `over`'s. -/
theorem rowCallees_of_contracts {ku kx kg kf : Nat}
    (hpu : Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code ku)
    (hpx : Placed ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code kx)
    (hpg : Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) (hover : OverSpec rt S) :
    Arith.Row.Callees rt S where
  over := hover
  pend := u8u32GrowOne_of_contracts hpu hpf hc hS
  fixup := fixupGrowOne_of_contracts hpx hpf hc hS
  chunks := drowVecGrowOne_of_contracts hpg hpf hc hS
  malloc := by
    obtain ⟨-, -, -, -, -, -, hmal, -⟩ := hc
    exact hmal.up (by omega)

end

#guard_axioms krowPushMut_of_contracts
#guard_axioms growFields_of_contracts
#guard_axioms rowCallees_of_contracts

end ProverX64V3Clmul.Execute.SegRun.Worker.SiteGrow
