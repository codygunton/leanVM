module

public import ProverX64V3Clmul.Execute.SegRun.Args.SpecAbortOf
public import ProverX64V3Clmul.Execute.WalkMem.GrowHoleOfLib
public import ProverX64V3Clmul.Runtime.HoleLib
public import ProverAsm.Runtime.X64.Budget
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlacedDef

/-!
# `ArgsSpecAbort` and `MemGrowHoleSpec` from the runtime's contracts (x86-64)

`args_spec_abort_of_contracts`, `memGrowHole_of_contracts`: the two contracts that the merge's calls take, from the end statements' `RuntimeContracts`
(at `S0`), the placed code and `DfKept`. `libHoles_of_contracts`: both, at the stacks that `ran_fin` asks: `S - argsFrame` and `S`.
The stack condition is `S0 + 176 + argsFrame ≤ S`: the seeds' `reserve_rehash` and `Mem::grow` each need `S0 + 176` bytes below their frame, and `Prediction::args`' frame is `argsFrame`.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpecAbort argsFrame)
open ProverX64V3Clmul.Execute.WalkMem (MemGrowHoleSpec MemFnsPlaced memGrowHole_of_lib)

public section

variable [Host] {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`Prediction::args` meets `ArgsSpecAbort`** from the runtime's contracts, at a stack of `S0 + 176` bytes or more. -/
theorem args_spec_abort_of_contracts {k k' k'' : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.PredictionArgs.code k) (hpr : Placed ProverX64V3Clmul.Execute.ExecuteCellClosure0.code k')
    (hpc' : Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hS : S0 + 176 ≤ S) : ArgsSpecAbort rt S :=
  SegRun.Args.args_spec_abort hp
    (SegRun.Args.Seeds.seedsReserve_spec (rt := rt.withBudget S0) hpr hpc'
      (ProverX64V3Clmul.Runtime.loneLib_of_contracts hdk hR.withBudget.1) hS : SegRun.Args.SeedsReserveSpec rt S)

/-- **`Mem::grow` meets `MemGrowHoleSpec`** from the runtime's contracts, at a stack of `S0 + 176` bytes or more. -/
theorem memGrowHole_of_contracts (hp : MemFnsPlaced) (hR : RuntimeContracts rt S0 Sw tb cell off) (hS : S0 + 176 ≤ S) :
    MemGrowHoleSpec rt S :=
  memGrowHole_of_lib hp (LibSpecs.of_contracts hR) hS

/-- **Both, at the stacks of `ran_fin`**: `S` is the callee's stack (`c.S + walkFrame`), the args' is `S - argsFrame`. -/
theorem libHoles_of_contracts {k k' : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.PredictionArgs.code k) (hpr : Placed ProverX64V3Clmul.Execute.ExecuteCellClosure0.code k')
    (hm : MemFnsPlaced) (hR : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hS : S0 + 176 + argsFrame ≤ S) :
    ArgsSpecAbort rt (S - argsFrame) ∧ MemGrowHoleSpec rt S :=
  ⟨args_spec_abort_of_contracts hp hpr hm.fallibleCapacity.choose_spec hR hdk (by omega),
    memGrowHole_of_contracts hm hR (by omega)⟩

#guard_axioms args_spec_abort_of_contracts
#guard_axioms memGrowHole_of_contracts
#guard_axioms libHoles_of_contracts

end

end ProverX64V3Clmul.Execute
