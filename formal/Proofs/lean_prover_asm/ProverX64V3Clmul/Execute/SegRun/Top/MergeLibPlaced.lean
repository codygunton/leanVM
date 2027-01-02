module

public import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibOf
public import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
import ProverAsm.Heavy

/-!
# The functions that the merge calls, in the program (x86-64)

`mergeLib_placed`: `MergeLib` from the runtime's contracts and the placed code, the functions on the `Mem` too (`WalkMem/HolesOfLib.lean`). The largest
stack is `Mem::spread`'s, `S0 + 1008`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (MergePlaced)

/-- **The functions that the merge calls**, from the C library's contracts. -/
public theorem mergeLib_of_lib [Host] {rt : Runtime} {S0 S : Nat} {tb : BitVec 64} (hl : LoneLib (rt.withBudget S0) tb) (hS : S0 + 1008 ≤ S) (hp : MergePlaced) : MergeLib rt S :=
  have hc : LibSpecs rt S0 := .of_lone hl
  .of_lib hl (by have h : Args.argsFrame = 224 := rfl; omega) hp (memGrowHole_of_lib hp.mem hc (by omega)) (memLinkHole_of_lib hp.mem hc (by omega))
    (memConflictHole_of_lib hp.mem hc (by omega)) (memSpreadHole_of_lib hp.mem hc hS)

/-- **The functions that the merge calls**, from the runtime's contracts. -/
public theorem mergeLib_placed [Host] {rt : Runtime} {S0 S Sw off : Nat} {tb cell : BitVec 64} (hR : RuntimeContracts rt S0 Sw tb cell off)
    (hS : S0 + 1008 ≤ S) (hp : MergePlaced) (hdk : BcmpSpecDf S0) : MergeLib rt S := mergeLib_of_lib (loneLib_of_contracts hR hdk) hS hp

#guard_axioms mergeLib_of_lib
#guard_axioms mergeLib_placed

end ProverX64V3Clmul.Execute.SegRun.Top
